//! Function certification entry points, bundle finalization, checking, and diagnostics.

use super::inst_hint::alloc_override_buf;
use super::join::{
    infer_func_exit_state, prove_abs_byte_embed_subsumes, prove_constraint_in_ctx,
    prove_prefix_byte_subsumes, prove_prefix_flag_subsumes,
};
use super::{
    BlockSlot, BundleBuilder, OwnedAltExitSpec, OwnedBlockCert, OwnedCertifiedFunc, OwnedFuncCert,
    OwnedRetCert, OwnedSteadyStateLayout, OwnedTermCert, RetSite, RipHotStats,
};
use std::collections::{HashMap, HashSet};
use uws_ct_dag::dag::{
    ProofCtx, REG_R8, REG_R9, REG_RAX, REG_RBP, REG_RCX, REG_RDX, REG_RSP, SymDag,
    abs_word_from_node, raw_word_node_w64, write_reg_local,
};
use uws_x86_ct::isa::decoder::decode_x86_64;
use uws_x86_ct::isa::model::{AluOp, Operand, RegOrMem, Width, X86Inst};
use uws_x86_ct::symbolic::cert::{
    BlockCert, BlockTermCert, CertBundle, FuncCert, PubMemRange, SymbolicPolicy, check_func_wf_exec,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, AbsFlagPub, Constraint, FreshLoadBind, MemRegionSpec, RegionDefault,
    RegionKind, RegionValInv, RegionValInvKind, SymFlags, SymNode, TrackedMemByte,
    lookup_override_abs_exec, map_constraint_exec,
};
use uws_x86_ct::symbolic::step::{
    MAX_OVERRIDES, StepBlockCtx, SymCoreState, is_ext_nonterm_inst, step_sym_ext_inst,
    step_sym_inst,
};
use uws_x86_ct::symbolic::theorems::leaf_ct::check_m1_cert_bundle;
use uws_x86_ct::symbolic::theorems::safety_cfi::check_m2_bundle;

/// Validate an ordered slice of `OwnedFuncCert` (`funcs[0]` = root entry point)
/// through the Verus-verified `check_m1_cert_bundle`.
pub fn check_owned_bundle(
    code_base: u64,
    code: &[u8],
    rdata_base: u64,
    rdata: &[u8],
    sentinel_rip: u64,
    owned_funcs: &[OwnedFuncCert],
) -> bool {
    let block_vecs: Vec<Vec<BlockCert<'_>>> = owned_funcs
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = owned_funcs
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| FuncCert {
            entry_rip: f.entry_rip,
            expected_irq_rip: f.expected_irq_rip,
            isr_frame_region: f.isr_frame_region,
            num_func_vars: f.num_func_vars,
            num_exit_vars: f.num_exit_vars,
            entry_func_node_len: f.entry_func_node_len,
            ret_addr_node: f.ret_addr_node,
            func_nodes: &f.func_nodes,
            preconditions: &f.preconditions,
            precond_steps: &f.precond_steps,
            postconditions: &f.postconditions,
            regions: &f.regions,
            region_invs: &f.region_invs,
            entry_core: f.entry_core,
            entry_overrides: &f.entry_overrides,
            exit_core: f.exit_core,
            exit_overrides: &f.exit_overrides,
            alt_exit: f.alt_exit.as_ref().map(OwnedAltExitSpec::as_cert_ref),
            blocks: blks,
            uses_simd: f.uses_simd,
            block_entry_ymms: &f.block_entry_ymms,
            exit_ymm: f.exit_ymm,
        })
        .collect();
    let bundle = CertBundle {
        funcs: &func_refs,
        irq_cert_idx: None,
        m3_funcs: None,
    };
    check_m1_cert_bundle(&bundle, code, code_base, rdata, rdata_base, sentinel_rip)
}

/// Validate an M2 steady-state bundle (`funcs[0]` = `run_network`, `irq_cert_idx` = `uws_irq_eoi_isr`)
/// through the Verus-verified `check_m2_bundle`.
pub fn check_owned_safety_bundle(
    code_base: u64,
    code: &[u8],
    rdata_base: u64,
    rdata: &[u8],
    layout: &OwnedSteadyStateLayout,
    owned_funcs: &[OwnedFuncCert],
    irq_cert_idx: Option<u16>,
) -> bool {
    let block_vecs: Vec<Vec<BlockCert<'_>>> = owned_funcs
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = owned_funcs
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| FuncCert {
            entry_rip: f.entry_rip,
            expected_irq_rip: f.expected_irq_rip,
            isr_frame_region: f.isr_frame_region,
            num_func_vars: f.num_func_vars,
            num_exit_vars: f.num_exit_vars,
            entry_func_node_len: f.entry_func_node_len,
            ret_addr_node: f.ret_addr_node,
            func_nodes: &f.func_nodes,
            preconditions: &f.preconditions,
            precond_steps: &f.precond_steps,
            postconditions: &f.postconditions,
            regions: &f.regions,
            region_invs: &f.region_invs,
            entry_core: f.entry_core,
            entry_overrides: &f.entry_overrides,
            exit_core: f.exit_core,
            exit_overrides: &f.exit_overrides,
            alt_exit: f.alt_exit.as_ref().map(OwnedAltExitSpec::as_cert_ref),
            blocks: blks,
            uses_simd: f.uses_simd,
            block_entry_ymms: &f.block_entry_ymms,
            exit_ymm: f.exit_ymm,
        })
        .collect();
    let bundle = CertBundle {
        funcs: &func_refs,
        irq_cert_idx,
        m3_funcs: None,
    };
    let layout_exec = layout.as_exec();
    check_m2_bundle(&bundle, &layout_exec, code, code_base, rdata, rdata_base)
}

/// Pinpoint the exact function, block, instruction, or terminator rejected by `check_m1_cert_bundle`.
pub fn diagnose_owned_bundle(
    code_base: u64,
    code: &[u8],
    rdata_base: u64,
    rdata: &[u8],
    _sentinel_rip: u64,
    owned_funcs: &[OwnedFuncCert],
) -> String {
    use uws_x86_ct::symbolic::block::check_symbolic_block_cert;
    use uws_x86_ct::symbolic::cert::{check_func_regions_valid, check_func_wf_exec};
    use uws_x86_ct::symbolic::domain::{
        check_constraints_wf, check_nodes_wf, check_overrides_wf, check_proof_steps,
    };
    use uws_x86_ct::symbolic::step::{MAX_OVERRIDES, check_abs_regs_wf, check_sym_flags_wf};

    let block_vecs: Vec<Vec<BlockCert<'_>>> = owned_funcs
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = owned_funcs
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| FuncCert {
            entry_rip: f.entry_rip,
            expected_irq_rip: f.expected_irq_rip,
            isr_frame_region: f.isr_frame_region,
            num_func_vars: f.num_func_vars,
            num_exit_vars: f.num_exit_vars,
            entry_func_node_len: f.entry_func_node_len,
            ret_addr_node: f.ret_addr_node,
            func_nodes: &f.func_nodes,
            preconditions: &f.preconditions,
            precond_steps: &f.precond_steps,
            postconditions: &f.postconditions,
            regions: &f.regions,
            region_invs: &f.region_invs,
            entry_core: f.entry_core,
            entry_overrides: &f.entry_overrides,
            exit_core: f.exit_core,
            exit_overrides: &f.exit_overrides,
            alt_exit: f.alt_exit.as_ref().map(OwnedAltExitSpec::as_cert_ref),
            blocks: blks,
            uses_simd: f.uses_simd,
            block_entry_ymms: &f.block_entry_ymms,
            exit_ymm: f.exit_ymm,
        })
        .collect();

    let mut term_summaries: Vec<String> = Vec::new();
    for (fi, f) in func_refs.iter().enumerate() {
        let fname = &owned_funcs[fi].name;
        if !check_nodes_wf(f.func_nodes, f.num_exit_vars) {
            return format!("func[{fi}] `{fname}`: func_nodes WF failed");
        }
        if !check_func_regions_valid(f, rdata_base, rdata) {
            return format!("func[{fi}] `{fname}`: check_func_regions_valid failed");
        }
        let fn_len = f.entry_func_node_len as usize;
        let full_fn_len = f.func_nodes.len();
        if !check_abs_regs_wf(&f.entry_core.regs, fn_len)
            || !check_sym_flags_wf(f.entry_core.flags, fn_len)
            || !check_overrides_wf(f.entry_overrides, f.regions.len(), fn_len)
            || !check_abs_regs_wf(&f.exit_core.regs, full_fn_len)
            || !check_sym_flags_wf(f.exit_core.flags, full_fn_len)
            || !check_overrides_wf(f.exit_overrides, f.regions.len(), full_fn_len)
        {
            return format!("func[{fi}] `{fname}`: entry/exit core/overrides WF failed");
        }
        for (bi, b) in f.blocks.iter().enumerate() {
            let ent = b.entry_node_len as usize;
            if b.num_vars < f.num_func_vars {
                return format!("func[{fi}] `{fname}` block[{bi}]: num_vars < num_func_vars");
            }
            if ent < fn_len || ent > b.nodes.len() {
                return format!(
                    "func[{fi}] `{fname}` block[{bi}]: bad entry_node_len {ent} vs fn_len={fn_len}, nodes.len={}",
                    b.nodes.len()
                );
            }
            if !check_nodes_wf(b.nodes, b.num_vars) {
                for (nk, &nd) in b.nodes.iter().enumerate() {
                    if !uws_x86_ct::symbolic::domain::check_node_wf(nd, nk, b.num_vars) {
                        return format!(
                            "func[{fi}] `{fname}` block[{bi}]: node[{nk}]={nd:?} WF failed (num_vars={})",
                            b.num_vars
                        );
                    }
                }
                return format!(
                    "func[{fi}] `{fname}` block[{bi}]: nodes.len={} > 65535",
                    b.nodes.len()
                );
            }
            if !check_constraints_wf(b.assumptions, ent)
                || !check_abs_regs_wf(&b.entry_core.regs, ent)
                || !check_sym_flags_wf(b.entry_core.flags, ent)
                || !check_overrides_wf(b.entry_overrides, f.regions.len(), ent)
            {
                return format!(
                    "func[{fi}] `{fname}` block[{bi}]: assumptions/entry_core/entry_overrides WF failed"
                );
            }
            for k in 0..fn_len {
                if !uws_x86_ct::symbolic::domain::sym_node_eq(b.nodes[k], f.func_nodes[k]) {
                    return format!(
                        "func[{fi}] `{fname}` block[{bi}]: prefix node[{k}] mismatch ({:?} vs {:?})",
                        b.nodes[k], f.func_nodes[k]
                    );
                }
            }
            if b.nodes.len() > uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES {
                let mut counts: std::collections::BTreeMap<&'static str, usize> =
                    std::collections::BTreeMap::new();
                for n in b.nodes {
                    let k = match n {
                        SymNode::Const(_) => "Const",
                        SymNode::Var(_) => "Var",
                        SymNode::AluVal { .. } => "AluVal",
                        SymNode::AluFlag { .. } => "AluFlag",
                        SymNode::UnaryVal { .. } => "UnaryVal",
                        SymNode::UnaryFlag { .. } => "UnaryFlag",
                        SymNode::ShiftVal { .. } => "ShiftVal",
                        SymNode::ShiftFlag { .. } => "ShiftFlag",
                        SymNode::AddrVal { .. } => "AddrVal",
                        SymNode::CondCode { .. } => "CondCode",
                        SymNode::Ite { .. } => "Ite",
                        SymNode::MulLo { .. } => "MulLo",
                        SymNode::PackBytes { .. } => "PackBytes",
                        _ => "Other",
                    };
                    *counts.entry(k).or_insert(0) += 1;
                }
                return format!(
                    "func[{fi}] `{fname}` block[{bi}]: nodes.len={} > MAX_BLOCK_NODES={} hist={counts:?} tail={:?}",
                    b.nodes.len(),
                    uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES,
                    &b.nodes[b.nodes.len().saturating_sub(15)..]
                );
            }
            if b.entry_overrides.len() > MAX_OVERRIDES {
                return format!(
                    "func[{fi}] `{fname}` block[{bi}]: entry_overrides > MAX_OVERRIDES"
                );
            }
            if !check_proof_steps(b.nodes, b.num_vars, b.assumptions, b.steps) {
                return format!("func[{fi}] `{fname}` block[{bi}]: check_proof_steps failed");
            }
            let mut core = b.entry_core;
            let mut ymm_opt = f.uses_simd.then(|| f.block_entry_ymms[bi]);
            let mut overrides = alloc_override_buf();
            let mut ov_len = b.entry_overrides.len();
            overrides[..ov_len].copy_from_slice(b.entry_overrides);
            let mut cur_var = b.num_entry_vars;
            for (idx, hint) in b.inst_hints.iter().enumerate() {
                let Ok((inst, inst_len)) = decode_at_rip(code_base, code, core.rip) else {
                    return format!(
                        "func[{fi}] `{fname}` block[{bi}] inst[{idx}] @ 0x{:x}: decode failed",
                        core.rip
                    );
                };
                let rip_before = core.rip;
                let bctx = StepBlockCtx {
                    num_entry_vars: b.num_entry_vars,
                    fresh_vars: b.fresh_vars,
                    region_invs: f.region_invs,
                };
                let mut bound_load: Option<FreshLoadBind> = None;
                let step_ok = if let Some(ymm) = ymm_opt.as_mut() {
                    if let X86Inst::Simd(si) = inst {
                        uws_x86_ct::symbolic::simd::step_sym_simd_inst(
                            b.nodes,
                            b.num_vars,
                            f.regions,
                            b.steps,
                            rdata_base,
                            rdata,
                            &mut core,
                            ymm,
                            &mut overrides,
                            &mut ov_len,
                            bctx,
                            &mut cur_var,
                            si,
                            inst_len as u64,
                            hint,
                        )
                    } else {
                        step_sym_inst(
                            b.nodes,
                            b.num_vars,
                            f.regions,
                            b.steps,
                            rdata_base,
                            rdata,
                            &mut core,
                            &mut overrides,
                            &mut ov_len,
                            bctx,
                            &mut cur_var,
                            &mut bound_load,
                            inst,
                            inst_len as u64,
                            hint,
                        )
                    }
                } else if is_ext_nonterm_inst(inst) {
                    step_sym_ext_inst(
                        b.nodes,
                        b.num_vars,
                        f.regions,
                        b.steps,
                        rdata_base,
                        rdata,
                        &mut core,
                        &overrides,
                        ov_len,
                        bctx,
                        &mut cur_var,
                        inst,
                        inst_len as u64,
                        hint,
                    )
                } else {
                    step_sym_inst(
                        b.nodes,
                        b.num_vars,
                        f.regions,
                        b.steps,
                        rdata_base,
                        rdata,
                        &mut core,
                        &mut overrides,
                        &mut ov_len,
                        bctx,
                        &mut cur_var,
                        &mut bound_load,
                        inst,
                        inst_len as u64,
                        hint,
                    )
                };
                if !step_ok {
                    return format!(
                        "func[{fi}] `{fname}` block[{bi}] inst[{idx}] @ 0x{rip_before:x}: step_sym_inst failed on {inst:?} with hint={hint:?}"
                    );
                }
            }
            let term_rip = core.rip;
            let term_inst = decode_at_rip(code_base, code, term_rip).ok();
            let term_desc = match &owned_funcs[fi].blocks[bi].term {
                OwnedTermCert::Jmp(e) => format!("Jmp(target={})", e.target_block),
                OwnedTermCert::Jcc {
                    cond_node,
                    flag_eq_step,
                    ..
                } => format!("Jcc(cond={cond_node:?}, feq={flag_eq_step:?})"),
                OwnedTermCert::Ret(_) => "Ret".to_string(),
                OwnedTermCert::Iretq(_) => "Iretq".to_string(),
                OwnedTermCert::Hlt(hc) => format!(
                    "Hlt(stay=b{}, irq={})",
                    hc.stay_edge.target_block,
                    hc.irq
                        .as_ref()
                        .map(|i| format!("isr#{}->b{}", i.isr_idx, i.resume_edge.target_block))
                        .unwrap_or_else(|| "None".to_string())
                ),
                OwnedTermCert::Rep(_) => "Rep".to_string(),
                OwnedTermCert::Call(c) => format!("Call(callee_idx={})", c.callee_idx),
                OwnedTermCert::Ud2Unreachable(_) => "Ud2Unreachable".to_string(),
                OwnedTermCert::Fallthrough { edge, .. } => {
                    format!("Fallthrough(target={})", edge.target_block)
                }
            };
            if check_func_wf_exec(f, rdata_base, rdata)
                && !if f.uses_simd {
                    uws_x86_ct::symbolic::simd_block::check_simd_leaf_block_cert(
                        &func_refs,
                        None,
                        fi,
                        bi,
                        &[],
                        code,
                        code_base,
                        rdata_base,
                        rdata,
                        uws_x86_ct::symbolic::cert::SymbolicPolicy::M1,
                    )
                } else {
                    check_symbolic_block_cert(
                        &func_refs,
                        None,
                        fi,
                        bi,
                        &[],
                        code,
                        code_base,
                        rdata_base,
                        rdata,
                        uws_x86_ct::symbolic::cert::SymbolicPolicy::M1,
                    )
                }
            {
                return format!(
                    "func[{fi}] `{fname}` block[{bi}] @0x{term_rip:x} check_block_cert failed on terminator ({term_inst:?} -> {term_desc})"
                );
            }
            term_summaries.push(format!(
                "func[{fi}] `{fname}` block[{bi}] @0x{term_rip:x} ({term_inst:?} -> {term_desc})"
            ));
        }
        if !check_func_wf_exec(f, rdata_base, rdata) {
            return format!("func[{fi}] `{fname}`: check_func_wf_exec failed");
        }
    }
    format!(
        "all check_func_wf_exec and check_block_cert passed; root/bundle check failed among: {}",
        term_summaries.join("; ")
    )
}

/// Decode wrapper helper matching `cert::check_decode_at`.
pub fn decode_at_rip(code_base: u64, code: &[u8], rip: u64) -> Result<(X86Inst, usize), String> {
    if rip < code_base {
        return Err(format!("rip 0x{rip:x} below code_base 0x{code_base:x}"));
    }
    let off = (rip - code_base) as usize;
    if off >= code.len() {
        return Err(format!("rip 0x{rip:x} past end of .text"));
    }
    decode_x86_64(code, off, rip)
        .ok_or_else(|| format!("decoder rejected instruction at 0x{rip:x}"))
}

/// Populate `precond_steps` in `ctx` so `check_func_regions_valid` passes on `func`.
pub fn prove_all_func_regions_valid(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
) -> Result<(), String> {
    let rdata_len = rdata.len() as u64;
    for (i, r) in regions.iter().enumerate() {
        if matches!(r.kind, RegionKind::ImageRdata) {
            let (Some(cb), Some(cl)) = (dag.const_of(r.base_node), dag.const_of(r.len_node)) else {
                return Err(format!("region {i} ImageRdata non-constant base/len"));
            };
            if cb < rdata_base || cl > rdata_len || cb - rdata_base > rdata_len - cl {
                return Err(format!(
                    "region {i} ImageRdata [{cb:#x}, +{cl:#x}) out of [{rdata_base:#x}, +{rdata_len:#x})"
                ));
            }
        } else if let (Some(cb), Some(cl)) = (dag.const_of(r.base_node), dag.const_of(r.len_node)) {
            if matches!(r.kind, RegionKind::StackRetAddr { .. }) && cl != 8 {
                return Err(format!("region {i} StackRetAddr len {cl} != 8"));
            }
            if cl != 0 && cb > u64::MAX - (cl - 1) {
                return Err(format!("region {i} constant range overflow"));
            }
        } else if ctx
            .prove_region_valid(dag, r.base_node, r.len_node)
            .is_none()
        {
            return Err(format!(
                "failed to prove RegionValid for region {i} ({:?}, base={}, len={})",
                r.kind, r.base_node, r.len_node
            ));
        }
    }
    for i in 0..regions.len() {
        for j in (i + 1)..regions.len() {
            let r1 = regions[i];
            let r2 = regions[j];
            if uws_x86_ct::symbolic::domain::regions_may_overlap_exec(r1.kind, r2.kind) {
                continue;
            }
            let c1 = (dag.const_of(r1.base_node), dag.const_of(r1.len_node));
            let c2 = (dag.const_of(r2.base_node), dag.const_of(r2.len_node));
            if c1.1 == Some(0) || c2.1 == Some(0) {
                continue;
            }
            if let ((Some(cb1), Some(cl1)), (Some(cb2), Some(cl2))) = (c1, c2) {
                if (cb1 as u128) + (cl1 as u128) <= (cb2 as u128)
                    || (cb2 as u128) + (cl2 as u128) <= (cb1 as u128)
                {
                    continue;
                }
            }
            if ctx
                .prove_disjoint(dag, r1.base_node, r1.len_node, r2.base_node, r2.len_node)
                .is_none()
            {
                return Err(format!(
                    "failed to prove Disjoint(region {i} {:?}, region {j} {:?})",
                    r1.kind, r2.kind
                ));
            }
        }
    }
    Ok(())
}

impl<'a> BundleBuilder<'a> {
    /// Finalize `[root, ...callees]` in reverse topological order (`caller_idx < callee_idx`),
    /// pruning any unreferenced probe callees and remapping every `CallCert.callee_idx`.
    pub fn finalize_bundle(self, root: OwnedFuncCert) -> Vec<OwnedFuncCert> {
        self.finalize_safety_bundle(root).0
    }
    /// Finalize `[root, ...callees, isr]` in reverse topological order (`caller_idx < callee_idx`,
    /// `caller_idx < isr_idx`), returning `(funcs, irq_cert_idx)`.
    pub fn finalize_safety_bundle(
        mut self,
        mut root: OwnedFuncCert,
    ) -> (Vec<OwnedFuncCert>, Option<u16>) {
        let n_callees = self.postorder_callees.len();
        let mut reachable = vec![false; n_callees];
        if let Some(ref m2) = self.m2 {
            if m2.isr_postorder_idx < n_callees {
                reachable[m2.isr_postorder_idx] = true;
            }
        }
        let mark_block = |b: &OwnedBlockCert, reachable: &mut [bool]| match &b.term {
            OwnedTermCert::Call(cc) => {
                reachable[cc.callee_idx as usize] = true;
            }
            OwnedTermCert::Hlt(hc) => {
                if let Some(ref ic) = hc.irq {
                    reachable[ic.isr_idx as usize] = true;
                }
            }
            _ => {}
        };
        for b in &root.blocks {
            mark_block(b, &mut reachable);
        }
        for idx in (0..n_callees).rev() {
            if reachable[idx] {
                for b in &self.postorder_callees[idx].base.blocks {
                    mark_block(b, &mut reachable);
                }
            }
        }

        // Assign final indices `1..=kept_count` in reverse postorder (`caller_idx < callee_idx`).
        let mut final_idx_map = vec![0u16; n_callees];
        let mut next_final = 1u16;
        for idx in (0..n_callees).rev() {
            if reachable[idx] {
                final_idx_map[idx] = next_final;
                next_final += 1;
            }
        }

        let irq_cert_idx = self.m2.as_ref().and_then(|m2| {
            if m2.isr_postorder_idx < n_callees && reachable[m2.isr_postorder_idx] {
                Some(final_idx_map[m2.isr_postorder_idx])
            } else {
                None
            }
        });

        let remap_func = |f: &mut OwnedFuncCert| {
            for b in &mut f.blocks {
                match &mut b.term {
                    OwnedTermCert::Call(cc) => {
                        cc.callee_idx = final_idx_map[cc.callee_idx as usize];
                    }
                    OwnedTermCert::Hlt(hc) => {
                        if let Some(ref mut ic) = hc.irq {
                            ic.isr_idx = final_idx_map[ic.isr_idx as usize];
                        }
                    }
                    _ => {}
                }
            }
        };
        remap_func(&mut root);
        let mut out = Vec::with_capacity(next_final as usize);
        out.push(root);
        while let Some(mut cf) = self.postorder_callees.pop() {
            let old_idx = self.postorder_callees.len();
            if reachable[old_idx] {
                remap_func(&mut cf.base);
                out.push(cf.base);
            }
        }
        (out, irq_cert_idx)
    }
    /// Finalize paired `[root, ...callees, isr]` M2 + M3 certificates in reverse topological order.
    #[allow(dead_code)]
    pub fn finalize_secrecy_bundle(
        mut self,
        mut root: OwnedFuncCert,
        root_m3: OwnedFuncReleaseCert,
    ) -> (Vec<OwnedFuncCert>, Vec<OwnedFuncReleaseCert>, Option<u16>) {
        let n_callees = self.postorder_callees.len();
        let mut reachable = vec![false; n_callees];
        if let Some(ref m2) = self.m2 {
            if m2.isr_postorder_idx < n_callees {
                reachable[m2.isr_postorder_idx] = true;
            }
        }
        let mark_block = |b: &OwnedBlockCert, reachable: &mut [bool]| match &b.term {
            OwnedTermCert::Call(cc) => {
                reachable[cc.callee_idx as usize] = true;
            }
            OwnedTermCert::Hlt(hc) => {
                if let Some(ref ic) = hc.irq {
                    reachable[ic.isr_idx as usize] = true;
                }
            }
            _ => {}
        };
        for b in &root.blocks {
            mark_block(b, &mut reachable);
        }
        for idx in (0..n_callees).rev() {
            if reachable[idx] {
                for b in &self.postorder_callees[idx].base.blocks {
                    mark_block(b, &mut reachable);
                }
            }
        }

        let mut final_idx_map = vec![0u16; n_callees];
        let mut next_final = 1u16;
        for idx in (0..n_callees).rev() {
            if reachable[idx] {
                final_idx_map[idx] = next_final;
                next_final += 1;
            }
        }

        let irq_cert_idx = self.m2.as_ref().and_then(|m2| {
            if m2.isr_postorder_idx < n_callees && reachable[m2.isr_postorder_idx] {
                Some(final_idx_map[m2.isr_postorder_idx])
            } else {
                None
            }
        });

        let remap_func = |f: &mut OwnedFuncCert| {
            for b in &mut f.blocks {
                match &mut b.term {
                    OwnedTermCert::Call(cc) => {
                        cc.callee_idx = final_idx_map[cc.callee_idx as usize];
                    }
                    OwnedTermCert::Hlt(hc) => {
                        if let Some(ref mut ic) = hc.irq {
                            ic.isr_idx = final_idx_map[ic.isr_idx as usize];
                        }
                    }
                    _ => {}
                }
            }
        };
        remap_func(&mut root);
        let mut out_funcs = Vec::with_capacity(next_final as usize);
        let mut out_m3 = Vec::with_capacity(next_final as usize);
        out_funcs.push(root);
        out_m3.push(root_m3);
        while let Some(mut cf) = self.postorder_callees.pop() {
            let old_idx = self.postorder_callees.len();
            if reachable[old_idx] {
                remap_func(&mut cf.base);
                let mf = cf.release.expect("M3 mode callee missing release overlay");
                out_funcs.push(cf.base);
                out_m3.push(mf);
            }
        }
        (out_funcs, out_m3, irq_cert_idx)
    }
    /// Explore and certify a single function (root + paired M3 certificate) with optional `RegionValInv`s.
    #[allow(dead_code, clippy::too_many_arguments)]
    pub fn certify_secrecy_function(
        &mut self,
        name: String,
        entry_rip: u64,
        func_dag: SymDag,
        ret_addr_node: u16,
        preconditions: Vec<Constraint>,
        regions: Vec<MemRegionSpec>,
        region_invs: Vec<RegionValInv>,
        entry_core: SymCoreState,
        entry_overrides: Vec<TrackedMemByte>,
    ) -> Result<(OwnedFuncCert, OwnedFuncReleaseCert), String> {
        self.certify_secrecy_function_with_entry_prs(
            name,
            entry_rip,
            func_dag,
            ret_addr_node,
            preconditions,
            regions,
            region_invs,
            entry_core,
            entry_overrides,
            Vec::new(),
        )
    }

    /// Explore and certify a single function (root + paired M3 certificate) with explicit entry
    /// `PubMemRange`s populated on block 0.
    #[allow(dead_code, clippy::too_many_arguments)]
    pub fn certify_secrecy_function_with_entry_prs(
        &mut self,
        name: String,
        entry_rip: u64,
        func_dag: SymDag,
        ret_addr_node: u16,
        preconditions: Vec<Constraint>,
        regions: Vec<MemRegionSpec>,
        region_invs: Vec<RegionValInv>,
        entry_core: SymCoreState,
        entry_overrides: Vec<TrackedMemByte>,
        entry_pub_ranges: Vec<PubMemRange>,
    ) -> Result<(OwnedFuncCert, OwnedFuncReleaseCert), String> {
        self.pending_entry_pub_ranges = entry_pub_ranges;
        let certified = self.certify_certified_function_with_invs(
            name,
            entry_rip,
            func_dag,
            ret_addr_node,
            preconditions,
            regions,
            region_invs,
            entry_core,
            entry_overrides,
        )?;
        let m3_func = certified.release.ok_or_else(|| {
            format!(
                "certify_secrecy_function: m3 config missing or release overlay not produced for 0x{entry_rip:x}"
            )
        })?;
        Ok((certified.base, m3_func))
    }
    /// Explore and certify a single function (root or callee) given its entry signature.
    #[allow(clippy::too_many_arguments)]
    pub fn certify_function(
        &mut self,
        name: String,
        entry_rip: u64,
        func_dag: SymDag,
        ret_addr_node: u16,
        preconditions: Vec<Constraint>,
        regions: Vec<MemRegionSpec>,
        entry_core: SymCoreState,
        entry_overrides: Vec<TrackedMemByte>,
    ) -> Result<OwnedFuncCert, String> {
        self.certify_function_with_invs(
            name,
            entry_rip,
            func_dag,
            ret_addr_node,
            preconditions,
            regions,
            Vec::new(),
            entry_core,
            entry_overrides,
        )
    }
    /// Explore and certify a single function with optional `RegionValInv`s.
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn certify_callee_cached_fail(
        &mut self,
        sig_key: &str,
        name: String,
        entry_rip: u64,
        func_dag: SymDag,
        ret_addr_node: u16,
        preconditions: Vec<Constraint>,
        regions: Vec<MemRegionSpec>,
        region_invs: Vec<RegionValInv>,
        entry_core: SymCoreState,
        entry_overrides: Vec<TrackedMemByte>,
        entry_pub_ranges: &[PubMemRange],
    ) -> Result<OwnedCertifiedFunc, String> {
        let key = (entry_rip, sig_key.to_string());
        if let Some(err) = self.callee_fail_cache.get(&key) {
            return Err(err.clone());
        }
        if self.m3.is_some() {
            self.pending_entry_pub_ranges = entry_pub_ranges.to_vec();
        }
        let res = self.certify_certified_function_with_invs(
            name,
            entry_rip,
            func_dag,
            ret_addr_node,
            preconditions,
            regions,
            region_invs,
            entry_core,
            entry_overrides,
        );
        if let Err(ref err) = res {
            if !err.contains("TIMEOUT")
                && !err.contains("cyclic/recursive")
                && !err.contains("step budget")
            {
                self.callee_fail_cache.insert(key, err.clone());
            }
        }
        res
    }
    pub fn certify_function_with_invs(
        &mut self,
        name: String,
        entry_rip: u64,
        func_dag: SymDag,
        ret_addr_node: u16,
        preconditions: Vec<Constraint>,
        regions: Vec<MemRegionSpec>,
        region_invs: Vec<RegionValInv>,
        entry_core: SymCoreState,
        entry_overrides: Vec<TrackedMemByte>,
    ) -> Result<OwnedFuncCert, String> {
        Ok(self
            .certify_certified_function_with_invs(
                name,
                entry_rip,
                func_dag,
                ret_addr_node,
                preconditions,
                regions,
                region_invs,
                entry_core,
                entry_overrides,
            )?
            .base)
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn certify_certified_function_with_invs(
        &mut self,
        name: String,
        entry_rip: u64,
        mut func_dag: SymDag,
        ret_addr_node: u16,
        preconditions: Vec<Constraint>,
        regions: Vec<MemRegionSpec>,
        region_invs: Vec<RegionValInv>,
        entry_core: SymCoreState,
        entry_overrides: Vec<TrackedMemByte>,
    ) -> Result<OwnedCertifiedFunc, String> {
        if self.call_stack.contains(&entry_rip) {
            return Err(format!(
                "cyclic/recursive call detected at 0x{entry_rip:x} ({name})"
            ));
        }
        self.call_stack.push(entry_rip);
        if self.trace_hot {
            self.hot_stack.push(HashMap::new());
            self.hot_child_us.push(0);
        }
        let t0 = std::time::Instant::now();
        let res = self.certify_function_inner(
            name.clone(),
            entry_rip,
            &mut func_dag,
            ret_addr_node,
            preconditions,
            regions,
            region_invs,
            entry_core,
            entry_overrides,
        );
        self.call_stack.pop();
        let elapsed_us = t0.elapsed().as_micros();
        if self.trace_hot {
            let stats_map = self.hot_stack.pop().unwrap_or_default();
            let _ = self.hot_child_us.pop();
            if let Some(parent_child) = self.hot_child_us.last_mut() {
                *parent_child = parent_child.saturating_add(elapsed_us);
            }
            let elapsed_ms = elapsed_us / 1000;
            if elapsed_ms >= 500
                || (res.is_err() && self.call_stack.is_empty())
                || res.as_ref().is_err_and(|e| e.contains("TIMEOUT"))
            {
                eprintln!(
                    "  [HOT] {} @ 0x{:x} ({} ms, ok={}, rips={}):",
                    name,
                    entry_rip,
                    elapsed_ms,
                    res.is_ok(),
                    stats_map.len()
                );
                let mut by_time: Vec<(u64, RipHotStats)> =
                    stats_map.iter().map(|(&r, s)| (r, s.clone())).collect();
                by_time.sort_by(|a, b| b.1.self_us.cmp(&a.1.self_us).then_with(|| a.0.cmp(&b.0)));
                let mut shown: HashSet<u64> = HashSet::new();
                for (rip, s) in by_time.iter().take(15) {
                    shown.insert(*rip);
                    eprintln!(
                        "    0x{:x}: self={:.1}ms visits={} fresh={} p1={} p2_ok={} rb_err={} rb_psn={} p2_wf={}{}",
                        rip,
                        (s.self_us as f64) / 1000.0,
                        s.visits,
                        s.fresh_slots,
                        s.pass1_hits,
                        s.pass2_ok,
                        s.pass2_rb_err,
                        s.pass2_rb_poison,
                        s.pass2_widen_false,
                        s.first_rb_err
                            .as_ref()
                            .map(|e| format!(" err={e}"))
                            .unwrap_or_default()
                    );
                }
                let mut by_edges: Vec<(u64, RipHotStats)> = stats_map
                    .into_iter()
                    .filter(|(r, s)| {
                        !shown.contains(r)
                            && (s.fresh_slots + s.pass2_ok + s.pass2_rb_err + s.pass2_rb_poison)
                                >= 3
                    })
                    .collect();
                by_edges.sort_by(|a, b| {
                    let ca =
                        a.1.fresh_slots + a.1.pass2_ok + a.1.pass2_rb_err + a.1.pass2_rb_poison;
                    let cb =
                        b.1.fresh_slots + b.1.pass2_ok + b.1.pass2_rb_err + b.1.pass2_rb_poison;
                    cb.cmp(&ca).then_with(|| a.0.cmp(&b.0))
                });
                if !by_edges.is_empty() {
                    eprintln!("    [HOT BY EDGES >= 3]:");
                    for (rip, s) in by_edges.iter().take(10) {
                        eprintln!(
                            "    0x{:x}: self={:.1}ms visits={} fresh={} p1={} p2_ok={} rb_err={} rb_psn={} p2_wf={}{}",
                            rip,
                            (s.self_us as f64) / 1000.0,
                            s.visits,
                            s.fresh_slots,
                            s.pass1_hits,
                            s.pass2_ok,
                            s.pass2_rb_err,
                            s.pass2_rb_poison,
                            s.pass2_widen_false,
                            s.first_rb_err
                                .as_ref()
                                .map(|e| format!(" err={e}"))
                                .unwrap_or_default()
                        );
                    }
                }
            }
        }
        if let Ok(ref cert) = res {
            if self.m2.as_ref().is_some_and(|m| m.verbose) {
                eprintln!(
                    "  [M2] certified {} @ 0x{:x} ({} blocks, {} ms)",
                    name,
                    entry_rip,
                    cert.base.blocks.len(),
                    elapsed_us / 1000
                );
            }
        }
        res
    }
    #[allow(clippy::too_many_arguments)]
    fn certify_function_inner(
        &mut self,
        name: String,
        entry_rip: u64,
        func_dag: &mut SymDag,
        ret_addr_node: u16,
        preconditions: Vec<Constraint>,
        regions: Vec<MemRegionSpec>,
        region_invs: Vec<RegionValInv>,
        entry_core: SymCoreState,
        entry_overrides: Vec<TrackedMemByte>,
    ) -> Result<OwnedCertifiedFunc, String> {
        // Pre-intern `Const(0)`, `Const(1)`, and `rsp_entry + 8` in `func_dag` BEFORE freezing `func_nodes`
        // so `exit_core` (`rsp = rsp_entry + 8`), `exit_overrides` (`Const(0)`), and `Inc`/`Dec` rules only use `< fn_len`!
        let zero_pre = func_dag.const_u64(0);
        let _one_pre = func_dag.const_u64(1);
        if let Some(init_rsp_n) = raw_word_node_w64(func_dag, &entry_core.regs, REG_RSP) {
            let raw_exit_rsp = func_dag.addr_offset(init_rsp_n, 8);
            let mut tmp_ctx = ProofCtx::new(preconditions.clone());
            tmp_ctx.import_premises_and_saturate(func_dag);
            let _ = tmp_ctx.normalize_node(func_dag, raw_exit_rsp);
        }

        let mut pre_ctx = ProofCtx::new(preconditions.clone());
        pre_ctx.import_premises_and_saturate(func_dag);
        prove_all_func_regions_valid(
            func_dag,
            &mut pre_ctx,
            &regions,
            self.rdata_base,
            self.rdata,
        )
        .map_err(|e| format!("{name} @ 0x{entry_rip:x}: {e}"))?;

        // Validate/prove `target_len_bound_step` for any `PtrInRegion` invariants in `region_invs`.
        let mut region_invs = region_invs;
        for inv in &mut region_invs {
            if let RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_len,
                ref mut min_rem_const_node,
                ref mut target_len_bound_step,
            } = inv.kind
            {
                let mc = func_dag.const_u64(min_rem_len);
                *min_rem_const_node = mc;
                let tlen = regions[target_region as usize].len_node;
                let st = pre_ctx
                    .prove_ule(func_dag, mc, tlen)
                    .ok_or_else(|| format!("{name}: PtrInRegion target len bound failed"))?;
                *target_len_bound_step = st;
            }
        }

        let num_func_vars = func_dag.num_vars;
        let func_nodes = func_dag.nodes.clone();
        let precond_steps = pre_ctx.steps;
        let fn_len = func_nodes.len() as u16;

        let func_entry_prs = if self.m3.is_some() {
            std::mem::take(&mut self.pending_entry_pub_ranges)
        } else {
            Vec::new()
        };
        let mut slots: Vec<BlockSlot> = Vec::new();
        let entry_ymm = self
            .function_uses_simd(entry_core.rip)
            .then(|| Box::new(uws_x86_ct::symbolic::simd::make_simd_entry_ymm()));
        slots.push(BlockSlot {
            num_vars: num_func_vars,
            outer_vars: num_func_vars,
            header_vars: Vec::new(),
            entry_node_len: fn_len,
            entry_nodes: std::rc::Rc::new(func_nodes.clone()),
            assumptions: preconditions.clone(),
            entry_core,
            entry_overrides: entry_overrides.clone(),
            loop_scope: None,
            parent_loop_scope: None,
            rep_done_slot: None,
            is_loop_header: false,
            widen_count: 0,
            widen_patches: Vec::new(),
            failed_widens: Vec::new(),
            explored: false,
            entry_pub_ranges: func_entry_prs.clone(),
            entry_ymm,
            final_block: None,
        });

        let stack_save_floor = if !regions.is_empty()
            && matches!(regions[0].kind, RegionKind::StackFrame)
            && (matches!(regions[0].default_class, RegionDefault::PubUnknown) || self.m3.is_some())
        {
            if let Some(&SymNode::Const(stack_len)) = func_nodes.get(regions[0].len_node as usize) {
                let scan_pushes_at = |start: u64| -> u64 {
                    let mut pb: u64 = 0;
                    let mut r = start;
                    for _ in 0..16 {
                        let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, r) else {
                            break;
                        };
                        match inst {
                            X86Inst::Push {
                                src_op: Operand::Reg(reg),
                            } if reg != REG_RSP => {
                                pb = pb.saturating_add(8);
                                r = r.wrapping_add(len as u64);
                            }
                            X86Inst::Nop => {
                                r = r.wrapping_add(len as u64);
                            }
                            X86Inst::Mov {
                                width: Width::W64,
                                dst: RegOrMem::Reg(reg),
                                src_op: Operand::Reg(src),
                                ..
                            } if reg == REG_RBP && src == REG_RSP => {
                                r = r.wrapping_add(len as u64);
                            }
                            _ => break,
                        }
                    }
                    pb
                };
                let mut push_bytes = scan_pushes_at(entry_rip);
                if push_bytes == 0 {
                    // Handle shrink-wrapped / tail-dispatch entry prologues (e.g.
                    // `test %r8b, %r8b; jne v2; jmp v1_legacy` in `install_sm_bundle_cert`):
                    // walk up to 4 non-stack-modifying entry instructions and check `Jcc`/`Jmp` targets.
                    let mut r = entry_rip;
                    for _ in 0..4 {
                        let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, r) else {
                            break;
                        };
                        let next = r.wrapping_add(len as u64);
                        match inst {
                            X86Inst::Jmp { target } => {
                                push_bytes = push_bytes.max(scan_pushes_at(target));
                                break;
                            }
                            X86Inst::Jcc { target, .. } => {
                                push_bytes = push_bytes
                                    .max(scan_pushes_at(target))
                                    .max(scan_pushes_at(next));
                                r = next;
                            }
                            X86Inst::Push { .. }
                            | X86Inst::Pop { .. }
                            | X86Inst::Call { .. }
                            | X86Inst::Ret
                            | X86Inst::Ud2
                            | X86Inst::Iretq => break,
                            X86Inst::AluBin {
                                dst: RegOrMem::Reg(reg),
                                ..
                            }
                            | X86Inst::Mov {
                                dst: RegOrMem::Reg(reg),
                                ..
                            } if reg == REG_RSP => break,
                            _ => {
                                r = next;
                            }
                        }
                    }
                }
                if push_bytes > 0 && stack_len >= push_bytes {
                    Some(stack_len - push_bytes)
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };

        let saved_widen = self.pending_header_widen.take();
        let saved_flag_consts = std::mem::take(&mut self.last_flag_consts);
        let (new_loop_headers, new_jump_targets, new_call_sites) =
            self.collect_loop_header_rips(entry_rip);
        let mut new_caller_target_req_vcs: HashMap<u64, u16> = HashMap::new();
        if self.m2.is_some() {
            for (ct, fts) in new_call_sites {
                if fts.len() >= 2 && !self.is_chkstk_at(ct) {
                    let mut union_mask = 0u16;
                    for ft in fts {
                        let dead = self.entry_dead_regs_cfg(ft);
                        for r in [3u8, 5, 6, 7, 12, 13, 14, 15] {
                            if !dead[r as usize] {
                                union_mask |= 1u16 << r;
                            }
                        }
                    }
                    if union_mask != 0 {
                        new_caller_target_req_vcs.insert(ct, union_mask);
                    }
                }
            }
        }
        let saved_loop_headers = std::mem::replace(&mut self.loop_header_rips, new_loop_headers);
        let saved_jump_targets = std::mem::replace(&mut self.cfg_jump_targets, new_jump_targets);
        let saved_caller_target_req_vcs =
            std::mem::replace(&mut self.caller_target_req_vcs, new_caller_target_req_vcs);
        let saved_region_invs =
            std::mem::replace(&mut self.current_region_invs, region_invs.clone());
        let saved_stack_save_floor =
            std::mem::replace(&mut self.current_stack_save_floor, stack_save_floor);
        let saved_written_offs = std::mem::take(&mut self.current_fn_written_offs);
        let saved_written_sym_regions = std::mem::replace(
            &mut self.current_fn_written_sym_regions,
            vec![false; regions.len()],
        );
        let saved_widen_depth = std::mem::replace(&mut self.widen_depth, 0);
        let saved_widen_depth_base = std::mem::replace(&mut self.widen_depth_base, 0);
        let saved_widen_rollbacks = std::mem::replace(&mut self.widen_rollbacks, 0);
        let saved_rip_poison_sigs = std::mem::take(&mut self.rip_poison_sigs);
        let saved_body_only = self.body_only_header.take();
        let saved_prejoin = self.prejoin_state.take();
        let saved_alt_no_widen = self.alt_ret_no_widen_slot.take();
        let mut ret_sites: Vec<RetSite> = Vec::new();
        let dfs_res = self.explore_block_dfs(
            &name,
            num_func_vars,
            ret_addr_node,
            &func_nodes,
            &regions,
            0,
            &mut Vec::new(),
            &mut slots,
            &mut ret_sites,
        );
        let fn_written_offs = if dfs_res.is_ok() {
            std::mem::take(&mut self.current_fn_written_offs)
        } else {
            HashSet::new()
        };
        self.pending_header_widen = saved_widen;
        self.last_flag_consts = saved_flag_consts;
        self.loop_header_rips = saved_loop_headers;
        self.cfg_jump_targets = saved_jump_targets;
        self.caller_target_req_vcs = saved_caller_target_req_vcs;
        self.current_region_invs = saved_region_invs;
        self.current_stack_save_floor = saved_stack_save_floor;
        self.current_fn_written_offs = saved_written_offs;
        self.current_fn_written_sym_regions = saved_written_sym_regions;
        self.widen_depth = saved_widen_depth;
        self.widen_depth_base = saved_widen_depth_base;
        self.widen_rollbacks = saved_widen_rollbacks;
        self.rip_poison_sigs = saved_rip_poison_sigs;
        self.body_only_header = saved_body_only;
        self.prejoin_state = saved_prejoin;
        self.alt_ret_no_widen_slot = saved_alt_no_widen;
        dfs_res?;

        let entry_func_node_len = func_nodes.len() as u16;
        let mut func_nodes = func_nodes;
        let mut num_exit_vars = num_func_vars;
        // Per existential exit var `k` (`0..num_exit_vars - num_func_vars`), stores the
        // witness node in each `ret_sites[ri]`!
        let mut exit_var_witnesses: Vec<Vec<u16>> = Vec::new();
        let mut use_alt_for_ret: Vec<bool> = vec![false; ret_sites.len()];
        let mut alt_exit_spec: Option<OwnedAltExitSpec> = None;

        let extract_qword_node = |dag: &mut SymDag, bytes: [AbsByte; 8]| -> Option<u16> {
            if bytes.iter().all(|b| matches!(b, AbsByte::Const(_))) {
                let mut raw = [0u8; 8];
                for k in 0..8 {
                    if let AbsByte::Const(c) = bytes[k] {
                        raw[k] = c;
                    }
                }
                return Some(dag.const_u64(u64::from_le_bytes(raw)));
            }
            if let AbsByte::PubExpr {
                node: n0,
                byte_idx: 0,
            } = bytes[0]
            {
                if (1..8).all(|k| {
                    matches!(
                        bytes[k],
                        AbsByte::PubExpr { node, byte_idx } if node == n0 && byte_idx == (k as u8)
                    )
                }) {
                    return Some(n0);
                }
            }
            None
        };
        let extract_zext_qword = |dag: &mut SymDag, b8: [AbsByte; 8]| -> Option<u16> {
            extract_qword_node(dag, b8).or_else(|| {
                let zext_k = [1usize, 2, 4].into_iter().find(|&k| {
                    let mut single_node: Option<u16> = None;
                    let lo_ok = (0..k).all(|j| match b8[j] {
                        AbsByte::Const(_) => true,
                        AbsByte::PubExpr { node, .. } => match single_node {
                            None => {
                                single_node = Some(node);
                                true
                            }
                            Some(prev) => prev == node,
                        },
                        _ => false,
                    });
                    lo_ok && (k..8).all(|j| b8[j] == AbsByte::Const(0))
                });
                if let Some(k) = zext_k {
                    let mut pb = [uws_x86_ct::symbolic::domain::AbsBytePub::Const(0); 8];
                    for j in 0..k {
                        pb[j] = match b8[j] {
                            AbsByte::Const(c) => uws_x86_ct::symbolic::domain::AbsBytePub::Const(c),
                            AbsByte::PubExpr { node, byte_idx } => {
                                uws_x86_ct::symbolic::domain::AbsBytePub::SymByte { node, byte_idx }
                            }
                            _ => unreachable!(),
                        };
                    }
                    return Some(dag.pack_bytes(pb));
                }
                None
            })
        };
        let intern_fn_const = |fnodes: &mut Vec<SymNode>, c: u64| -> u16 {
            if let Some(pos) = fnodes
                .iter()
                .position(|n| matches!(*n, SymNode::Const(v) if v == c))
            {
                pos as u16
            } else {
                let idx = fnodes.len() as u16;
                fnodes.push(SymNode::Const(c));
                idx
            }
        };
        let ub_grid: &[u64] = &[
            0, 1, 7, 8, 15, 16, 22, 24, 31, 32, 35, 36, 48, 56, 63, 64, 72, 96, 127, 128, 192, 255,
            256, 300, 512, 1024, 1198, 1220, 1338, 1360, 1460, 1500, 1514, 1600, 2048, 4096, 6226,
            6258, 6280, 16384, 16385, 16406, 16500, 16640, 16645, 65535, 65536,
        ];
        let entry_bound_nodes: Vec<u16> = if self.m2.is_some() && !ret_sites.is_empty() {
            let mut v = Vec::new();
            for reg in &regions[3..] {
                if (reg.len_node as usize) < (entry_func_node_len as usize)
                    && !matches!(func_nodes[reg.len_node as usize], SymNode::Const(_))
                    && !v.contains(&reg.len_node)
                {
                    v.push(reg.len_node);
                }
            }
            for ni in 0..(entry_func_node_len as usize) {
                if let SymNode::Var(vid) = func_nodes[ni] {
                    if vid >= 2 && !v.contains(&(ni as u16)) {
                        v.push(ni as u16);
                    }
                }
            }
            v
        } else {
            Vec::new()
        };

        // Detect 2-exit `Option<StructWithSlice>` sret parsers (`sret[0..8] == 0` for `None`,
        // `sret[0..8] = ptr_in_r_src` + `sret[8..16] = len` for `Some`) before inferring exit state!
        // Root entry points have `ret_addr_node == Const(sentinel_rip)` and must keep `alt_exit = None`.
        let mut sret_opt_split: Option<(u8, u8, Vec<u16>, Vec<u16>)> = None;
        if self.m2.is_some()
            && ret_sites.len() >= 2
            && !matches!(func_nodes[ret_addr_node as usize], SymNode::Const(_))
        {
            'find_sret: for r_sret in 3..regions.len() {
                if !matches!(regions[r_sret].kind, RegionKind::BufferRw) {
                    continue;
                }
                let mut ptr_nodes: Vec<u16> = Vec::with_capacity(ret_sites.len());
                let mut is_zero: Vec<bool> = Vec::with_capacity(ret_sites.len());
                let mut all_have_ptr = true;
                for rs in &mut ret_sites {
                    let mut b8 = [AbsByte::Secret; 8];
                    for k in 0..8 {
                        b8[k] = lookup_override_abs_exec(
                            &rs.post_ret_ovs,
                            rs.post_ret_ovs.len(),
                            r_sret as u8,
                            k as u32,
                        );
                    }
                    if let Some(pn) = extract_qword_node(&mut rs.dag, b8) {
                        is_zero.push(rs.dag.eval_ground_u64(pn) == Some(0));
                        ptr_nodes.push(pn);
                    } else {
                        all_have_ptr = false;
                        break;
                    }
                }
                if !all_have_ptr {
                    continue;
                }
                let n_zero = is_zero.iter().filter(|&&z| z).count();
                if n_zero == 0 || n_zero == ret_sites.len() {
                    continue;
                }
                // Check if all non-zero (`Some`) ret_sites also have a public `q_len` at `(r_sret, 8..16)`
                // forming a valid sub-slice of some input region `r_src`!
                let mut len_nodes: Vec<u16> = vec![0; ret_sites.len()];
                let mut all_some_have_len = true;
                for (ri, rs) in ret_sites.iter_mut().enumerate() {
                    if is_zero[ri] {
                        len_nodes[ri] = rs.dag.const_u64(0);
                        continue;
                    }
                    let mut b8 = [AbsByte::Secret; 8];
                    for k in 0..8 {
                        b8[k] = lookup_override_abs_exec(
                            &rs.post_ret_ovs,
                            rs.post_ret_ovs.len(),
                            r_sret as u8,
                            8 + (k as u32),
                        );
                    }
                    if let Some(ln) = extract_qword_node(&mut rs.dag, b8) {
                        len_nodes[ri] = ln;
                    } else {
                        all_some_have_len = false;
                        break;
                    }
                }
                if !all_some_have_len {
                    continue;
                }
                for r_src in 3..regions.len() {
                    if r_src == r_sret
                        || matches!(
                            regions[r_src].kind,
                            RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
                        )
                    {
                        continue;
                    }
                    let src_reg = regions[r_src];
                    let all_in_src = ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        if is_zero[ri] {
                            return true;
                        }
                        let qp = ptr_nodes[ri];
                        let ql = len_nodes[ri];
                        rs.ctx.prove_slice_in_region_depth(
                            &mut rs.dag,
                            src_reg.base_node,
                            src_reg.len_node,
                            qp,
                            ql,
                            3,
                            4,
                        )
                    });
                    if all_in_src {
                        use_alt_for_ret = is_zero;
                        sret_opt_split = Some((r_sret as u8, r_src as u8, ptr_nodes, len_nodes));
                        break 'find_sret;
                    }
                }
            }
        }

        // Detect 2-exit `Option<&[u8]>` register-pair parsers (`RAX == 0` for `None`,
        // `RAX = ptr_in_r_src`, `RDX = len` for `Some`, e.g. `extract_etag`).
        let mut reg_opt_split: Option<(u8, Vec<u16>, Vec<u16>)> = None;
        if sret_opt_split.is_none()
            && self.m2.is_some()
            && ret_sites.len() >= 2
            && !matches!(func_nodes[ret_addr_node as usize], SymNode::Const(_))
        {
            let mut ptr_nodes: Vec<u16> = Vec::with_capacity(ret_sites.len());
            let mut is_zero: Vec<bool> = Vec::with_capacity(ret_sites.len());
            let mut has_one_disc = false;
            let mut all_have_ptr = true;
            for rs in &mut ret_sites {
                let mut b8 = [AbsByte::Secret; 8];
                b8.copy_from_slice(&rs.post_ret_regs[0..8]);
                if let Some(pn) = extract_qword_node(&mut rs.dag, b8) {
                    let gv = rs.dag.eval_ground_u64(pn);
                    let z = gv == Some(0);
                    if !z && gv == Some(1) {
                        has_one_disc = true;
                        break;
                    }
                    is_zero.push(z);
                    ptr_nodes.push(pn);
                } else {
                    all_have_ptr = false;
                    break;
                }
            }
            let n_zero = is_zero.iter().filter(|&&z| z).count();
            if all_have_ptr && !has_one_disc && n_zero > 0 && n_zero < ret_sites.len() {
                let mut len_nodes: Vec<u16> = vec![0; ret_sites.len()];
                let mut all_some_have_len = true;
                for (ri, rs) in ret_sites.iter_mut().enumerate() {
                    if is_zero[ri] {
                        len_nodes[ri] = rs.dag.const_u64(0);
                        continue;
                    }
                    let mut b8 = [AbsByte::Secret; 8];
                    b8.copy_from_slice(&rs.post_ret_regs[16..24]);
                    if let Some(ln) = extract_qword_node(&mut rs.dag, b8) {
                        len_nodes[ri] = ln;
                    } else {
                        all_some_have_len = false;
                        break;
                    }
                }
                if all_some_have_len {
                    'find_reg: for pass_rdata in [false, true] {
                        let start_idx = if pass_rdata { 2 } else { 3 };
                        for r_src in start_idx..regions.len() {
                            let is_rdata = matches!(regions[r_src].kind, RegionKind::ImageRdata);
                            if is_rdata != pass_rdata
                                || matches!(regions[r_src].kind, RegionKind::StackRetAddr { .. })
                            {
                                continue;
                            }
                            let src_reg = regions[r_src];
                            if (src_reg.base_node as usize) >= (entry_func_node_len as usize)
                                || (src_reg.len_node as usize) >= (entry_func_node_len as usize)
                            {
                                continue;
                            }
                            let saved: Vec<(usize, usize)> = ret_sites
                                .iter()
                                .map(|rs| (rs.ctx.steps.len(), rs.dag.nodes.len()))
                                .collect();
                            let all_in_src = ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                                if is_zero[ri] {
                                    return true;
                                }
                                let qp = ptr_nodes[ri];
                                let ql = len_nodes[ri];
                                rs.ctx.prove_slice_in_region_depth(
                                    &mut rs.dag,
                                    src_reg.base_node,
                                    src_reg.len_node,
                                    qp,
                                    ql,
                                    5,
                                    5,
                                )
                            });
                            if all_in_src {
                                use_alt_for_ret = is_zero;
                                reg_opt_split = Some((r_src as u8, ptr_nodes, len_nodes));
                                break 'find_reg;
                            }
                            for (ri, rs) in ret_sites.iter_mut().enumerate() {
                                rs.ctx.rollback_to(&mut rs.dag, saved[ri].0, saved[ri].1);
                            }
                        }
                    }
                }
            }
        }

        // Detect 2-exit `Option<usize>` register-pair returns (`RAX == 0` for `None`,
        // `RAX == 1`, `RDX = bounded_usize` for `Some`, e.g. `poll_tcp_tx` / `send_next_chunk`)
        // when at least one `None` return site leaves `RDX` stale/unbounded/Secret.
        // Detect 2-exit `Option<usize>` returners in `(RAX, RDX)` OR Win64 sret `(r_sret, 0..16)`
        // (`tag == 0` for `None`, `tag == 1` + bounded payload `<= ub` for `Some`, e.g.
        // `poll_tcp_tx`, `write_closed_rst_reply`, `TcpConn::handle_segment`, `handle_frame_http`,
        // `handle_frame_https`).
        enum OptUsizeSplitTarget {
            RegRaxRdx,
            Sret(u8, u32),
        }
        let mut opt_usize_split: Option<(
            OptUsizeSplitTarget,
            Option<Vec<u16>>,
            Vec<u16>,
            Option<u64>,
            Vec<u16>,
        )> = None;
        if sret_opt_split.is_none()
            && reg_opt_split.is_none()
            && self.m2.is_some()
            && ret_sites.len() >= 2
            && !matches!(func_nodes[ret_addr_node as usize], SymNode::Const(_))
            && func_nodes.len() + 16 < uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
        {
            let mut last_rax_fail: Option<String> = None;
            let try_opt_usize = |split_tgt: OptUsizeSplitTarget,
                                 ret_sites: &mut [RetSite],
                                 use_alt_for_ret: &mut Vec<bool>,
                                 fail_reason: &mut Option<String>|
             -> Option<(
                OptUsizeSplitTarget,
                Option<Vec<u16>>,
                Vec<u16>,
                Option<u64>,
                Vec<u16>,
            )> {
                let read_tag_bytes = |rs: &RetSite| -> [AbsByte; 8] {
                    let mut b8 = [AbsByte::Secret; 8];
                    match split_tgt {
                        OptUsizeSplitTarget::RegRaxRdx => {
                            b8.copy_from_slice(&rs.post_ret_regs[0..8]);
                        }
                        OptUsizeSplitTarget::Sret(r_sret, _) => {
                            for k in 0..8 {
                                b8[k] = lookup_override_abs_exec(
                                    &rs.post_ret_ovs,
                                    rs.post_ret_ovs.len(),
                                    r_sret,
                                    k as u32,
                                );
                            }
                        }
                    }
                    b8
                };
                let read_val_bytes = |rs: &RetSite| -> [AbsByte; 8] {
                    let mut b8 = [AbsByte::Secret; 8];
                    match split_tgt {
                        OptUsizeSplitTarget::RegRaxRdx => {
                            b8.copy_from_slice(&rs.post_ret_regs[16..24]);
                        }
                        OptUsizeSplitTarget::Sret(r_sret, payload_off) => {
                            for k in 0..8 {
                                b8[k] = lookup_override_abs_exec(
                                    &rs.post_ret_ovs,
                                    rs.post_ret_ovs.len(),
                                    r_sret,
                                    payload_off + (k as u32),
                                );
                            }
                        }
                    }
                    b8
                };
                let mut is_zero: Vec<bool> = Vec::with_capacity(ret_sites.len());
                let mut tag_nodes: Vec<u16> = Vec::with_capacity(ret_sites.len());
                let mut primary_tag_all_one = true;
                for rs in ret_sites.iter_mut() {
                    let b8 = read_tag_bytes(rs);
                    let (s_d, n_d) = (rs.ctx.steps.len(), rs.dag.nodes.len());
                    let mut disc_opt = if let Some(pn) = extract_qword_node(&mut rs.dag, b8) {
                        rs.dag.eval_ground_u64(pn).or_else(|| {
                            let c0 = rs.dag.const_u64(0);
                            if rs.ctx.prove_eq(&mut rs.dag, pn, c0).is_some() {
                                Some(0)
                            } else {
                                let c1 = rs.dag.const_u64(1);
                                if rs.ctx.prove_eq(&mut rs.dag, pn, c1).is_some() {
                                    Some(1)
                                } else {
                                    None
                                }
                            }
                        })
                    } else if let AbsByte::PubExpr {
                        node: n0,
                        byte_idx: 0,
                    } = b8[0]
                    {
                        if (1..4).all(|k| {
                                matches!(
                                    b8[k],
                                    AbsByte::PubExpr { node, byte_idx } if node == n0 && byte_idx == (k as u8)
                                )
                            }) && (4..8).all(|k| b8[k] == AbsByte::Const(0))
                            {
                                rs.dag.eval_ground_u64(n0)
                            } else {
                                None
                            }
                    } else {
                        None
                    };
                    if disc_opt.is_none() {
                        if let AbsByte::PubExpr {
                            node: n0,
                            byte_idx: 0,
                        } = b8[0]
                        {
                            if (1..8).all(|k| b8[k] == AbsByte::Const(0)) {
                                let c0 = rs.dag.const_u64(0);
                                if rs.ctx.prove_eq(&mut rs.dag, n0, c0).is_some() {
                                    disc_opt = Some(0);
                                } else {
                                    let c1 = rs.dag.const_u64(1);
                                    if rs.ctx.prove_eq(&mut rs.dag, n0, c1).is_some() {
                                        disc_opt = Some(1);
                                    }
                                }
                            }
                        }
                    }
                    match disc_opt {
                        Some(0) => {
                            is_zero.push(true);
                            tag_nodes.push(rs.dag.const_u64(0));
                        }
                        Some(1) => {
                            is_zero.push(false);
                            tag_nodes.push(rs.dag.const_u64(1));
                        }
                        _ => {
                            // Also allow a symbolic boolean discriminant `0 <= tag <= 1`
                            // (e.g. `test %rbx, %rbx; setne %al; movzbl %al, %eax` at the end
                            // of `http_plain_exchange`) on sites whose payload `val` is bounded!
                            rs.ctx.rollback_to(&mut rs.dag, s_d, n_d);
                            let sym_bool_tag = extract_zext_qword(&mut rs.dag, b8).and_then(|tn| {
                                let c1 = rs.dag.const_u64(1);
                                rs.ctx.prove_ule_depth(&mut rs.dag, tn, c1, 2).map(|_| tn)
                            });
                            if let Some(tn) = sym_bool_tag {
                                primary_tag_all_one = false;
                                is_zero.push(false);
                                tag_nodes.push(tn);
                            } else {
                                rs.ctx.rollback_to(&mut rs.dag, s_d, n_d);
                                if let Some(fr) = fail_reason.as_mut() {
                                    *fr = format!(
                                        "tag_fail(ri={},blk={},rax0={:?},rdx0={:?})",
                                        is_zero.len(),
                                        rs.block_idx,
                                        b8[0],
                                        read_val_bytes(rs)[0],
                                    );
                                }
                                return None;
                            }
                        }
                    }
                }
                let n_zero = is_zero.iter().filter(|&&z| z).count();
                if n_zero == 0 || n_zero == ret_sites.len() {
                    if let Some(fr) = fail_reason.as_mut() {
                        *fr = format!("all_same_tag(n_zero={n_zero}/{})", ret_sites.len());
                    }
                    return None;
                }
                let mut val_nodes: Vec<u16> = vec![0; ret_sites.len()];
                for (ri, rs) in ret_sites.iter_mut().enumerate() {
                    if is_zero[ri] {
                        val_nodes[ri] = rs.dag.const_u64(0);
                        continue;
                    }
                    let b8 = read_val_bytes(rs);
                    let vn_opt = extract_zext_qword(&mut rs.dag, b8);
                    if let Some(vn) = vn_opt {
                        val_nodes[ri] = vn;
                    } else {
                        if let Some(fr) = fail_reason.as_mut() {
                            *fr = format!("val_fail(ri={ri},blk={},b8={b8:?})", rs.block_idx,);
                        }
                        return None;
                    }
                }
                let mut const_ubs: Vec<u64> = ub_grid.to_vec();
                for reg in &regions[3..] {
                    if let Some(&SymNode::Const(rl)) = func_nodes.get(reg.len_node as usize) {
                        if rl <= 65536 && !const_ubs.contains(&rl) {
                            const_ubs.push(rl);
                        }
                    }
                }
                const_ubs.sort_unstable();
                let mut some_ub: Option<u64> = None;
                for &ub in &const_ubs {
                    let saved: Vec<(usize, usize)> = ret_sites
                        .iter()
                        .map(|rs| (rs.ctx.steps.len(), rs.dag.nodes.len()))
                        .collect();
                    let ok = ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        if is_zero[ri] {
                            return true;
                        }
                        let c_ub = rs.dag.const_u64(ub);
                        rs.ctx
                            .prove_ule_depth(&mut rs.dag, val_nodes[ri], c_ub, 2)
                            .is_some()
                    });
                    if ok {
                        some_ub = Some(ub);
                        break;
                    }
                    for (ri, rs) in ret_sites.iter_mut().enumerate() {
                        rs.ctx.rollback_to(&mut rs.dag, saved[ri].0, saved[ri].1);
                    }
                }
                let mut some_entry_ubs: Vec<u16> = Vec::new();
                for &pn in &entry_bound_nodes {
                    if some_entry_ubs.len() >= 16 {
                        break;
                    }
                    let saved: Vec<(usize, usize)> = ret_sites
                        .iter()
                        .map(|rs| (rs.ctx.steps.len(), rs.dag.nodes.len()))
                        .collect();
                    let ok = ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        is_zero[ri]
                            || rs
                                .ctx
                                .prove_ule_depth(&mut rs.dag, val_nodes[ri], pn, 2)
                                .is_some()
                    });
                    if ok {
                        some_entry_ubs.push(pn);
                    } else {
                        for (ri, rs) in ret_sites.iter_mut().enumerate() {
                            rs.ctx.rollback_to(&mut rs.dag, saved[ri].0, saved[ri].1);
                        }
                    }
                }
                if some_ub.is_some()
                    || !some_entry_ubs.is_empty()
                    || (self.m3.is_some() && matches!(split_tgt, OptUsizeSplitTarget::RegRaxRdx))
                {
                    *use_alt_for_ret = is_zero;
                    return Some((
                        split_tgt,
                        (!primary_tag_all_one).then_some(tag_nodes),
                        val_nodes,
                        some_ub,
                        some_entry_ubs,
                    ));
                }
                if let Some(fr) = fail_reason.as_mut() {
                    let c_max = const_ubs.last().copied().unwrap_or(65536);
                    let bad: Vec<(usize, usize, Option<SymNode>)> = ret_sites
                        .iter_mut()
                        .enumerate()
                        .filter(|&(ri, _)| !is_zero[ri])
                        .filter_map(|(ri, rs)| {
                            let saved = (rs.ctx.steps.len(), rs.dag.nodes.len());
                            let c_ub = rs.dag.const_u64(c_max);
                            let ok = rs
                                .ctx
                                .prove_ule_depth(&mut rs.dag, val_nodes[ri], c_ub, 2)
                                .is_some();
                            let n = rs.dag.nodes.get(val_nodes[ri] as usize).copied();
                            rs.ctx.rollback_to(&mut rs.dag, saved.0, saved.1);
                            if !ok {
                                Some((ri, rs.block_idx, n))
                            } else {
                                None
                            }
                        })
                        .take(4)
                        .collect();
                    *fr = format!("ub_fail(n_zero={n_zero}/{},bad={bad:?})", ret_sites.len());
                }
                None
            };

            let mut unused_reason: Option<String> = None;
            for r_sret in 3..regions.len() {
                if !matches!(regions[r_sret].kind, RegionKind::BufferRw) {
                    continue;
                }
                let mut payload_offs: Vec<u32> = vec![8];
                for rs in &ret_sites {
                    for ov in &rs.post_ret_ovs {
                        if ov.region_idx == (r_sret as u8)
                            && ov.off >= 16
                            && ov.off <= 120
                            && ov.off % 8 == 0
                            && !payload_offs.contains(&ov.off)
                        {
                            payload_offs.push(ov.off);
                        }
                    }
                }
                payload_offs[1..].sort_unstable();
                for payload_off in payload_offs {
                    if let Some(found) = try_opt_usize(
                        OptUsizeSplitTarget::Sret(r_sret as u8, payload_off),
                        &mut ret_sites,
                        &mut use_alt_for_ret,
                        &mut unused_reason,
                    ) {
                        opt_usize_split = Some(found);
                        break;
                    }
                }
                if opt_usize_split.is_some() {
                    break;
                }
            }
            if opt_usize_split.is_none() {
                if self.trace_hot && slots.len() >= 50 {
                    last_rax_fail = Some(String::new());
                }
                opt_usize_split = try_opt_usize(
                    OptUsizeSplitTarget::RegRaxRdx,
                    &mut ret_sites,
                    &mut use_alt_for_ret,
                    &mut last_rax_fail,
                );
            }
            if self.trace_hot && slots.len() >= 50 {
                if let Some((ref st, ref sym_tags, _, ub, _)) = opt_usize_split {
                    let kind = match st {
                        OptUsizeSplitTarget::RegRaxRdx => "rax_rdx",
                        OptUsizeSplitTarget::Sret(_, _) => "sret",
                    };
                    let n_zero = use_alt_for_ret.iter().filter(|&&z| z).count();
                    eprintln!(
                        "  [HOT OPT-SPLIT OK] {name} kind={kind} sym_tag={} n_ret={} n_zero={n_zero} some_ub={ub:?}",
                        sym_tags.is_some(),
                        ret_sites.len()
                    );
                } else {
                    eprintln!(
                        "  [HOT OPT-SPLIT NONE] {name} n_ret={} reason={}",
                        ret_sites.len(),
                        last_rax_fail.as_deref().unwrap_or("?"),
                    );
                }
            }
        }

        enum OptSliceSplitTarget {
            Sret(u8),
            RegRaxRdx,
        }
        let opt_slice_split = if let Some((r_sret, r_src, ptr_nodes, len_nodes)) = sret_opt_split {
            Some((
                OptSliceSplitTarget::Sret(r_sret),
                r_src,
                ptr_nodes,
                len_nodes,
            ))
        } else if let Some((r_src, ptr_nodes, len_nodes)) = reg_opt_split {
            Some((OptSliceSplitTarget::RegRaxRdx, r_src, ptr_nodes, len_nodes))
        } else {
            None
        };

        let mut bool_out_split = false;
        let mut nonzero_rax_nodes: Vec<Option<u16>> = Vec::new();
        if self.m3.is_some()
            && opt_slice_split.is_none()
            && opt_usize_split.is_none()
            && ret_sites.len() >= 2
            && !matches!(func_nodes[ret_addr_node as usize], SymNode::Const(_))
        {
            let mut is_zero: Vec<bool> = Vec::with_capacity(ret_sites.len());
            let mut rax_nodes: Vec<Option<u16>> = Vec::with_capacity(ret_sites.len());
            let mut all_bool_rax = true;
            for rs in &mut ret_sites {
                if rs.post_ret_regs[0..8] == [AbsByte::Const(0); 8] {
                    is_zero.push(true);
                    rax_nodes.push(None);
                } else {
                    let mut b8 = [AbsByte::Secret; 8];
                    b8.copy_from_slice(&rs.post_ret_regs[0..8]);
                    let Some(rn) = extract_zext_qword(&mut rs.dag, b8) else {
                        all_bool_rax = false;
                        break;
                    };
                    let (s0, n0) = (rs.ctx.steps.len(), rs.dag.nodes.len());
                    let c1 = rs.dag.const_u64(1);
                    if rs.ctx.prove_ule_depth(&mut rs.dag, c1, rn, 2).is_none() {
                        rs.ctx.rollback_to(&mut rs.dag, s0, n0);
                        all_bool_rax = false;
                        break;
                    }
                    is_zero.push(false);
                    rax_nodes.push(Some(rn));
                }
            }
            if all_bool_rax {
                let n_zero = is_zero.iter().filter(|&&z| z).count();
                if n_zero > 0 && n_zero < ret_sites.len() {
                    let pri_idxs: Vec<usize> =
                        (0..ret_sites.len()).filter(|&ri| !is_zero[ri]).collect();
                    let alt_idxs: Vec<usize> =
                        (0..ret_sites.len()).filter(|&ri| is_zero[ri]).collect();
                    let has_diff = (3..regions.len()).any(|r_idx| {
                        if !matches!(regions[r_idx].kind, RegionKind::BufferRw) {
                            return false;
                        }
                        let r = r_idx as u8;
                        let ov_diff = (0u32..144).any(|off| {
                            let pri_pub = pri_idxs.iter().all(|&ri| {
                                matches!(
                                    lookup_override_abs_exec(
                                        &ret_sites[ri].post_ret_ovs,
                                        ret_sites[ri].post_ret_ovs.len(),
                                        r,
                                        off,
                                    ),
                                    AbsByte::Const(_) | AbsByte::PubExpr { .. }
                                )
                            });
                            let alt_sec = alt_idxs.iter().any(|&ri| {
                                matches!(
                                    lookup_override_abs_exec(
                                        &ret_sites[ri].post_ret_ovs,
                                        ret_sites[ri].post_ret_ovs.len(),
                                        r,
                                        off,
                                    ),
                                    AbsByte::Secret
                                )
                            });
                            pri_pub && alt_sec
                        });
                        let pr_diff =
                            !matches!(regions[r_idx].default_class, RegionDefault::PubUnknown)
                                && pri_idxs.iter().all(|&ri| {
                                    ret_sites[ri]
                                        .post_ret_pub_ranges
                                        .iter()
                                        .any(|pr| pr.region_idx == r)
                                })
                                && alt_idxs.iter().any(|&ri| {
                                    !ret_sites[ri]
                                        .post_ret_pub_ranges
                                        .iter()
                                        .any(|pr| pr.region_idx == r)
                                });
                        ov_diff || pr_diff
                    });
                    if has_diff {
                        use_alt_for_ret = is_zero;
                        nonzero_rax_nodes = rax_nodes;
                        bool_out_split = true;
                    }
                }
            }
        }

        let mut sret_opt_tag_split: Option<u8> = None;
        if self.m3.is_some()
            && opt_slice_split.is_none()
            && opt_usize_split.is_none()
            && !bool_out_split
            && ret_sites.len() >= 2
            && !matches!(func_nodes[ret_addr_node as usize], SymNode::Const(_))
        {
            'find_sret_tag: for r_sret in 3..regions.len() {
                if !matches!(regions[r_sret].kind, RegionKind::BufferRw) || regions[r_sret].is_dma {
                    continue;
                }
                let r = r_sret as u8;
                let mut is_zero = Vec::with_capacity(ret_sites.len());
                let mut valid = true;
                for rs in &ret_sites {
                    let b0 =
                        lookup_override_abs_exec(&rs.post_ret_ovs, rs.post_ret_ovs.len(), r, 0);
                    let b1 =
                        lookup_override_abs_exec(&rs.post_ret_ovs, rs.post_ret_ovs.len(), r, 1);
                    match (b0, b1) {
                        (AbsByte::Const(1), AbsByte::Const(0)) => is_zero.push(false),
                        (AbsByte::Const(0), AbsByte::Const(0)) => is_zero.push(true),
                        _ => {
                            valid = false;
                            break;
                        }
                    }
                }
                if !valid {
                    continue;
                }
                let n_zero = is_zero.iter().filter(|&&z| z).count();
                if n_zero == 0 || n_zero == ret_sites.len() {
                    continue;
                }
                let pri_idxs: Vec<usize> =
                    (0..ret_sites.len()).filter(|&ri| !is_zero[ri]).collect();
                let alt_idxs: Vec<usize> = (0..ret_sites.len()).filter(|&ri| is_zero[ri]).collect();
                let has_diff = (2u32..64).any(|off| {
                    let pri_pub = pri_idxs.iter().all(|&ri| {
                        matches!(
                            lookup_override_abs_exec(
                                &ret_sites[ri].post_ret_ovs,
                                ret_sites[ri].post_ret_ovs.len(),
                                r,
                                off,
                            ),
                            AbsByte::Const(_) | AbsByte::PubExpr { .. }
                        )
                    });
                    let alt_sec = alt_idxs.iter().any(|&ri| {
                        matches!(
                            lookup_override_abs_exec(
                                &ret_sites[ri].post_ret_ovs,
                                ret_sites[ri].post_ret_ovs.len(),
                                r,
                                off,
                            ),
                            AbsByte::Secret
                        )
                    });
                    pri_pub && alt_sec
                });
                if has_diff {
                    use_alt_for_ret = is_zero;
                    sret_opt_tag_split = Some(r);
                    break 'find_sret_tag;
                }
            }
        }

        let (mut exit_core, mut exit_overrides, mut postconditions) = if ret_sites.is_empty() {
            if self.m2.is_some() {
                let mut regs = [AbsByte::Secret; 128];
                // Preserve valid in-stack `RSP` in the unreachable post-call `exit_core` of a
                // diverging (`-> !`) callee so callers' unreachable post-call blocks still pass
                // frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_block_exec`'s `check_sym_rsp_in_stack_region`.
                regs[32..40].copy_from_slice(&entry_core.regs[32..40]);
                let ec = SymCoreState {
                    regs,
                    flags: SymFlags {
                        cf: AbsFlag::Secret,
                        pf: AbsFlag::Secret,
                        af: AbsFlag::Secret,
                        zf: AbsFlag::Secret,
                        sf: AbsFlag::Secret,
                        of: AbsFlag::Secret,
                        df: AbsFlag::Const(false),
                        if_flag: AbsFlag::Const(false),
                    },
                    rip: 0,
                };
                (
                    ec,
                    Vec::new(),
                    vec![Constraint::Ne {
                        a: zero_pre,
                        b: zero_pre,
                    }],
                )
            } else {
                return Err(format!(
                    "{name} @ 0x{entry_rip:x}: function has zero reachable Ret blocks"
                ));
            }
        } else if let Some((split_target, r_src, ptr_nodes, len_nodes)) = opt_slice_split {
            let clone_ret_site = |rs: &RetSite| RetSite {
                block_idx: rs.block_idx,
                dag: rs.dag.clone(),
                ctx: rs.ctx.clone(),
                rsp_hint: rs.rsp_hint,
                ret_mem: rs.ret_mem,
                ret_val_eq_step: rs.ret_val_eq_step,
                new_rsp_raw_node: rs.new_rsp_raw_node,
                new_rsp_node: rs.new_rsp_node,
                new_rsp_eq_step: rs.new_rsp_eq_step,
                post_ret_regs: rs.post_ret_regs,
                post_ret_flags: rs.post_ret_flags,
                post_ret_ovs: rs.post_ret_ovs.clone(),
                post_ret_pub_ranges: rs.post_ret_pub_ranges.clone(),
            };
            let primary_refs: Vec<RetSite> = ret_sites
                .iter()
                .enumerate()
                .filter(|&(ri, _)| !use_alt_for_ret[ri])
                .map(|(_, rs)| clone_ret_site(rs))
                .collect();
            let alt_refs: Vec<RetSite> = ret_sites
                .iter()
                .enumerate()
                .filter(|&(ri, _)| use_alt_for_ret[ri])
                .map(|(_, rs)| clone_ret_site(rs))
                .collect();
            let (mut ec, mut eo) = infer_func_exit_state(&func_nodes, &regions, &primary_refs);
            let (mut alt_ec, alt_eo) = infer_func_exit_state(&func_nodes, &regions, &alt_refs);
            if matches!(split_target, OptSliceSplitTarget::RegRaxRdx) {
                alt_ec.regs[0..8].copy_from_slice(&[AbsByte::Const(0); 8]);
            }
            alt_exit_spec = Some(OwnedAltExitSpec {
                postconditions: Vec::new(),
                exit_core: alt_ec,
                exit_overrides: alt_eo,
            });
            // Bind `ev_ptr` and `ev_len` on the `Some` (primary) exit!
            let ev_ptr_var = num_exit_vars;
            num_exit_vars += 1;
            let ev_ptr_node = func_nodes.len() as u16;
            func_nodes.push(SymNode::Var(ev_ptr_var));

            let ev_len_var = num_exit_vars;
            num_exit_vars += 1;
            let ev_len_node = func_nodes.len() as u16;
            func_nodes.push(SymNode::Var(ev_len_var));

            let src_reg = regions[r_src as usize];
            let off_fn = func_nodes.len() as u16;
            func_nodes.push(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: ev_ptr_node,
                b: src_reg.base_node,
                cf_in: AbsFlagPub::Const(false),
            });
            let end_fn = func_nodes.len() as u16;
            func_nodes.push(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: off_fn,
                b: ev_len_node,
                cf_in: AbsFlagPub::Const(false),
            });
            let aw_ptr = abs_word_from_node(ev_ptr_node);
            let aw_len = abs_word_from_node(ev_len_node);
            match split_target {
                OptSliceSplitTarget::Sret(r_sret) => {
                    eo.retain(|e| !(e.region_idx == r_sret && e.off < 16));
                    for k in 0..8 {
                        eo.push(TrackedMemByte {
                            region_idx: r_sret,
                            off: k as u32,
                            val: aw_ptr.bytes[k],
                        });
                    }
                    for k in 0..8 {
                        eo.push(TrackedMemByte {
                            region_idx: r_sret,
                            off: 8 + (k as u32),
                            val: aw_len.bytes[k],
                        });
                    }
                }
                OptSliceSplitTarget::RegRaxRdx => {
                    write_reg_local(&mut ec.regs, REG_RAX, Width::W64, true, aw_ptr);
                    write_reg_local(&mut ec.regs, REG_RDX, Width::W64, true, aw_len);
                }
            }
            let mut posts = vec![
                Constraint::Ule {
                    a: src_reg.base_node,
                    b: ev_ptr_node,
                },
                Constraint::Ule {
                    a: off_fn,
                    b: src_reg.len_node,
                },
                Constraint::NoOverflowAdd {
                    a: off_fn,
                    b: ev_len_node,
                },
                Constraint::Ule {
                    a: end_fn,
                    b: src_reg.len_node,
                },
            ];
            let push_post = |posts: &mut Vec<Constraint>, c: Constraint| {
                if posts.len() < 64 && !posts.contains(&c) {
                    posts.push(c);
                }
            };
            if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                if use_alt_for_ret[ri] {
                    return true;
                }
                let c1 = rs.dag.const_u64(1);
                rs.ctx
                    .prove_ule_depth(&mut rs.dag, c1, ptr_nodes[ri], 2)
                    .is_some()
            }) {
                let one_fn = intern_fn_const(&mut func_nodes, 1);
                push_post(
                    &mut posts,
                    Constraint::Ule {
                        a: one_fn,
                        b: ev_ptr_node,
                    },
                );
            }
            if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                use_alt_for_ret[ri]
                    || rs
                        .ctx
                        .prove_ule_depth(&mut rs.dag, len_nodes[ri], src_reg.len_node, 2)
                        .is_some()
            }) {
                push_post(
                    &mut posts,
                    Constraint::Ule {
                        a: ev_len_node,
                        b: src_reg.len_node,
                    },
                );
            }
            for &ub in ub_grid {
                if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                    if use_alt_for_ret[ri] {
                        return true;
                    }
                    let c_ub = rs.dag.const_u64(ub);
                    rs.ctx
                        .prove_ule_depth(&mut rs.dag, len_nodes[ri], c_ub, 2)
                        .is_some()
                }) {
                    let ub_fn = intern_fn_const(&mut func_nodes, ub);
                    push_post(
                        &mut posts,
                        Constraint::Ule {
                            a: ev_len_node,
                            b: ub_fn,
                        },
                    );
                    break;
                }
            }
            for lb in [5u64, 2u64, 1u64] {
                if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                    if use_alt_for_ret[ri] {
                        return true;
                    }
                    let c_lb = rs.dag.const_u64(lb);
                    rs.ctx
                        .prove_ule_depth(&mut rs.dag, c_lb, len_nodes[ri], 2)
                        .is_some()
                }) {
                    let lb_fn = intern_fn_const(&mut func_nodes, lb);
                    push_post(
                        &mut posts,
                        Constraint::Ule {
                            a: lb_fn,
                            b: ev_len_node,
                        },
                    );
                    break;
                }
            }
            for &pn in &entry_bound_nodes {
                if posts.len() >= 64 {
                    break;
                }
                if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                    use_alt_for_ret[ri]
                        || rs
                            .ctx
                            .prove_ule_depth(&mut rs.dag, len_nodes[ri], pn, 2)
                            .is_some()
                }) {
                    push_post(
                        &mut posts,
                        Constraint::Ule {
                            a: ev_len_node,
                            b: pn,
                        },
                    );
                }
                if pn != src_reg.len_node && posts.len() + 2 <= 64 {
                    let saved: Vec<(usize, usize)> = ret_sites
                        .iter()
                        .map(|rs| (rs.ctx.steps.len(), rs.dag.nodes.len()))
                        .collect();
                    let slice_in_pn = ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        use_alt_for_ret[ri]
                            || rs.ctx.prove_slice_in_region_depth(
                                &mut rs.dag,
                                src_reg.base_node,
                                pn,
                                ptr_nodes[ri],
                                len_nodes[ri],
                                3,
                                4,
                            )
                    });
                    if slice_in_pn {
                        push_post(&mut posts, Constraint::Ule { a: off_fn, b: pn });
                        push_post(&mut posts, Constraint::Ule { a: end_fn, b: pn });
                    } else {
                        for (ri, rs) in ret_sites.iter_mut().enumerate() {
                            rs.ctx.rollback_to(&mut rs.dag, saved[ri].0, saved[ri].1);
                        }
                    }
                }
            }
            exit_var_witnesses.push(ptr_nodes);
            exit_var_witnesses.push(len_nodes);
            (ec, eo, posts)
        } else if let Some((split_tgt, sym_tag_nodes, val_nodes, some_ub, some_entry_ubs)) =
            opt_usize_split
        {
            let clone_ret_site = |rs: &RetSite| RetSite {
                block_idx: rs.block_idx,
                dag: rs.dag.clone(),
                ctx: rs.ctx.clone(),
                rsp_hint: rs.rsp_hint,
                ret_mem: rs.ret_mem,
                ret_val_eq_step: rs.ret_val_eq_step,
                new_rsp_raw_node: rs.new_rsp_raw_node,
                new_rsp_node: rs.new_rsp_node,
                new_rsp_eq_step: rs.new_rsp_eq_step,
                post_ret_regs: rs.post_ret_regs,
                post_ret_flags: rs.post_ret_flags,
                post_ret_ovs: rs.post_ret_ovs.clone(),
                post_ret_pub_ranges: rs.post_ret_pub_ranges.clone(),
            };
            let primary_refs: Vec<RetSite> = ret_sites
                .iter()
                .enumerate()
                .filter(|&(ri, _)| !use_alt_for_ret[ri])
                .map(|(_, rs)| clone_ret_site(rs))
                .collect();
            let alt_refs: Vec<RetSite> = ret_sites
                .iter()
                .enumerate()
                .filter(|&(ri, _)| use_alt_for_ret[ri])
                .map(|(_, rs)| clone_ret_site(rs))
                .collect();
            let (mut ec, mut eo) = infer_func_exit_state(&func_nodes, &regions, &primary_refs);
            let (mut alt_ec, mut alt_eo) = infer_func_exit_state(&func_nodes, &regions, &alt_refs);
            let ev_val_var = num_exit_vars;
            num_exit_vars += 1;
            let ev_val_node = func_nodes.len() as u16;
            func_nodes.push(SymNode::Var(ev_val_var));
            let aw_val = abs_word_from_node(ev_val_node);
            let ev_tag_node_opt = if sym_tag_nodes.is_some() {
                let ev_tag_var = num_exit_vars;
                num_exit_vars += 1;
                let n = func_nodes.len() as u16;
                func_nodes.push(SymNode::Var(ev_tag_var));
                Some(n)
            } else {
                None
            };
            match split_tgt {
                OptUsizeSplitTarget::RegRaxRdx => {
                    if let Some(ev_tag_node) = ev_tag_node_opt {
                        write_reg_local(
                            &mut ec.regs,
                            REG_RAX,
                            Width::W64,
                            true,
                            abs_word_from_node(ev_tag_node),
                        );
                    } else {
                        ec.regs[0..8].copy_from_slice(&[
                            AbsByte::Const(1),
                            AbsByte::Const(0),
                            AbsByte::Const(0),
                            AbsByte::Const(0),
                            AbsByte::Const(0),
                            AbsByte::Const(0),
                            AbsByte::Const(0),
                            AbsByte::Const(0),
                        ]);
                    }
                    write_reg_local(&mut ec.regs, REG_RDX, Width::W64, true, aw_val);
                    alt_ec.regs[0..8].copy_from_slice(&[AbsByte::Const(0); 8]);
                }
                OptUsizeSplitTarget::Sret(r_sret, payload_off) => {
                    eo.retain(|e| {
                        !(e.region_idx == r_sret
                            && (e.off < 8 || (e.off >= payload_off && e.off < payload_off + 8)))
                    });
                    if let Some(ev_tag_node) = ev_tag_node_opt {
                        let aw_tag = abs_word_from_node(ev_tag_node);
                        for k in 0..8 {
                            eo.push(TrackedMemByte {
                                region_idx: r_sret,
                                off: k as u32,
                                val: aw_tag.bytes[k],
                            });
                        }
                    } else {
                        for k in 0..8 {
                            eo.push(TrackedMemByte {
                                region_idx: r_sret,
                                off: k as u32,
                                val: AbsByte::Const(if k == 0 { 1 } else { 0 }),
                            });
                        }
                    }
                    for k in 0..8 {
                        eo.push(TrackedMemByte {
                            region_idx: r_sret,
                            off: payload_off + (k as u32),
                            val: aw_val.bytes[k],
                        });
                    }
                    alt_eo.retain(|e| !(e.region_idx == r_sret && e.off < 8));
                    for k in 0..8 {
                        alt_eo.push(TrackedMemByte {
                            region_idx: r_sret,
                            off: k as u32,
                            val: AbsByte::Const(0),
                        });
                    }
                }
            }
            alt_exit_spec = Some(OwnedAltExitSpec {
                postconditions: Vec::new(),
                exit_core: alt_ec,
                exit_overrides: alt_eo,
            });
            let mut posts: Vec<Constraint> = Vec::new();
            let push_post = |posts: &mut Vec<Constraint>, c: Constraint| {
                if posts.len() < 64 && !posts.contains(&c) {
                    posts.push(c);
                }
            };
            if let Some(ev_tag_node) = ev_tag_node_opt {
                let one_fn = intern_fn_const(&mut func_nodes, 1);
                push_post(
                    &mut posts,
                    Constraint::Ule {
                        a: ev_tag_node,
                        b: one_fn,
                    },
                );
            }
            if let Some(ub) = some_ub {
                let ub_fn = intern_fn_const(&mut func_nodes, ub);
                push_post(
                    &mut posts,
                    Constraint::Ule {
                        a: ev_val_node,
                        b: ub_fn,
                    },
                );
            }
            let mut lb_cands: Vec<u64> = vec![5u64, 2u64, 1u64];
            if let Some(first_ri) = (0..ret_sites.len()).find(|&ri| !use_alt_for_ret[ri]) {
                let first_rs = &ret_sites[first_ri];
                let vn = val_nodes[first_ri];
                let mut vn_aliases: Vec<u16> = vec![vn];
                for st in &first_rs.ctx.steps {
                    if let Constraint::Eq { a, b } = st.out {
                        if a == vn && !vn_aliases.contains(&b) {
                            vn_aliases.push(b);
                        } else if b == vn && !vn_aliases.contains(&a) {
                            vn_aliases.push(a);
                        }
                    }
                }
                for st in &first_rs.ctx.steps {
                    match st.out {
                        Constraint::Ule { a, b } if vn_aliases.contains(&b) => {
                            if let Some(c) = first_rs.dag.const_of(a) {
                                if c > 0 && c <= 65536 && !lb_cands.contains(&c) {
                                    lb_cands.push(c);
                                }
                            }
                        }
                        Constraint::Ult { a, b } if vn_aliases.contains(&b) => {
                            if let Some(c) = first_rs.dag.const_of(a) {
                                let c1 = c.saturating_add(1);
                                if c1 > 0 && c1 <= 65536 && !lb_cands.contains(&c1) {
                                    lb_cands.push(c1);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            lb_cands.sort_unstable_by(|a, b| b.cmp(a));
            lb_cands.dedup();
            for lb in lb_cands {
                let saved: Vec<(usize, usize)> = ret_sites
                    .iter()
                    .map(|rs| (rs.ctx.steps.len(), rs.dag.nodes.len()))
                    .collect();
                if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                    if use_alt_for_ret[ri] {
                        return true;
                    }
                    let c_lb = rs.dag.const_u64(lb);
                    rs.ctx
                        .prove_ule_depth(&mut rs.dag, c_lb, val_nodes[ri], 2)
                        .is_some()
                }) {
                    let lb_fn = intern_fn_const(&mut func_nodes, lb);
                    push_post(
                        &mut posts,
                        Constraint::Ule {
                            a: lb_fn,
                            b: ev_val_node,
                        },
                    );
                    break;
                }
                for (ri, rs) in ret_sites.iter_mut().enumerate() {
                    rs.ctx.rollback_to(&mut rs.dag, saved[ri].0, saved[ri].1);
                }
            }
            for pn in some_entry_ubs {
                push_post(
                    &mut posts,
                    Constraint::Ule {
                        a: ev_val_node,
                        b: pn,
                    },
                );
            }
            exit_var_witnesses.push(val_nodes);
            if let Some(tag_nodes) = sym_tag_nodes {
                exit_var_witnesses.push(tag_nodes);
            }
            (ec, eo, posts)
        } else if bool_out_split {
            let clone_ret_site = |rs: &RetSite| RetSite {
                block_idx: rs.block_idx,
                dag: rs.dag.clone(),
                ctx: rs.ctx.clone(),
                rsp_hint: rs.rsp_hint,
                ret_mem: rs.ret_mem,
                ret_val_eq_step: rs.ret_val_eq_step,
                new_rsp_raw_node: rs.new_rsp_raw_node,
                new_rsp_node: rs.new_rsp_node,
                new_rsp_eq_step: rs.new_rsp_eq_step,
                post_ret_regs: rs.post_ret_regs,
                post_ret_flags: rs.post_ret_flags,
                post_ret_ovs: rs.post_ret_ovs.clone(),
                post_ret_pub_ranges: rs.post_ret_pub_ranges.clone(),
            };
            let primary_refs: Vec<RetSite> = ret_sites
                .iter()
                .enumerate()
                .filter(|&(ri, _)| !use_alt_for_ret[ri])
                .map(|(_, rs)| clone_ret_site(rs))
                .collect();
            let alt_refs: Vec<RetSite> = ret_sites
                .iter()
                .enumerate()
                .filter(|&(ri, _)| use_alt_for_ret[ri])
                .map(|(_, rs)| clone_ret_site(rs))
                .collect();
            let (mut ec, eo) = infer_func_exit_state(&func_nodes, &regions, &primary_refs);
            let (alt_ec, alt_eo) = infer_func_exit_state(&func_nodes, &regions, &alt_refs);
            alt_exit_spec = Some(OwnedAltExitSpec {
                postconditions: Vec::new(),
                exit_core: alt_ec,
                exit_overrides: alt_eo,
            });
            let mut posts: Vec<Constraint> = Vec::new();
            if (0..8).any(|k| matches!(ec.regs[k], AbsByte::Secret))
                && exit_var_witnesses.len() < 12
                && func_nodes.len() + 16 < uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
            {
                let ev = num_exit_vars;
                num_exit_vars += 1;
                let ev_node = func_nodes.len() as u16;
                func_nodes.push(SymNode::Var(ev));
                let aw = abs_word_from_node(ev_node);
                ec.regs[0..8].copy_from_slice(&aw.bytes);
                let one_fn = intern_fn_const(&mut func_nodes, 1);
                posts.push(Constraint::Ule {
                    a: one_fn,
                    b: ev_node,
                });
                let mut const_ubs: Vec<u64> = ub_grid.to_vec();
                if let Some(exact_max) = ret_sites
                    .iter()
                    .enumerate()
                    .filter(|&(ri, _)| !use_alt_for_ret[ri])
                    .try_fold(0u64, |acc, (ri, rs)| {
                        let rn = nonzero_rax_nodes[ri]?;
                        rs.ctx.tight_const_max_of(&rs.dag, rn).map(|m| acc.max(m))
                    })
                {
                    if !const_ubs.contains(&exact_max) {
                        const_ubs.push(exact_max);
                        const_ubs.sort_unstable();
                    }
                }
                for ub in const_ubs {
                    let saved: Vec<(usize, usize)> = ret_sites
                        .iter()
                        .map(|rs| (rs.ctx.steps.len(), rs.dag.nodes.len()))
                        .collect();
                    let ok = ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        if use_alt_for_ret[ri] {
                            return true;
                        }
                        let Some(rn) = nonzero_rax_nodes[ri] else {
                            return false;
                        };
                        let cu = rs.dag.const_u64(ub);
                        rs.ctx.prove_ule_depth(&mut rs.dag, rn, cu, 2).is_some()
                    });
                    if ok {
                        let ub_fn = intern_fn_const(&mut func_nodes, ub);
                        posts.push(Constraint::Ule {
                            a: ev_node,
                            b: ub_fn,
                        });
                        break;
                    }
                    for (ri, rs) in ret_sites.iter_mut().enumerate() {
                        rs.ctx.rollback_to(&mut rs.dag, saved[ri].0, saved[ri].1);
                    }
                }
                for &pn in &entry_bound_nodes {
                    if posts.len() >= 64 {
                        break;
                    }
                    let saved: Vec<(usize, usize)> = ret_sites
                        .iter()
                        .map(|rs| (rs.ctx.steps.len(), rs.dag.nodes.len()))
                        .collect();
                    let ok = ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        if use_alt_for_ret[ri] {
                            return true;
                        }
                        let Some(rn) = nonzero_rax_nodes[ri] else {
                            return false;
                        };
                        rs.ctx.prove_ule_depth(&mut rs.dag, rn, pn, 2).is_some()
                    });
                    if ok {
                        posts.push(Constraint::Ule { a: ev_node, b: pn });
                    } else {
                        for (ri, rs) in ret_sites.iter_mut().enumerate() {
                            rs.ctx.rollback_to(&mut rs.dag, saved[ri].0, saved[ri].1);
                        }
                    }
                }
                let witnesses: Vec<u16> = ret_sites
                    .iter_mut()
                    .enumerate()
                    .map(|(ri, rs)| {
                        if use_alt_for_ret[ri] {
                            rs.dag.const_u64(0)
                        } else {
                            nonzero_rax_nodes[ri].expect("nonzero rax node present")
                        }
                    })
                    .collect();
                exit_var_witnesses.push(witnesses);
            }
            (ec, eo, posts)
        } else if sret_opt_tag_split.is_some() {
            let clone_ret_site = |rs: &RetSite| RetSite {
                block_idx: rs.block_idx,
                dag: rs.dag.clone(),
                ctx: rs.ctx.clone(),
                rsp_hint: rs.rsp_hint,
                ret_mem: rs.ret_mem,
                ret_val_eq_step: rs.ret_val_eq_step,
                new_rsp_raw_node: rs.new_rsp_raw_node,
                new_rsp_node: rs.new_rsp_node,
                new_rsp_eq_step: rs.new_rsp_eq_step,
                post_ret_regs: rs.post_ret_regs,
                post_ret_flags: rs.post_ret_flags,
                post_ret_ovs: rs.post_ret_ovs.clone(),
                post_ret_pub_ranges: rs.post_ret_pub_ranges.clone(),
            };
            let primary_refs: Vec<RetSite> = ret_sites
                .iter()
                .enumerate()
                .filter(|&(ri, _)| !use_alt_for_ret[ri])
                .map(|(_, rs)| clone_ret_site(rs))
                .collect();
            let alt_refs: Vec<RetSite> = ret_sites
                .iter()
                .enumerate()
                .filter(|&(ri, _)| use_alt_for_ret[ri])
                .map(|(_, rs)| clone_ret_site(rs))
                .collect();
            let (ec, eo) = infer_func_exit_state(&func_nodes, &regions, &primary_refs);
            let (alt_ec, alt_eo) = infer_func_exit_state(&func_nodes, &regions, &alt_refs);
            alt_exit_spec = Some(OwnedAltExitSpec {
                postconditions: Vec::new(),
                exit_core: alt_ec,
                exit_overrides: alt_eo,
            });
            (ec, eo, Vec::new())
        } else {
            let (ec, eo) = infer_func_exit_state(&func_nodes, &regions, &ret_sites);
            (ec, eo, Vec::new())
        };

        // In M2 mode, promote public 64-bit return registers (`RAX`, `RDX`) and bounded writable
        // `BufferRw` 8-byte fields (e.g. `Sha256.buf_len <= 63`) that vary across `ret_sites` or
        // depend on block-local/loop variables into existential exit variables + `postconditions`!
        if self.m2.is_some() && !ret_sites.is_empty() && alt_exit_spec.is_none() {
            // (a) Return registers: `RAX` (0) and `RDX` (2)
            let mut reg_ev_info: [(Option<u16>, Option<Vec<u16>>); 2] =
                [(None, None), (None, None)];
            for (slot_i, reg) in [0usize, 2usize].into_iter().enumerate() {
                if exit_var_witnesses.len() >= 6
                    || func_nodes.len() + 16 >= uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
                {
                    break;
                }
                let base = reg * 8;
                let already_known =
                    (0..8).all(|k| !matches!(exit_core.regs[base + k], AbsByte::Secret));
                if already_known {
                    continue;
                }
                let mut witnesses = Vec::with_capacity(ret_sites.len());
                let mut all_ok = true;
                for rs in &mut ret_sites {
                    let mut b8 = [AbsByte::Secret; 8];
                    b8.copy_from_slice(&rs.post_ret_regs[base..base + 8]);
                    if let Some(wn) = extract_zext_qword(&mut rs.dag, b8) {
                        witnesses.push(wn);
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if !all_ok {
                    // Fallback for sub-word (`u32`/`u16`/`u8`/`bool`) return in `RAX`/`RDX`
                    // (e.g. `http_status_code -> u16`, `verify_tls13_cert_chain -> bool`, or
                    // `(usize, bool)` tuples) leaving upper bytes `w..8` Secret across `ret_sites`.
                    if reg == 0 || reg == 2 {
                        for w in [4usize, 2usize, 1usize] {
                            let needs_w = match w {
                                4 => (2..4)
                                    .any(|k| matches!(exit_core.regs[base + k], AbsByte::Secret)),
                                2 => matches!(exit_core.regs[base + 1], AbsByte::Secret),
                                _ => matches!(exit_core.regs[base], AbsByte::Secret),
                            };
                            if !needs_w {
                                continue;
                            }
                            let mut sub_wits = Vec::with_capacity(ret_sites.len());
                            let mut sub_ok = true;
                            for rs in &mut ret_sites {
                                let wn_opt = if w == 1 {
                                    match rs.post_ret_regs[base] {
                                        AbsByte::Const(c) => Some(rs.dag.const_u64(c as u64)),
                                        AbsByte::PubExpr { node, byte_idx: 0 } => Some(node),
                                        _ => None,
                                    }
                                } else {
                                    let has_partial_lo_const = (1..w).any(|k| {
                                        matches!(
                                            rs.post_ret_regs[base + k],
                                            AbsByte::PubExpr { .. }
                                        ) && (0..k).any(|j| {
                                            matches!(rs.post_ret_regs[base + j], AbsByte::Const(_))
                                        })
                                    });
                                    if has_partial_lo_const {
                                        None
                                    } else {
                                        let mut padded = [AbsByte::Const(0); 8];
                                        padded[..w]
                                            .copy_from_slice(&rs.post_ret_regs[base..base + w]);
                                        extract_zext_qword(&mut rs.dag, padded)
                                    }
                                };
                                if let Some(wn) = wn_opt {
                                    sub_wits.push(wn);
                                } else {
                                    sub_ok = false;
                                    break;
                                }
                            }
                            if sub_ok {
                                let ev = num_exit_vars;
                                num_exit_vars += 1;
                                let ev_node = func_nodes.len() as u16;
                                func_nodes.push(SymNode::Var(ev));
                                let aw = abs_word_from_node(ev_node);
                                exit_core.regs[base..base + w].copy_from_slice(&aw.bytes[..w]);
                                if postconditions.len() < 64 {
                                    let width_max = match w {
                                        1 => 0xffu64,
                                        2 => 0xffffu64,
                                        _ => 0xffff_ffffu64,
                                    };
                                    let tight_max = ret_sites
                                        .iter()
                                        .enumerate()
                                        .try_fold(0u64, |acc, (ri, rs)| {
                                            rs.ctx
                                                .tight_const_max_of(&rs.dag, sub_wits[ri])
                                                .map(|m| acc.max(m))
                                        })
                                        .unwrap_or(width_max)
                                        .min(width_max);
                                    for &ub in &[1u64, tight_max, width_max] {
                                        if postconditions.len() >= 64 {
                                            break;
                                        }
                                        if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                                            let cu = rs.dag.const_u64(ub);
                                            rs.ctx
                                                .prove_ule_depth(&mut rs.dag, sub_wits[ri], cu, 2)
                                                .is_some()
                                        }) {
                                            let ub_fn = intern_fn_const(&mut func_nodes, ub);
                                            postconditions.push(Constraint::Ule {
                                                a: ev_node,
                                                b: ub_fn,
                                            });
                                            break;
                                        }
                                    }
                                }
                                reg_ev_info[slot_i] = (Some(ev_node), Some(sub_wits.clone()));
                                exit_var_witnesses.push(sub_wits);
                                break;
                            }
                        }
                    }
                    continue;
                }
                let ev = num_exit_vars;
                num_exit_vars += 1;
                let ev_node = func_nodes.len() as u16;
                func_nodes.push(SymNode::Var(ev));
                let aw = abs_word_from_node(ev_node);
                exit_core.regs[base..base + 8].copy_from_slice(&aw.bytes);
                // Infer constant upper bound (including exact region lengths), lower bound `>= 1`,
                // and entry-param upper bounds!
                if postconditions.len() + 4 <= 64 {
                    let mut const_ubs: Vec<u64> = ub_grid.to_vec();
                    if let Some(exact_max) =
                        ret_sites
                            .iter()
                            .enumerate()
                            .try_fold(0u64, |acc, (ri, rs)| {
                                rs.ctx
                                    .tight_const_max_of(&rs.dag, witnesses[ri])
                                    .map(|m| acc.max(m))
                            })
                    {
                        if exact_max <= 65536 && !const_ubs.contains(&exact_max) {
                            const_ubs.push(exact_max);
                        }
                    }
                    for reg in &regions[3..] {
                        if let Some(&SymNode::Const(rl)) = func_nodes.get(reg.len_node as usize) {
                            if rl <= 65536 && !const_ubs.contains(&rl) {
                                const_ubs.push(rl);
                            }
                        }
                    }
                    const_ubs.sort_unstable();
                    for ub in const_ubs {
                        if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                            let c_ub = rs.dag.const_u64(ub);
                            rs.ctx
                                .prove_ule_depth(&mut rs.dag, witnesses[ri], c_ub, 2)
                                .is_some()
                        }) {
                            let ub_fn = intern_fn_const(&mut func_nodes, ub);
                            postconditions.push(Constraint::Ule {
                                a: ev_node,
                                b: ub_fn,
                            });
                            break;
                        }
                    }
                    if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        let c1 = rs.dag.const_u64(1);
                        rs.ctx
                            .prove_ule_depth(&mut rs.dag, c1, witnesses[ri], 2)
                            .is_some()
                    }) {
                        let one_fn = intern_fn_const(&mut func_nodes, 1);
                        postconditions.push(Constraint::Ule {
                            a: one_fn,
                            b: ev_node,
                        });
                    }
                    for &pn in &entry_bound_nodes {
                        if postconditions.len() >= 64 {
                            break;
                        }
                        if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                            rs.ctx
                                .prove_ule_depth(&mut rs.dag, witnesses[ri], pn, 2)
                                .is_some()
                        }) {
                            postconditions.push(Constraint::Ule { a: ev_node, b: pn });
                        }
                    }
                }
                reg_ev_info[slot_i] = (Some(ev_node), Some(witnesses.clone()));
                exit_var_witnesses.push(witnesses);
            }

            // In M3 mode, also promote a volatile caller-clobbered register (`RCX`) when `exit_core`
            // has a partial-byte `Secret` fallback across `ret_sites` (e.g. from local DAG nodes)
            // while at least one byte remains public, so subsequent `mov %ecx, ...` / `cmov`
            // spills don't poison stack slots with `Secret` (needed by `ServerHandleFrame`).
            if self.m3.is_some()
                && exit_var_witnesses.len() < 6
                && func_nodes.len() + 16 < uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
            {
                let base = (REG_RCX as usize) * 8;
                let has_secret =
                    (0..8).any(|k| matches!(exit_core.regs[base + k], AbsByte::Secret));
                let has_non_secret =
                    (0..8).any(|k| !matches!(exit_core.regs[base + k], AbsByte::Secret));
                if has_secret && has_non_secret {
                    let mut witnesses = Vec::with_capacity(ret_sites.len());
                    let mut all_ok = true;
                    for rs in &mut ret_sites {
                        let mut b8 = [AbsByte::Secret; 8];
                        b8.copy_from_slice(&rs.post_ret_regs[base..base + 8]);
                        if let Some(wn) = extract_zext_qword(&mut rs.dag, b8) {
                            witnesses.push(wn);
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok {
                        let ev = num_exit_vars;
                        num_exit_vars += 1;
                        let ev_node = func_nodes.len() as u16;
                        func_nodes.push(SymNode::Var(ev));
                        let aw = abs_word_from_node(ev_node);
                        exit_core.regs[base..base + 8].copy_from_slice(&aw.bytes);
                        exit_var_witnesses.push(witnesses);
                    }
                }
            }

            // (a2) Pairwise `(RAX, RDX)` sum bounds (`NoOverflowAdd(ev_rax, ev_rdx)` and
            // `Ule(Add(ev_rax, ev_rdx), bound)` — e.g. `range_at` returning `(off, len)` within `blob.len()`).
            if let ((Some(ev_rax), Some(w_rax)), (Some(ev_rdx), Some(w_rdx))) =
                (&reg_ev_info[0], &reg_ev_info[1])
            {
                if postconditions.len() + 2 <= 64
                    && func_nodes.len() + 4 < uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
                    && ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        rs.ctx
                            .prove_no_overflow_add_depth(&mut rs.dag, w_rax[ri], w_rdx[ri], 2)
                            .is_some()
                    })
                {
                    postconditions.push(Constraint::NoOverflowAdd {
                        a: *ev_rax,
                        b: *ev_rdx,
                    });
                    let mut sum_bound_nodes = entry_bound_nodes.clone();
                    for reg in &regions[3..] {
                        if (reg.len_node as usize) < (entry_func_node_len as usize)
                            && !sum_bound_nodes.contains(&reg.len_node)
                        {
                            sum_bound_nodes.push(reg.len_node);
                        }
                    }
                    let mut const_sum_bounds: Vec<u64> = Vec::new();
                    for arg_r in [REG_RCX, REG_RDX, REG_R8, REG_R9] {
                        let base = (arg_r as usize) * 8;
                        if (0..8).all(|k| matches!(entry_core.regs[base + k], AbsByte::Const(_))) {
                            let mut v = 0u64;
                            for k in 0..8 {
                                if let AbsByte::Const(b) = entry_core.regs[base + k] {
                                    v |= (b as u64) << (8 * k);
                                }
                            }
                            if (1..=0x0800_0000).contains(&v) && !const_sum_bounds.contains(&v) {
                                const_sum_bounds.push(v);
                            }
                        } else if let AbsByte::PubExpr {
                            node: n,
                            byte_idx: 0,
                        } = entry_core.regs[base]
                        {
                            if (1..8).all(|k| {
                                entry_core.regs[base + k]
                                    == AbsByte::PubExpr {
                                        node: n,
                                        byte_idx: k as u8,
                                    }
                            }) && (n as usize) < (entry_func_node_len as usize)
                            {
                                if let SymNode::Const(v) = func_nodes[n as usize] {
                                    if (1..=0x0800_0000).contains(&v)
                                        && !sum_bound_nodes.contains(&n)
                                    {
                                        sum_bound_nodes.push(n);
                                    }
                                }
                            }
                        }
                    }
                    let mut sum_fn_opt: Option<u16> = None;
                    for &pn in &sum_bound_nodes {
                        if postconditions.len() >= 64 {
                            break;
                        }
                        if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                            let s_blk =
                                rs.dag.alu_val(Width::W64, AluOp::Add, w_rax[ri], w_rdx[ri]);
                            rs.ctx.prove_ule_depth(&mut rs.dag, s_blk, pn, 2).is_some()
                        }) {
                            let sum_fn = *sum_fn_opt.get_or_insert_with(|| {
                                let idx = func_nodes.len() as u16;
                                func_nodes.push(SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: *ev_rax,
                                    b: *ev_rdx,
                                    cf_in: AbsFlagPub::Const(false),
                                });
                                idx
                            });
                            postconditions.push(Constraint::Ule { a: sum_fn, b: pn });
                        }
                    }
                    for &cb in &const_sum_bounds {
                        if postconditions.len() >= 64 {
                            break;
                        }
                        if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                            let s_blk =
                                rs.dag.alu_val(Width::W64, AluOp::Add, w_rax[ri], w_rdx[ri]);
                            let c_blk = rs.dag.const_u64(cb);
                            rs.ctx
                                .prove_ule_depth(&mut rs.dag, s_blk, c_blk, 2)
                                .is_some()
                        }) {
                            let sum_fn = *sum_fn_opt.get_or_insert_with(|| {
                                let idx = func_nodes.len() as u16;
                                func_nodes.push(SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: *ev_rax,
                                    b: *ev_rdx,
                                    cf_in: AbsFlagPub::Const(false),
                                });
                                idx
                            });
                            let cb_fn = intern_fn_const(&mut func_nodes, cb);
                            postconditions.push(Constraint::Ule {
                                a: sum_fn,
                                b: cb_fn,
                            });
                        }
                    }
                }
            }

            // (a3) Sub-slice `(RAX = ptr, RDX = len)` returned in registers pointing into any
            // entry region `src_reg` in `regions[3..]` (e.g. `trim_ascii_ws(&[u8]) -> &[u8]`)!
            {
                let rax_info: Option<(u16, Vec<u16>)> = match &reg_ev_info[0] {
                    (Some(ev), Some(ws)) => Some((*ev, ws.clone())),
                    _ => {
                        let mut b8 = [AbsByte::Secret; 8];
                        b8.copy_from_slice(&exit_core.regs[0..8]);
                        let fn_n_opt = if let AbsByte::PubExpr {
                            node: n0,
                            byte_idx: 0,
                        } = b8[0]
                        {
                            if (1..8).all(|k| {
                                matches!(b8[k], AbsByte::PubExpr { node, byte_idx } if node == n0 && byte_idx == (k as u8))
                            }) {
                                Some(n0)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        fn_n_opt.and_then(|fn_n| {
                            let mut ws = Vec::with_capacity(ret_sites.len());
                            for rs in &mut ret_sites {
                                let mut rb = [AbsByte::Secret; 8];
                                rb.copy_from_slice(&rs.post_ret_regs[0..8]);
                                ws.push(extract_qword_node(&mut rs.dag, rb)?);
                            }
                            Some((fn_n, ws))
                        })
                    }
                };
                let rdx_info: Option<(u16, Vec<u16>)> = match &reg_ev_info[1] {
                    (Some(ev), Some(ws)) => Some((*ev, ws.clone())),
                    _ => {
                        let mut b8 = [AbsByte::Secret; 8];
                        b8.copy_from_slice(&exit_core.regs[16..24]);
                        let fn_n_opt = if let AbsByte::PubExpr {
                            node: n0,
                            byte_idx: 0,
                        } = b8[0]
                        {
                            if (1..8).all(|k| {
                                matches!(b8[k], AbsByte::PubExpr { node, byte_idx } if node == n0 && byte_idx == (k as u8))
                            }) {
                                Some(n0)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        fn_n_opt.and_then(|fn_n| {
                            let mut ws = Vec::with_capacity(ret_sites.len());
                            for rs in &mut ret_sites {
                                let mut rb = [AbsByte::Secret; 8];
                                rb.copy_from_slice(&rs.post_ret_regs[16..24]);
                                ws.push(extract_qword_node(&mut rs.dag, rb)?);
                            }
                            Some((fn_n, ws))
                        })
                    }
                };
                if let (Some((ev_ptr, w_ptr)), Some((ev_len, w_len))) = (rax_info, rdx_info) {
                    if postconditions.len() + 4 <= 64
                        && func_nodes.len() + 8 < uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
                    {
                        let mut matched_src: Option<MemRegionSpec> = None;
                        for pass_rdata in [false, true] {
                            matched_src = regions
                                .iter()
                                .copied()
                                .enumerate()
                                .filter_map(|(ri, src_reg)| {
                                    if pass_rdata {
                                        (ri >= 2 && matches!(src_reg.kind, RegionKind::ImageRdata))
                                            .then_some(src_reg)
                                    } else {
                                        (ri >= 3 && !matches!(src_reg.kind, RegionKind::ImageRdata))
                                            .then_some(src_reg)
                                    }
                                })
                                .find(|src_reg| {
                                    (src_reg.base_node as usize) < (entry_func_node_len as usize)
                                        && (src_reg.len_node as usize)
                                            < (entry_func_node_len as usize)
                                        && ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                                            let pn = w_ptr[ri];
                                            let ln = w_len[ri];
                                            if rs
                                                .ctx
                                                .prove_ule_depth(
                                                    &mut rs.dag,
                                                    src_reg.base_node,
                                                    pn,
                                                    3,
                                                )
                                                .is_none()
                                            {
                                                return false;
                                            }
                                            let off_blk = rs.dag.alu_val(
                                                Width::W64,
                                                AluOp::Sub,
                                                pn,
                                                src_reg.base_node,
                                            );
                                            if rs
                                                .ctx
                                                .prove_ule_depth(
                                                    &mut rs.dag,
                                                    off_blk,
                                                    src_reg.len_node,
                                                    3,
                                                )
                                                .is_none()
                                            {
                                                return false;
                                            }
                                            if rs
                                                .ctx
                                                .prove_no_overflow_add_depth(
                                                    &mut rs.dag,
                                                    off_blk,
                                                    ln,
                                                    3,
                                                )
                                                .is_none()
                                            {
                                                return false;
                                            }
                                            let end_blk =
                                                rs.dag.alu_val(Width::W64, AluOp::Add, off_blk, ln);
                                            rs.ctx
                                                .prove_ule_depth(
                                                    &mut rs.dag,
                                                    end_blk,
                                                    src_reg.len_node,
                                                    3,
                                                )
                                                .is_some()
                                        })
                                });
                            if matched_src.is_some() {
                                break;
                            }
                        }
                        if let Some(src_reg) = matched_src {
                            let off_fn = func_nodes.len() as u16;
                            func_nodes.push(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: ev_ptr,
                                b: src_reg.base_node,
                                cf_in: AbsFlagPub::Const(false),
                            });
                            let end_fn = func_nodes.len() as u16;
                            func_nodes.push(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: off_fn,
                                b: ev_len,
                                cf_in: AbsFlagPub::Const(false),
                            });
                            for pc in [
                                Constraint::Ule {
                                    a: src_reg.base_node,
                                    b: ev_ptr,
                                },
                                Constraint::Ule {
                                    a: off_fn,
                                    b: src_reg.len_node,
                                },
                                Constraint::NoOverflowAdd {
                                    a: off_fn,
                                    b: ev_len,
                                },
                                Constraint::Ule {
                                    a: end_fn,
                                    b: src_reg.len_node,
                                },
                            ] {
                                if !postconditions.contains(&pc) {
                                    postconditions.push(pc);
                                }
                            }
                        }
                    }
                }
            }

            // (b) Bounded 8-byte aligned writable `BufferRw` struct fields (e.g. `Sha256.buf_len <= 63`)
            // and `(ptr, len)` slice pairs pointing into a `PublicRo` region (e.g. `Content::entry`
            // returning `Entry<'a>` slices into `CONTENT_BLOB` / `.rdata`)!
            let mut cand_fields: Vec<(u8, u32)> = Vec::new();
            for ov in &ret_sites[0].post_ret_ovs {
                if (ov.region_idx as usize) >= 3
                    && matches!(regions[ov.region_idx as usize].kind, RegionKind::BufferRw)
                    && ov.off % 8 == 0
                    && ov.off + 8 <= 512
                {
                    let key = (ov.region_idx, ov.off);
                    let already_in_eo = (0..8).all(|k| {
                        exit_overrides
                            .iter()
                            .any(|e| e.region_idx == key.0 && e.off == key.1 + k)
                    });
                    if !already_in_eo && !cand_fields.contains(&key) {
                        cand_fields.push(key);
                    }
                }
            }
            cand_fields.sort_unstable();
            let mut promoted_fields: Vec<(u8, u32)> = Vec::new();
            let pub_ro_regions: Vec<MemRegionSpec> = regions
                .iter()
                .copied()
                .filter(|r| {
                    matches!(r.kind, RegionKind::PublicRo | RegionKind::ImageRdata)
                        && (r.base_node as usize) < (entry_func_node_len as usize)
                        && (r.len_node as usize) < (entry_func_node_len as usize)
                })
                .collect();
            for &(r_idx, off) in &cand_fields {
                if promoted_fields.contains(&(r_idx, off))
                    || !cand_fields.contains(&(r_idx, off + 8))
                    || promoted_fields.contains(&(r_idx, off + 8))
                {
                    continue;
                }
                if exit_var_witnesses.len() + 2 > 12
                    || exit_overrides.len() + 24 >= MAX_OVERRIDES
                    || func_nodes.len() + 24 >= uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
                    || postconditions.len() + 8 > 64
                {
                    break;
                }
                let mut ptr_witnesses = Vec::with_capacity(ret_sites.len());
                let mut len_witnesses = Vec::with_capacity(ret_sites.len());
                let mut pair_ok = true;
                for rs in &mut ret_sites {
                    let mut p8 = [AbsByte::Secret; 8];
                    let mut l8 = [AbsByte::Secret; 8];
                    for k in 0..8 {
                        p8[k] = lookup_override_abs_exec(
                            &rs.post_ret_ovs,
                            rs.post_ret_ovs.len(),
                            r_idx,
                            off + (k as u32),
                        );
                        l8[k] = lookup_override_abs_exec(
                            &rs.post_ret_ovs,
                            rs.post_ret_ovs.len(),
                            r_idx,
                            off + 8 + (k as u32),
                        );
                    }
                    if let (Some(pn), Some(ln)) = (
                        extract_qword_node(&mut rs.dag, p8),
                        extract_qword_node(&mut rs.dag, l8),
                    ) {
                        ptr_witnesses.push(pn);
                        len_witnesses.push(ln);
                    } else {
                        pair_ok = false;
                        break;
                    }
                }
                if !pair_ok {
                    continue;
                }
                let matched_ro = pub_ro_regions.iter().copied().find(|src_reg| {
                    ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        let pn = ptr_witnesses[ri];
                        let ln = len_witnesses[ri];
                        rs.ctx.prove_slice_in_region_depth(
                            &mut rs.dag,
                            src_reg.base_node,
                            src_reg.len_node,
                            pn,
                            ln,
                            3,
                            3,
                        )
                    })
                });
                let Some(src_reg) = matched_ro else {
                    continue;
                };
                let ev_ptr = num_exit_vars;
                num_exit_vars += 1;
                let ev_ptr_node = func_nodes.len() as u16;
                func_nodes.push(SymNode::Var(ev_ptr));
                let ev_len = num_exit_vars;
                num_exit_vars += 1;
                let ev_len_node = func_nodes.len() as u16;
                func_nodes.push(SymNode::Var(ev_len));
                let off_fn = func_nodes.len() as u16;
                func_nodes.push(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: ev_ptr_node,
                    b: src_reg.base_node,
                    cf_in: AbsFlagPub::Const(false),
                });
                let end_fn = func_nodes.len() as u16;
                func_nodes.push(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: off_fn,
                    b: ev_len_node,
                    cf_in: AbsFlagPub::Const(false),
                });
                let aw_p = abs_word_from_node(ev_ptr_node);
                let aw_l = abs_word_from_node(ev_len_node);
                exit_overrides
                    .retain(|e| !(e.region_idx == r_idx && e.off >= off && e.off < off + 16));
                for k in 0..8 {
                    exit_overrides.push(TrackedMemByte {
                        region_idx: r_idx,
                        off: off + (k as u32),
                        val: aw_p.bytes[k],
                    });
                    exit_overrides.push(TrackedMemByte {
                        region_idx: r_idx,
                        off: off + 8 + (k as u32),
                        val: aw_l.bytes[k],
                    });
                }
                postconditions.push(Constraint::Ule {
                    a: src_reg.base_node,
                    b: ev_ptr_node,
                });
                postconditions.push(Constraint::Ule {
                    a: off_fn,
                    b: src_reg.len_node,
                });
                postconditions.push(Constraint::NoOverflowAdd {
                    a: off_fn,
                    b: ev_len_node,
                });
                postconditions.push(Constraint::Ule {
                    a: end_fn,
                    b: src_reg.len_node,
                });
                if let Some(ub) = ub_grid.iter().copied().find(|&ub| {
                    ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        let c_ub = rs.dag.const_u64(ub);
                        rs.ctx
                            .prove_ule_depth(&mut rs.dag, len_witnesses[ri], c_ub, 2)
                            .is_some()
                    })
                }) {
                    let ub_fn = intern_fn_const(&mut func_nodes, ub);
                    postconditions.push(Constraint::Ule {
                        a: ev_len_node,
                        b: ub_fn,
                    });
                }
                if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                    let c1 = rs.dag.const_u64(1);
                    rs.ctx
                        .prove_ule_depth(&mut rs.dag, c1, len_witnesses[ri], 2)
                        .is_some()
                }) {
                    let one_fn = intern_fn_const(&mut func_nodes, 1);
                    postconditions.push(Constraint::Ule {
                        a: one_fn,
                        b: ev_len_node,
                    });
                }
                exit_var_witnesses.push(ptr_witnesses);
                exit_var_witnesses.push(len_witnesses);
                promoted_fields.push((r_idx, off));
                promoted_fields.push((r_idx, off + 8));
            }
            for (r_idx, off) in cand_fields {
                if promoted_fields.contains(&(r_idx, off)) {
                    continue;
                }
                if exit_var_witnesses.len() >= 12
                    || exit_overrides.len() + 16 >= MAX_OVERRIDES
                    || func_nodes.len() + 16 >= uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
                    || postconditions.len() + 4 > 64
                {
                    break;
                }
                let mut witnesses = Vec::with_capacity(ret_sites.len());
                let mut all_ok = true;
                for rs in &mut ret_sites {
                    let mut b8 = [AbsByte::Secret; 8];
                    for k in 0..8 {
                        b8[k] = lookup_override_abs_exec(
                            &rs.post_ret_ovs,
                            rs.post_ret_ovs.len(),
                            r_idx,
                            off + (k as u32),
                        );
                    }
                    if let Some(wn) = extract_qword_node(&mut rs.dag, b8) {
                        witnesses.push(wn);
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if !all_ok {
                    continue;
                }
                // Only promote a `BufferRw` field if it has a provable upper bound (`<= 65536` or `<= entry param`)!
                let const_ub = ub_grid.iter().copied().find(|&ub| {
                    ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        let c_ub = rs.dag.const_u64(ub);
                        rs.ctx
                            .prove_ule_depth(&mut rs.dag, witnesses[ri], c_ub, 2)
                            .is_some()
                    })
                });
                let sym_ub = entry_bound_nodes.iter().copied().find(|&pn| {
                    ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                        rs.ctx
                            .prove_ule_depth(&mut rs.dag, witnesses[ri], pn, 2)
                            .is_some()
                    })
                });
                if const_ub.is_none() && sym_ub.is_none() {
                    continue;
                }
                let ev = num_exit_vars;
                num_exit_vars += 1;
                let ev_node = func_nodes.len() as u16;
                func_nodes.push(SymNode::Var(ev));
                let aw = abs_word_from_node(ev_node);
                // Remove any partial existing overrides at `(r_idx, off..off+8)` before pushing the 8 bytes.
                exit_overrides
                    .retain(|e| !(e.region_idx == r_idx && e.off >= off && e.off < off + 8));
                for k in 0..8 {
                    exit_overrides.push(TrackedMemByte {
                        region_idx: r_idx,
                        off: off + (k as u32),
                        val: aw.bytes[k],
                    });
                }
                if let Some(ub) = const_ub {
                    let ub_fn = intern_fn_const(&mut func_nodes, ub);
                    postconditions.push(Constraint::Ule {
                        a: ev_node,
                        b: ub_fn,
                    });
                }
                if let Some(pn) = sym_ub {
                    postconditions.push(Constraint::Ule { a: ev_node, b: pn });
                }
                if ret_sites.iter_mut().enumerate().all(|(ri, rs)| {
                    let c1 = rs.dag.const_u64(1);
                    rs.ctx
                        .prove_ule_depth(&mut rs.dag, c1, witnesses[ri], 2)
                        .is_some()
                }) {
                    let one_fn = intern_fn_const(&mut func_nodes, 1);
                    postconditions.push(Constraint::Ule {
                        a: one_fn,
                        b: ev_node,
                    });
                }
                exit_var_witnesses.push(witnesses);
            }
        }

        if self.m3.is_some()
            && !ret_sites.is_empty()
            && !matches!(func_nodes[ret_addr_node as usize], SymNode::Const(_))
        {
            let pri_indices: Vec<usize> = (0..ret_sites.len())
                .filter(|&ri| !use_alt_for_ret[ri])
                .collect();
            if !pri_indices.is_empty() {
                for r_idx in 3..regions.len() {
                    if !matches!(regions[r_idx].kind, RegionKind::BufferRw)
                        || regions[r_idx].is_dma
                        || !matches!(
                            regions[r_idx].default_class,
                            RegionDefault::Secret | RegionDefault::StridedSecretRanges { .. }
                        )
                    {
                        continue;
                    }
                    let r = r_idx as u8;
                    let mut offs: Vec<u32> = Vec::new();
                    for off in 0u32..208 {
                        if !fn_written_offs.contains(&(r, off)) {
                            continue;
                        }
                        if exit_overrides.iter().any(|e| {
                            e.region_idx == r && e.off == off && !matches!(e.val, AbsByte::Secret)
                        }) {
                            continue;
                        }
                        let all_pub = pri_indices.iter().all(|&ri| {
                            matches!(
                                lookup_override_abs_exec(
                                    &ret_sites[ri].post_ret_ovs,
                                    ret_sites[ri].post_ret_ovs.len(),
                                    r,
                                    off,
                                ),
                                AbsByte::Const(_) | AbsByte::PubExpr { .. }
                            )
                        });
                        if all_pub {
                            offs.push(off);
                        }
                    }
                    offs.sort_unstable();
                    let off_set: HashSet<u32> = offs.iter().copied().collect();
                    let mut oi = 0usize;
                    while oi < offs.len() {
                        if exit_var_witnesses.len() >= 24
                            || exit_overrides.len() + 16 >= MAX_OVERRIDES
                            || func_nodes.len() + 16
                                >= uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
                            || postconditions.len() + 4 > 64
                        {
                            break;
                        }
                        let off = offs[oi];
                        let w: usize = if off.is_multiple_of(8)
                            && (0..8u32).all(|k| off_set.contains(&(off + k)))
                        {
                            8
                        } else if off.is_multiple_of(4)
                            && (0..4u32).all(|k| off_set.contains(&(off + k)))
                        {
                            4
                        } else if off.is_multiple_of(2)
                            && (0..2u32).all(|k| off_set.contains(&(off + k)))
                        {
                            2
                        } else {
                            1
                        };
                        while oi < offs.len() && offs[oi] < off.saturating_add(w as u32) {
                            oi += 1;
                        }
                        let mut pri_nodes: Vec<u16> = Vec::with_capacity(pri_indices.len());
                        let mut all_ok = true;
                        for &ri in &pri_indices {
                            let rs = &mut ret_sites[ri];
                            let mut bytes = [AbsByte::Secret; 8];
                            for k in 0..w {
                                bytes[k] = lookup_override_abs_exec(
                                    &rs.post_ret_ovs,
                                    rs.post_ret_ovs.len(),
                                    r,
                                    off + (k as u32),
                                );
                            }
                            if let Some(wn) =
                                super::join::extract_subword_node(&mut rs.dag, &bytes[..w])
                            {
                                pri_nodes.push(wn);
                            } else {
                                all_ok = false;
                                break;
                            }
                        }
                        if !all_ok {
                            continue;
                        }
                        let mut witnesses: Vec<u16> = Vec::with_capacity(ret_sites.len());
                        let mut pri_pos = 0usize;
                        for (ri, rs) in ret_sites.iter_mut().enumerate() {
                            if use_alt_for_ret[ri] {
                                witnesses.push(rs.dag.const_u64(0));
                            } else {
                                witnesses.push(pri_nodes[pri_pos]);
                                pri_pos += 1;
                            }
                        }
                        let ev = num_exit_vars;
                        num_exit_vars += 1;
                        let ev_node = func_nodes.len() as u16;
                        func_nodes.push(SymNode::Var(ev));
                        let aw = abs_word_from_node(ev_node);
                        exit_overrides.retain(|e| {
                            !(e.region_idx == r && e.off >= off && e.off < off + (w as u32))
                        });
                        for k in 0..w {
                            exit_overrides.push(TrackedMemByte {
                                region_idx: r,
                                off: off + (k as u32),
                                val: aw.bytes[k],
                            });
                        }
                        for &ub in &[
                            1u64, 2, 7, 15, 31, 63, 127, 255, 512, 1024, 2048, 4096, 16384, 65536,
                        ] {
                            let saved: Vec<(usize, usize)> = pri_indices
                                .iter()
                                .map(|&ri| {
                                    (ret_sites[ri].ctx.steps.len(), ret_sites[ri].dag.nodes.len())
                                })
                                .collect();
                            let ok = pri_indices.iter().enumerate().all(|(pos, &ri)| {
                                let rs = &mut ret_sites[ri];
                                let c_ub = rs.dag.const_u64(ub);
                                rs.ctx
                                    .prove_ule_depth(&mut rs.dag, pri_nodes[pos], c_ub, 2)
                                    .is_some()
                            });
                            if ok {
                                let ub_fn = intern_fn_const(&mut func_nodes, ub);
                                postconditions.push(Constraint::Ule {
                                    a: ev_node,
                                    b: ub_fn,
                                });
                                break;
                            } else {
                                for (pos, &ri) in pri_indices.iter().enumerate() {
                                    let rs = &mut ret_sites[ri];
                                    rs.ctx.rollback_to(&mut rs.dag, saved[pos].0, saved[pos].1);
                                }
                            }
                        }
                        for &pn in &entry_bound_nodes {
                            if postconditions.len() >= 64 {
                                break;
                            }
                            let saved: Vec<(usize, usize)> = pri_indices
                                .iter()
                                .map(|&ri| {
                                    (ret_sites[ri].ctx.steps.len(), ret_sites[ri].dag.nodes.len())
                                })
                                .collect();
                            let ok = pri_indices.iter().enumerate().all(|(pos, &ri)| {
                                let rs = &mut ret_sites[ri];
                                rs.ctx
                                    .prove_ule_depth(&mut rs.dag, pri_nodes[pos], pn, 2)
                                    .is_some()
                            });
                            if ok {
                                postconditions.push(Constraint::Ule { a: ev_node, b: pn });
                            } else {
                                for (pos, &ri) in pri_indices.iter().enumerate() {
                                    let rs = &mut ret_sites[ri];
                                    rs.ctx.rollback_to(&mut rs.dag, saved[pos].0, saved[pos].1);
                                }
                            }
                        }
                        exit_var_witnesses.push(witnesses);
                    }
                }
            }
        }

        let (exit_pub_ranges, alt_exit_pub_ranges) = if self.m3.is_some() {
            let pri_eprs = super::secrecy_calls::infer_secrecy_exit_pub_ranges(
                &name,
                &entry_core,
                &mut func_nodes,
                entry_func_node_len as usize,
                num_func_vars,
                &exit_var_witnesses,
                &regions,
                &mut ret_sites,
                &use_alt_for_ret,
                false,
            );
            let alt_eprs = if alt_exit_spec.is_some() {
                super::secrecy_calls::infer_secrecy_exit_pub_ranges(
                    &name,
                    &entry_core,
                    &mut func_nodes,
                    entry_func_node_len as usize,
                    num_func_vars,
                    &exit_var_witnesses,
                    &regions,
                    &mut ret_sites,
                    &use_alt_for_ret,
                    true,
                )
            } else {
                Vec::new()
            };
            let append_nonzero_epr_postconds =
                |eprs: &[uws_x86_ct::symbolic::cert::PubMemRange],
                 filter_alt: bool,
                 func_nodes: &mut Vec<SymNode>,
                 ret_sites: &mut [RetSite],
                 posts: &mut Vec<Constraint>| {
                    let map_fn_node = |fn_nodes: &[SymNode],
                                       ri: usize,
                                       dag: &mut SymDag,
                                       node: u16|
                     -> Option<u16> {
                        let efn_len = entry_func_node_len as usize;
                        if (node as usize) < efn_len {
                            return Some(node);
                        }
                        let mut mapped: Vec<u16> = (0..efn_len as u16).collect();
                        for &sn in &fn_nodes[efn_len..] {
                            let m = match sn {
                                SymNode::Var(v) => {
                                    if v >= num_func_vars {
                                        exit_var_witnesses[(v - num_func_vars) as usize][ri]
                                    } else {
                                        dag.var(v)
                                    }
                                }
                                SymNode::Const(c) => dag.const_u64(c),
                                SymNode::AluVal {
                                    bin_op,
                                    w,
                                    a,
                                    b,
                                    cf_in: AbsFlagPub::Const(false),
                                } => dag.alu_val(w, bin_op, mapped[a as usize], mapped[b as usize]),
                                _ => return None,
                            };
                            mapped.push(m);
                            if mapped.len() - 1 == (node as usize) {
                                return Some(m);
                            }
                        }
                        mapped.get(node as usize).copied()
                    };
                    for epr in eprs {
                        if posts.len() + 2 > 64 {
                            break;
                        }
                        let off_is_zero = matches!(
                            func_nodes.get(epr.off_node as usize),
                            Some(SymNode::Const(0))
                        );
                        let both_const = matches!(
                            (
                                func_nodes.get(epr.off_node as usize),
                                func_nodes.get(epr.len_node as usize)
                            ),
                            (Some(SymNode::Const(_)), Some(SymNode::Const(_)))
                        );
                        if both_const {
                            continue;
                        }
                        let Some(reg) = regions.get(epr.region_idx as usize) else {
                            continue;
                        };
                        if off_is_zero {
                            if epr.len_node == reg.len_node {
                                continue;
                            }
                            let c_bnd = Constraint::Ule {
                                a: epr.len_node,
                                b: reg.len_node,
                            };
                            if posts.contains(&c_bnd) {
                                continue;
                            }
                            let mut all_ok = true;
                            for (ri, rs) in ret_sites.iter_mut().enumerate() {
                                if use_alt_for_ret[ri] != filter_alt {
                                    continue;
                                }
                                let saved_s = rs.ctx.steps.len();
                                let saved_n = rs.dag.nodes.len();
                                let ok = (|| {
                                    let len_s =
                                        map_fn_node(func_nodes, ri, &mut rs.dag, epr.len_node)?;
                                    let rlen_s =
                                        map_fn_node(func_nodes, ri, &mut rs.dag, reg.len_node)?;
                                    rs.ctx.prove_ule(&mut rs.dag, len_s, rlen_s)?;
                                    Some(())
                                })()
                                .is_some();
                                if !ok {
                                    rs.ctx.rollback_to(&mut rs.dag, saved_s, saved_n);
                                    all_ok = false;
                                    break;
                                }
                            }
                            if all_ok && posts.len() < 64 {
                                posts.push(c_bnd);
                            }
                            continue;
                        }
                        let mut all_ok = true;
                        for (ri, rs) in ret_sites.iter_mut().enumerate() {
                            if use_alt_for_ret[ri] != filter_alt {
                                continue;
                            }
                            let saved_s = rs.ctx.steps.len();
                            let saved_n = rs.dag.nodes.len();
                            let ok = (|| {
                                let off_s = map_fn_node(func_nodes, ri, &mut rs.dag, epr.off_node)?;
                                let len_s = map_fn_node(func_nodes, ri, &mut rs.dag, epr.len_node)?;
                                let rlen_s =
                                    map_fn_node(func_nodes, ri, &mut rs.dag, reg.len_node)?;
                                rs.ctx.prove_no_overflow_add(&mut rs.dag, off_s, len_s)?;
                                let sum_s = rs.dag.alu_val_cf(
                                    Width::W64,
                                    AluOp::Add,
                                    off_s,
                                    len_s,
                                    AbsFlagPub::Const(false),
                                );
                                rs.ctx.prove_ule(&mut rs.dag, sum_s, rlen_s)?;
                                Some(())
                            })()
                            .is_some();
                            if !ok {
                                rs.ctx.rollback_to(&mut rs.dag, saved_s, saved_n);
                                all_ok = false;
                                break;
                            }
                        }
                        if all_ok
                            && func_nodes.len() + 4 < uws_x86_ct::symbolic::domain::MAX_BLOCK_NODES
                        {
                            let sum_node = SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: epr.off_node,
                                b: epr.len_node,
                                cf_in: AbsFlagPub::Const(false),
                            };
                            let sum_fn = if let Some(pos) = func_nodes.iter().position(|n| {
                                uws_x86_ct::symbolic::domain::sym_node_eq(*n, sum_node)
                            }) {
                                pos as u16
                            } else {
                                let id = func_nodes.len() as u16;
                                func_nodes.push(sum_node);
                                id
                            };
                            let c_novf = Constraint::NoOverflowAdd {
                                a: epr.off_node,
                                b: epr.len_node,
                            };
                            if !posts.contains(&c_novf) {
                                posts.push(c_novf);
                            }
                            let c_bnd = Constraint::Ule {
                                a: sum_fn,
                                b: reg.len_node,
                            };
                            if posts.len() < 64 && !posts.contains(&c_bnd) {
                                posts.push(c_bnd);
                            }
                        }
                    }
                };
            append_nonzero_epr_postconds(
                &pri_eprs,
                false,
                &mut func_nodes,
                &mut ret_sites,
                &mut postconditions,
            );
            if let Some(ref mut alt_spec) = alt_exit_spec {
                append_nonzero_epr_postconds(
                    &alt_eprs,
                    true,
                    &mut func_nodes,
                    &mut ret_sites,
                    &mut alt_spec.postconditions,
                );
            }
            (pri_eprs, alt_eprs)
        } else {
            (Vec::new(), Vec::new())
        };

        // Finalize every `Ret` block's `OwnedRetCert` against primary or alt `(exit_core, exit_overrides, postconditions)`.
        for (ri, rs) in ret_sites.into_iter().enumerate() {
            let mut dag = rs.dag;
            let mut ctx = rs.ctx;
            let use_alt_exit = use_alt_for_ret[ri];
            let (target_ec, target_eo, target_posts): (
                SymCoreState,
                &[TrackedMemByte],
                &[Constraint],
            ) = if use_alt_exit {
                let alt = alt_exit_spec.as_ref().unwrap();
                (alt.exit_core, &alt.exit_overrides, &alt.postconditions)
            } else {
                (exit_core, &exit_overrides, &postconditions)
            };
            let efn_len = entry_func_node_len as usize;
            let has_extra = num_exit_vars > num_func_vars || func_nodes.len() > efn_len;
            let (exit_extra_var_subst, exit_extra_node_map, full_nm) = if !has_extra {
                (
                    Vec::new(),
                    Vec::new(),
                    (0..func_nodes.len() as u16).collect::<Vec<u16>>(),
                )
            } else {
                let extra_vs: Vec<u16> = exit_var_witnesses.iter().map(|ws| ws[ri]).collect();
                let mut full_nm: Vec<u16> = (0..efn_len as u16).collect();
                let mut extra_nm = Vec::with_capacity(func_nodes.len() - efn_len);
                for &sn in &func_nodes[efn_len..] {
                    let mapped_n = match sn {
                        SymNode::Var(v) => {
                            if v >= num_func_vars {
                                extra_vs[(v - num_func_vars) as usize]
                            } else {
                                dag.var(v)
                            }
                        }
                        SymNode::Const(c) => dag.const_u64(c),
                        SymNode::AluVal {
                            bin_op,
                            w,
                            a,
                            b,
                            cf_in: AbsFlagPub::Const(false),
                        } => dag.alu_val(w, bin_op, full_nm[a as usize], full_nm[b as usize]),
                        _ => return Err(format!("{name}: unexpected extra exit node {sn:?}")),
                    };
                    extra_nm.push(mapped_n);
                    full_nm.push(mapped_n);
                }
                (extra_vs, extra_nm, full_nm)
            };
            let map_exit_byte = |b: AbsByte| -> AbsByte {
                match b {
                    AbsByte::PubExpr { node, byte_idx } => AbsByte::PubExpr {
                        node: full_nm[node as usize],
                        byte_idx,
                    },
                    other => other,
                }
            };
            let map_exit_flag = |f: AbsFlag| -> AbsFlag {
                match f {
                    AbsFlag::Sym(n) => AbsFlag::Sym(full_nm[n as usize]),
                    other => other,
                }
            };
            let mut exit_postcond_proofs = Vec::with_capacity(target_posts.len());
            for &pc in target_posts {
                let mpc = map_constraint_exec(pc, &full_nm);
                let step = prove_constraint_in_ctx(&mut dag, &mut ctx, mpc).ok_or_else(|| {
                    format!("{name}: exit postcondition {pc:?} (mapped {mpc:?}) proof failed")
                })?;
                exit_postcond_proofs.push(step);
            }
            let mut exit_reg_eq_steps = [None; 128];
            for i in 0..128 {
                let res = if has_extra {
                    prove_abs_byte_embed_subsumes(
                        &mut dag,
                        &mut ctx,
                        target_ec.regs[i],
                        &full_nm,
                        rs.post_ret_regs[i],
                    )
                } else {
                    prove_prefix_byte_subsumes(
                        &mut dag,
                        &mut ctx,
                        map_exit_byte(target_ec.regs[i]),
                        rs.post_ret_regs[i],
                    )
                };
                exit_reg_eq_steps[i] = res.map_err(|_| {
                    format!(
                        "{name}: exit reg byte {i} subsumption failed (target={:?}, mapped={:?}, src={:?}, has_extra={has_extra}, use_alt={use_alt_exit})",
                        target_ec.regs[i],
                        map_exit_byte(target_ec.regs[i]),
                        rs.post_ret_regs[i],
                    )
                })?;
            }
            let exit_flag_eq_steps = [
                prove_prefix_flag_subsumes(
                    &mut dag,
                    &mut ctx,
                    map_exit_flag(target_ec.flags.cf),
                    rs.post_ret_flags.cf,
                )
                .map_err(|_| format!("{name}: exit cf subsumption failed"))?,
                prove_prefix_flag_subsumes(
                    &mut dag,
                    &mut ctx,
                    map_exit_flag(target_ec.flags.pf),
                    rs.post_ret_flags.pf,
                )
                .map_err(|_| format!("{name}: exit pf subsumption failed"))?,
                prove_prefix_flag_subsumes(
                    &mut dag,
                    &mut ctx,
                    map_exit_flag(target_ec.flags.af),
                    rs.post_ret_flags.af,
                )
                .map_err(|_| format!("{name}: exit af subsumption failed"))?,
                prove_prefix_flag_subsumes(
                    &mut dag,
                    &mut ctx,
                    map_exit_flag(target_ec.flags.zf),
                    rs.post_ret_flags.zf,
                )
                .map_err(|_| format!("{name}: exit zf subsumption failed"))?,
                prove_prefix_flag_subsumes(
                    &mut dag,
                    &mut ctx,
                    map_exit_flag(target_ec.flags.sf),
                    rs.post_ret_flags.sf,
                )
                .map_err(|_| format!("{name}: exit sf subsumption failed"))?,
                prove_prefix_flag_subsumes(
                    &mut dag,
                    &mut ctx,
                    map_exit_flag(target_ec.flags.of),
                    rs.post_ret_flags.of,
                )
                .map_err(|_| format!("{name}: exit of subsumption failed"))?,
                prove_prefix_flag_subsumes(
                    &mut dag,
                    &mut ctx,
                    map_exit_flag(target_ec.flags.df),
                    rs.post_ret_flags.df,
                )
                .map_err(|_| format!("{name}: exit df subsumption failed"))?,
                prove_prefix_flag_subsumes(
                    &mut dag,
                    &mut ctx,
                    map_exit_flag(target_ec.flags.if_flag),
                    rs.post_ret_flags.if_flag,
                )
                .map_err(|_| format!("{name}: exit if_flag subsumption failed"))?,
            ];
            let mut exit_ov_eq_steps = Vec::with_capacity(target_eo.len());
            for ov in target_eo {
                let src_b = lookup_override_abs_exec(
                    &rs.post_ret_ovs,
                    rs.post_ret_ovs.len(),
                    ov.region_idx,
                    ov.off,
                );
                let step = if has_extra {
                    prove_abs_byte_embed_subsumes(&mut dag, &mut ctx, ov.val, &full_nm, src_b)
                } else {
                    prove_prefix_byte_subsumes(&mut dag, &mut ctx, map_exit_byte(ov.val), src_b)
                }
                .map_err(|_| format!("{name}: exit override subsumption failed"))?;
                exit_ov_eq_steps.push(step);
            }

            let m3_exit_ranges = if self.m3.is_some() {
                let target_eprs: &[uws_x86_ct::symbolic::cert::PubMemRange] = if use_alt_exit {
                    &alt_exit_pub_ranges
                } else {
                    &exit_pub_ranges
                };
                super::secrecy_pub_ranges::build_secrecy_edge_range_maps(
                    &mut dag,
                    &mut ctx,
                    &full_nm,
                    &rs.post_ret_pub_ranges,
                    target_eprs,
                )?
            } else {
                Vec::new()
            };

            let cb = slots[rs.block_idx]
                .final_block
                .as_mut()
                .ok_or_else(|| format!("{name}: missing Ret block {}", rs.block_idx))?;
            let blk = std::rc::Rc::make_mut(&mut cb.base);
            blk.nodes = dag.nodes;
            blk.steps = ctx.steps;
            blk.term = OwnedTermCert::Ret(Box::new(OwnedRetCert {
                use_alt_exit,
                rsp_hint: rs.rsp_hint,
                ret_mem: rs.ret_mem,
                ret_val_eq_step: rs.ret_val_eq_step,
                new_rsp_raw_node: rs.new_rsp_raw_node,
                new_rsp_node: rs.new_rsp_node,
                new_rsp_eq_step: rs.new_rsp_eq_step,
                exit_extra_var_subst,
                exit_extra_node_map,
                exit_postcond_proofs,
                exit_reg_eq_steps,
                exit_flag_eq_steps,
                exit_ov_eq_steps,
            }));
            if self.m3.is_some() {
                let mb_rc = cb
                    .release
                    .as_mut()
                    .ok_or_else(|| format!("{name}: missing M3 Ret block {}", rs.block_idx))?;
                std::rc::Rc::make_mut(mb_rc).exit_ranges = m3_exit_ranges;
            }
        }

        let uses_simd = slots.iter().any(|s| s.entry_ymm.is_some());
        let block_entry_ymms = if uses_simd {
            slots
                .iter()
                .map(|s| {
                    s.entry_ymm
                        .as_deref()
                        .copied()
                        .unwrap_or_else(uws_x86_ct::symbolic::simd::make_simd_entry_ymm)
                })
                .collect()
        } else {
            Vec::new()
        };
        let exit_ymm = uses_simd.then(uws_x86_ct::symbolic::simd::make_simd_exit_ymm);
        let mut blocks = Vec::with_capacity(slots.len());
        let mut m3_blocks = if self.m3.is_some() {
            Vec::with_capacity(slots.len())
        } else {
            Vec::new()
        };
        for (i, slot) in slots.into_iter().enumerate() {
            let cb = slot
                .final_block
                .ok_or_else(|| format!("{name}: block {i} was not finalized"))?;
            let b = std::rc::Rc::try_unwrap(cb.base).unwrap_or_else(|rc| (*rc).clone());
            blocks.push(b);
            if self.m3.is_some() {
                let mb_rc = cb
                    .release
                    .ok_or_else(|| format!("{name}: M3 block {i} was not finalized"))?;
                let mb = std::rc::Rc::try_unwrap(mb_rc).unwrap_or_else(|rc| (*rc).clone());
                m3_blocks.push(mb);
            }
        }

        if self.trace_hot && blocks.len() >= 100 {
            eprintln!(
                "  [HOT EXIT] {name} blocks={} alt_exit={} posts={} rax0={:?} rdx0={:?}",
                blocks.len(),
                alt_exit_spec.is_some(),
                postconditions.len(),
                exit_core.regs[0],
                exit_core.regs[16],
            );
        }
        let expected_irq_rip = self.m2.as_ref().map(|m| m.isr_entry_rip);
        let func_cert = OwnedFuncCert {
            name,
            entry_rip,
            expected_irq_rip,
            isr_frame_region: None,
            num_func_vars,
            num_exit_vars,
            entry_func_node_len,
            ret_addr_node,
            func_nodes,
            preconditions,
            precond_steps,
            postconditions,
            regions,
            region_invs,
            entry_core,
            entry_overrides,
            exit_core,
            exit_overrides,
            alt_exit: alt_exit_spec,
            blocks,
            uses_simd,
            block_entry_ymms,
            exit_ymm,
        };
        let release = if self.m3.is_some() {
            let mut m3_func = OwnedFuncReleaseCert {
                entry_pub_ranges: func_entry_prs,
                exit_pub_ranges,
                alt_exit_pub_ranges,
                alt_exit_untouched_regions: 0,
                blocks: m3_blocks,
            };
            if !func_cert.uses_simd {
                super::secrecy_calls::compute_secrecy_untouched_masks(
                    &func_cert,
                    &mut m3_func,
                    &self.postorder_callees,
                    None,
                    self.code_base,
                    self.code,
                )?;
            }
            Some(m3_func)
        } else {
            None
        };
        Ok(OwnedCertifiedFunc::new(func_cert, release))
    }

    pub(in crate::explorer) fn function_uses_simd(&self, entry_rip: u64) -> bool {
        let mut stack = vec![entry_rip];
        let mut visited = std::collections::HashSet::new();
        let mut steps = 0usize;
        while let Some(mut rip) = stack.pop() {
            while steps < 8192 && visited.len() < 1024 {
                if !visited.insert(rip) {
                    break;
                }
                steps += 1;
                let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                    break;
                };
                match inst {
                    X86Inst::Simd(_) => return true,
                    X86Inst::Ret | X86Inst::Hlt | X86Inst::Ud2 | X86Inst::Iretq => break,
                    X86Inst::Jmp { target } => {
                        rip = target;
                    }
                    X86Inst::Jcc { target, .. } => {
                        stack.push(target);
                        rip = rip.wrapping_add(len as u64);
                    }
                    _ => {
                        rip = rip.wrapping_add(len as u64);
                    }
                }
            }
        }
        false
    }
}

// ============================================================================
// Unified M3 Release-Overlay Certificates & Bundle Diagnostics
// ============================================================================

use uws_x86_ct::isa::model::ReleasePointSpec;
use uws_x86_ct::symbolic::block::check_symbolic_block_cert;
use uws_x86_ct::symbolic::cert::check_m3_func_wf_exec;
use uws_x86_ct::symbolic::cert::{
    M3BlockCert, M3CallCert, M3CallRangeBind, M3EdgeRangeMap, M3ExitRangeTransfer, M3FuncCert,
    M3InstCert, M3RepStridedCopyCert, MAX_M3_REGIONS, MAX_PUB_RANGES, PubRangeAccessCert,
    PubRangeOp, PubRangeSurviveCert, PubRangeWriteCert, ReleaseWitness, check_pub_ranges_wf,
    check_untouched_mask_wf_exec,
};
use uws_x86_ct::symbolic::theorems::secrecy::check_m3_bundle;

#[derive(Clone, Debug, Default)]
pub struct OwnedInstReleaseCert {
    pub releases: Vec<ReleaseWitness>,
    pub pub_range_load: Option<PubRangeAccessCert>,
    pub pub_range_write: Option<PubRangeWriteCert>,
    pub secret_store_survive: Vec<PubRangeSurviveCert>,
}

impl OwnedInstReleaseCert {
    pub fn as_ref(&self) -> M3InstCert<'_> {
        M3InstCert {
            releases: &self.releases,
            pub_range_load: self.pub_range_load,
            pub_range_write: self.pub_range_write,
            secret_store_survive: &self.secret_store_survive,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct OwnedCallReleaseCert {
    pub pre_releases: Vec<ReleaseWitness>,
    pub region_pub_binds: Vec<Option<M3CallRangeBind>>,
    pub entry_range_binds: Vec<Option<M3CallRangeBind>>,
    pub exit_range_transfers: Vec<M3ExitRangeTransfer>,
    pub ret_edge_ranges: Vec<M3EdgeRangeMap>,
    pub post_call_pub_range_ops: Vec<PubRangeOp>,
    pub alt_exit_range_transfers: Vec<M3ExitRangeTransfer>,
    pub alt_ret_edge_ranges: Vec<M3EdgeRangeMap>,
    pub alt_post_call_pub_range_ops: Vec<PubRangeOp>,
}

impl OwnedCallReleaseCert {
    pub fn as_ref(&self) -> M3CallCert<'_> {
        M3CallCert {
            pre_releases: &self.pre_releases,
            region_pub_binds: &self.region_pub_binds,
            entry_range_binds: &self.entry_range_binds,
            exit_range_transfers: &self.exit_range_transfers,
            ret_edge_ranges: &self.ret_edge_ranges,
            post_call_pub_range_ops: &self.post_call_pub_range_ops,
            alt_exit_range_transfers: &self.alt_exit_range_transfers,
            alt_ret_edge_ranges: &self.alt_ret_edge_ranges,
            alt_post_call_pub_range_ops: &self.alt_post_call_pub_range_ops,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct OwnedBlockReleaseCert {
    pub entry_pub_ranges: Vec<PubMemRange>,
    pub entry_untouched_regions: u64,
    pub inst_certs: Vec<OwnedInstReleaseCert>,
    pub term_releases: Vec<ReleaseWitness>,
    pub term_pub_range_load: Option<PubRangeAccessCert>,
    pub term_pub_range_write: Option<PubRangeWriteCert>,
    pub term_rep_strided_copy: Option<M3RepStridedCopyCert>,
    pub term_pub_range_ops: Vec<PubRangeOp>,
    pub edge_ranges: Vec<M3EdgeRangeMap>,
    pub edge2_ranges: Vec<M3EdgeRangeMap>,
    pub call_cert: Option<OwnedCallReleaseCert>,
    pub exit_ranges: Vec<M3EdgeRangeMap>,
}

#[derive(Clone, Debug, Default)]
pub struct OwnedFuncReleaseCert {
    pub entry_pub_ranges: Vec<PubMemRange>,
    pub exit_pub_ranges: Vec<PubMemRange>,
    pub alt_exit_pub_ranges: Vec<PubMemRange>,
    pub alt_exit_untouched_regions: u64,
    pub blocks: Vec<OwnedBlockReleaseCert>,
}

struct BorrowedFuncStorage<'a> {
    block_vecs: Vec<Vec<BlockCert<'a>>>,
    inst_cert_vecs: Vec<Vec<Vec<M3InstCert<'a>>>>,
}

impl<'a> BorrowedFuncStorage<'a> {
    fn new(owned_funcs: &'a [OwnedFuncCert], owned_m3_funcs: &'a [OwnedFuncReleaseCert]) -> Self {
        let block_vecs = owned_funcs
            .iter()
            .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
            .collect();
        let inst_cert_vecs = owned_m3_funcs
            .iter()
            .map(|mf| {
                mf.blocks
                    .iter()
                    .map(|mb| {
                        mb.inst_certs
                            .iter()
                            .map(OwnedInstReleaseCert::as_ref)
                            .collect()
                    })
                    .collect()
            })
            .collect();
        Self {
            block_vecs,
            inst_cert_vecs,
        }
    }

    fn as_func_and_release_refs(
        &'a self,
        owned_funcs: &'a [OwnedFuncCert],
        owned_m3_funcs: &'a [OwnedFuncReleaseCert],
    ) -> (Vec<FuncCert<'a>>, Vec<Vec<M3BlockCert<'a>>>) {
        let func_refs = owned_funcs
            .iter()
            .zip(self.block_vecs.iter())
            .map(|(f, blks)| FuncCert {
                entry_rip: f.entry_rip,
                expected_irq_rip: f.expected_irq_rip,
                isr_frame_region: f.isr_frame_region,
                num_func_vars: f.num_func_vars,
                num_exit_vars: f.num_exit_vars,
                entry_func_node_len: f.entry_func_node_len,
                ret_addr_node: f.ret_addr_node,
                func_nodes: &f.func_nodes,
                preconditions: &f.preconditions,
                precond_steps: &f.precond_steps,
                postconditions: &f.postconditions,
                regions: &f.regions,
                region_invs: &f.region_invs,
                entry_core: f.entry_core,
                entry_overrides: &f.entry_overrides,
                exit_core: f.exit_core,
                exit_overrides: &f.exit_overrides,
                alt_exit: f.alt_exit.as_ref().map(OwnedAltExitSpec::as_cert_ref),
                blocks: blks,
                uses_simd: f.uses_simd,
                block_entry_ymms: &f.block_entry_ymms,
                exit_ymm: f.exit_ymm,
            })
            .collect();

        let m3_block_vecs = owned_m3_funcs
            .iter()
            .zip(self.inst_cert_vecs.iter())
            .map(|(mf, ic_vecs)| {
                mf.blocks
                    .iter()
                    .zip(ic_vecs.iter())
                    .map(|(mb, ics)| M3BlockCert {
                        entry_pub_ranges: &mb.entry_pub_ranges,
                        entry_untouched_regions: mb.entry_untouched_regions,
                        inst_certs: ics,
                        term_releases: &mb.term_releases,
                        term_pub_range_load: mb.term_pub_range_load,
                        term_pub_range_write: mb.term_pub_range_write,
                        term_rep_strided_copy: mb.term_rep_strided_copy,
                        term_pub_range_ops: &mb.term_pub_range_ops,
                        edge_ranges: &mb.edge_ranges,
                        edge2_ranges: &mb.edge2_ranges,
                        call_cert: mb.call_cert.as_ref().map(OwnedCallReleaseCert::as_ref),
                        exit_ranges: &mb.exit_ranges,
                    })
                    .collect()
            })
            .collect();

        (func_refs, m3_block_vecs)
    }
}

fn collect_release_func_refs<'a>(
    owned_m3_funcs: &'a [OwnedFuncReleaseCert],
    m3_block_vecs: &'a [Vec<M3BlockCert<'a>>],
) -> Vec<M3FuncCert<'a>> {
    owned_m3_funcs
        .iter()
        .zip(m3_block_vecs.iter())
        .map(|(mf, blks)| M3FuncCert {
            entry_pub_ranges: &mf.entry_pub_ranges,
            exit_pub_ranges: &mf.exit_pub_ranges,
            alt_exit_pub_ranges: &mf.alt_exit_pub_ranges,
            alt_exit_untouched_regions: mf.alt_exit_untouched_regions,
            blocks: blks,
        })
        .collect()
}

/// Validate a paired M3 steady-state bundle through the Verus-verified `check_m3_bundle`.
#[allow(clippy::too_many_arguments)]
pub fn check_owned_secrecy_bundle(
    code_base: u64,
    code: &[u8],
    rdata_base: u64,
    rdata: &[u8],
    layout: &OwnedSteadyStateLayout,
    rps: &[ReleasePointSpec],
    owned_funcs: &[OwnedFuncCert],
    owned_m3_funcs: &[OwnedFuncReleaseCert],
    irq_cert_idx: Option<u16>,
) -> bool {
    if owned_funcs.len() != owned_m3_funcs.len() {
        return false;
    }
    let storage = BorrowedFuncStorage::new(owned_funcs, owned_m3_funcs);
    let (func_refs, m3_block_vecs) = storage.as_func_and_release_refs(owned_funcs, owned_m3_funcs);
    let m3_func_refs = collect_release_func_refs(owned_m3_funcs, &m3_block_vecs);
    let bundle = CertBundle {
        funcs: &func_refs,
        irq_cert_idx,
        m3_funcs: Some(&m3_func_refs),
    };
    let layout_exec = layout.as_exec();
    check_m3_bundle(
        &bundle,
        &layout_exec,
        rps,
        code,
        code_base,
        rdata,
        rdata_base,
    )
}

/// Pinpoint the exact function, block, or RIP rejected by `check_m3_bundle`.
#[allow(clippy::too_many_arguments)]
pub fn diagnose_owned_secrecy_bundle(
    code_base: u64,
    code: &[u8],
    rdata_base: u64,
    rdata: &[u8],
    layout: &OwnedSteadyStateLayout,
    rps: &[ReleasePointSpec],
    owned_funcs: &[OwnedFuncCert],
    owned_m3_funcs: &[OwnedFuncReleaseCert],
    irq_cert_idx: Option<u16>,
) -> String {
    if owned_funcs.is_empty() {
        return "owned_funcs is empty".to_string();
    }
    if owned_funcs.len() != owned_m3_funcs.len() {
        return format!(
            "owned_funcs.len()={} != owned_m3_funcs.len()={}",
            owned_funcs.len(),
            owned_m3_funcs.len()
        );
    }
    let storage = BorrowedFuncStorage::new(owned_funcs, owned_m3_funcs);
    let (func_refs, m3_block_vecs) = storage.as_func_and_release_refs(owned_funcs, owned_m3_funcs);
    let m3_func_refs = collect_release_func_refs(owned_m3_funcs, &m3_block_vecs);
    let bundle = CertBundle {
        funcs: &func_refs,
        irq_cert_idx,
        m3_funcs: Some(&m3_func_refs),
    };
    let layout_exec = layout.as_exec();

    if !m3_func_refs[0].entry_pub_ranges.is_empty() {
        return format!(
            "root `{}` m3_func.entry_pub_ranges must be empty (got {})",
            owned_funcs[0].name,
            m3_func_refs[0].entry_pub_ranges.len()
        );
    }
    for (bi, b) in bundle.funcs[0].blocks.iter().enumerate() {
        if matches!(b.term, BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_)) {
            return format!(
                "root `{}` block[{bi}] @ 0x{:x} illegally returns",
                owned_funcs[0].name, b.entry_core.rip
            );
        }
    }
    for fi in 0..func_refs.len() {
        if !check_func_wf_exec(&func_refs[fi], rdata_base, rdata) {
            return format!(
                "func[{fi}] `{}` failed check_func_wf_exec",
                owned_funcs[fi].name
            );
        }
        if !check_m3_func_wf_exec(&func_refs[fi], &m3_func_refs[fi]) {
            return format!(
                "func[{fi}] `{}` failed check_m3_func_wf_exec (blocks0_prs={}, fn_prs={})",
                owned_funcs[fi].name,
                owned_m3_funcs[fi]
                    .blocks
                    .first()
                    .map_or(0, |b| b.entry_pub_ranges.len()),
                owned_m3_funcs[fi].entry_pub_ranges.len()
            );
        }
    }
    for fi in 0..func_refs.len() {
        for bi in 0..func_refs[fi].blocks.len() {
            let term_tag = match &owned_funcs[fi].blocks[bi].term {
                super::OwnedTermCert::Jmp(_) => "Jmp",
                super::OwnedTermCert::Jcc { .. } => "Jcc",
                super::OwnedTermCert::Ret(_) => "Ret",
                super::OwnedTermCert::Iretq(_) => "Iretq",
                super::OwnedTermCert::Call(_) => "Call",
                super::OwnedTermCert::Rep(_) => "Rep",
                super::OwnedTermCert::Hlt(_) => "Hlt",
                super::OwnedTermCert::Ud2Unreachable(_) => "Ud2",
                super::OwnedTermCert::Fallthrough { .. } => "Fallthrough",
            };
            if !if func_refs[fi].uses_simd {
                uws_x86_ct::symbolic::simd_block::check_simd_leaf_block_cert(
                    &func_refs,
                    Some(&m3_func_refs),
                    fi,
                    bi,
                    rps,
                    code,
                    code_base,
                    rdata_base,
                    rdata,
                    SymbolicPolicy::M3,
                )
            } else {
                check_symbolic_block_cert(
                    &func_refs,
                    Some(&m3_func_refs),
                    fi,
                    bi,
                    rps,
                    code,
                    code_base,
                    rdata_base,
                    rdata,
                    SymbolicPolicy::M3,
                )
            } {
                return format!(
                    "func[{fi}] `{}` block[{bi}] @ 0x{:x} (term={term_tag}, entry_prs={}, ic={}) failed check_m3_block_cert",
                    owned_funcs[fi].name,
                    func_refs[fi].blocks[bi].entry_core.rip,
                    owned_m3_funcs[fi].blocks[bi].entry_pub_ranges.len(),
                    owned_m3_funcs[fi].blocks[bi].inst_certs.len(),
                );
            }
        }
    }
    if check_m3_bundle(
        &bundle,
        &layout_exec,
        rps,
        code,
        code_base,
        rdata,
        rdata_base,
    ) {
        "check_m3_bundle passed".to_string()
    } else {
        "check_m3_bundle returned false after per-func/block checks (layout mismatch, cycle in call graph, or code/rdata range overflow)".to_string()
    }
}

/// Construct the matching `OwnedFuncReleaseCert` for `uws_irq_eoi_isr` (aligned 1:1 with
/// `m2::build_uws_irq_eoi_isr_cert`).
pub fn build_uws_irq_eoi_isr_release_cert(isr_cert: &OwnedFuncCert) -> OwnedFuncReleaseCert {
    OwnedFuncReleaseCert {
        entry_pub_ranges: Vec::new(),
        exit_pub_ranges: Vec::new(),
        alt_exit_pub_ranges: Vec::new(),
        alt_exit_untouched_regions: 0,
        blocks: isr_cert
            .blocks
            .iter()
            .map(|b| OwnedBlockReleaseCert {
                entry_pub_ranges: Vec::new(),
                entry_untouched_regions: 0,
                inst_certs: vec![OwnedInstReleaseCert::default(); b.inst_hints.len()],
                term_releases: Vec::new(),
                term_pub_range_load: None,
                term_pub_range_write: None,
                term_rep_strided_copy: None,
                term_pub_range_ops: Vec::new(),
                edge_ranges: Vec::new(),
                edge2_ranges: Vec::new(),
                call_cert: None,
                exit_ranges: Vec::new(),
            })
            .collect(),
    }
}

/// Check a single module's partial M3 bundle (root + internal helpers + WF stub placeholders
/// for declared boundaries) through frozen `check_func_wf_exec`, `check_m3_func_wf_exec`,
/// and `check_m3_block_cert`.
#[allow(clippy::too_many_arguments)]
pub fn check_partial_secrecy_bundle(
    code_base: u64,
    code: &[u8],
    rdata_base: u64,
    rdata: &[u8],
    rps: &[ReleasePointSpec],
    partial_funcs: &[OwnedFuncCert],
    partial_m3_funcs: &[OwnedFuncReleaseCert],
    stub_indices: &HashSet<u16>,
    stub_specs: &[Option<(&OwnedFuncCert, &OwnedFuncReleaseCert)>],
) -> Result<(), String> {
    if partial_funcs.len() != partial_m3_funcs.len() {
        return Err(format!(
            "partial M3 bundle len mismatch: funcs={} vs m3_funcs={}",
            partial_funcs.len(),
            partial_m3_funcs.len()
        ));
    }
    let mut check_owned: Vec<OwnedFuncCert> = Vec::with_capacity(partial_funcs.len());
    let mut check_m3_owned: Vec<OwnedFuncReleaseCert> = Vec::with_capacity(partial_m3_funcs.len());
    for i in 0..partial_funcs.len() {
        let fi = i as u16;
        if stub_indices.contains(&fi) {
            let (wf_fn, wf_m3) = stub_specs
                .get(i)
                .and_then(|o| *o)
                .ok_or_else(|| format!("missing M3 WF stub placeholder for partial func[{fi}]"))?;
            check_owned.push(wf_fn.clone());
            check_m3_owned.push(wf_m3.clone());
        } else {
            check_owned.push(partial_funcs[i].clone());
            check_m3_owned.push(partial_m3_funcs[i].clone());
        }
    }

    let storage = BorrowedFuncStorage::new(&check_owned, &check_m3_owned);
    let (func_refs, m3_block_vecs) =
        storage.as_func_and_release_refs(&check_owned, &check_m3_owned);
    let m3_func_refs = collect_release_func_refs(&check_m3_owned, &m3_block_vecs);

    for fi in 0..func_refs.len() {
        if !check_func_wf_exec(&func_refs[fi], rdata_base, rdata) {
            return Err(format!(
                "partial M3 check: func[{fi}] `{}` failed check_func_wf_exec",
                check_owned[fi].name
            ));
        }
        if !check_m3_func_wf_exec(&func_refs[fi], &m3_func_refs[fi]) {
            let f = &func_refs[fi];
            let mf = &m3_func_refs[fi];
            let find_param_ov = |ovs: &[uws_x86_ct::symbolic::domain::TrackedMemByte],
                                 prs: &[PubMemRange]| {
                ovs.iter().find_map(|o| {
                    (matches!(
                        o.val,
                        uws_x86_ct::symbolic::domain::AbsByte::Param(_)
                            | uws_x86_ct::symbolic::domain::AbsByte::CallerXmm(_)
                    ) && prs.iter().any(|p| p.region_idx == o.region_idx))
                    .then_some((o.region_idx, o.off))
                })
            };
            let mut reasons = Vec::new();
            if f.regions.len() > MAX_M3_REGIONS || mf.blocks.len() != f.blocks.len() {
                reasons.push(format!(
                    "hdr(regs={}/{}, blks={}/{})",
                    f.regions.len(),
                    MAX_M3_REGIONS,
                    mf.blocks.len(),
                    f.blocks.len()
                ));
            }
            if mf.entry_pub_ranges.len() > MAX_PUB_RANGES
                || !check_pub_ranges_wf(
                    mf.entry_pub_ranges,
                    f.regions,
                    f.entry_func_node_len as usize,
                )
                || find_param_ov(f.entry_overrides, mf.entry_pub_ranges).is_some()
            {
                reasons.push(format!(
                    "entry_prs(len={}, wf={}, param_ov={:?})",
                    mf.entry_pub_ranges.len(),
                    check_pub_ranges_wf(
                        mf.entry_pub_ranges,
                        f.regions,
                        f.entry_func_node_len as usize
                    ),
                    find_param_ov(f.entry_overrides, mf.entry_pub_ranges),
                ));
            }
            if mf.exit_pub_ranges.len() > MAX_PUB_RANGES
                || !check_pub_ranges_wf(mf.exit_pub_ranges, f.regions, f.func_nodes.len())
                || find_param_ov(f.exit_overrides, mf.exit_pub_ranges).is_some()
            {
                reasons.push(format!(
                    "exit_prs(len={}, wf={}, param_ov={:?})",
                    mf.exit_pub_ranges.len(),
                    check_pub_ranges_wf(mf.exit_pub_ranges, f.regions, f.func_nodes.len()),
                    find_param_ov(f.exit_overrides, mf.exit_pub_ranges),
                ));
            }
            match f.alt_exit {
                None => {
                    if !mf.alt_exit_pub_ranges.is_empty() || mf.alt_exit_untouched_regions != 0 {
                        reasons.push(format!(
                            "alt_none(prs={}, untouched={:#x})",
                            mf.alt_exit_pub_ranges.len(),
                            mf.alt_exit_untouched_regions
                        ));
                    }
                }
                Some(alt) => {
                    if mf.alt_exit_pub_ranges.len() > MAX_PUB_RANGES
                        || !check_pub_ranges_wf(
                            mf.alt_exit_pub_ranges,
                            f.regions,
                            f.func_nodes.len(),
                        )
                        || find_param_ov(alt.exit_overrides, mf.alt_exit_pub_ranges).is_some()
                        || !check_untouched_mask_wf_exec(mf.alt_exit_untouched_regions, f.regions)
                    {
                        reasons.push(format!(
                            "alt_some(prs_len={}, wf={}, param_ov={:?}, untouched={:#x}, untouched_wf={})",
                            mf.alt_exit_pub_ranges.len(),
                            check_pub_ranges_wf(
                                mf.alt_exit_pub_ranges,
                                f.regions,
                                f.func_nodes.len()
                            ),
                            find_param_ov(alt.exit_overrides, mf.alt_exit_pub_ranges),
                            mf.alt_exit_untouched_regions,
                            check_untouched_mask_wf_exec(mf.alt_exit_untouched_regions, f.regions),
                        ));
                    }
                }
            }
            if !mf.blocks.is_empty()
                && (mf.blocks[0].entry_pub_ranges.len() != mf.entry_pub_ranges.len()
                    || mf.blocks[0].entry_pub_ranges != mf.entry_pub_ranges)
            {
                reasons.push(format!(
                    "b0_prs_mismatch(b0={}, fn={})",
                    mf.blocks[0].entry_pub_ranges.len(),
                    mf.entry_pub_ranges.len()
                ));
            }
            for (bi, (b, mb)) in f.blocks.iter().zip(mf.blocks.iter()).enumerate() {
                let pr_wf =
                    check_pub_ranges_wf(mb.entry_pub_ranges, f.regions, b.entry_node_len as usize);
                let p_ov = find_param_ov(b.entry_overrides, mb.entry_pub_ranges);
                let u_wf = check_untouched_mask_wf_exec(mb.entry_untouched_regions, f.regions);
                if mb.entry_pub_ranges.len() > MAX_PUB_RANGES
                    || mb.inst_certs.len() != b.inst_hints.len()
                    || !pr_wf
                    || p_ov.is_some()
                    || !u_wf
                {
                    reasons.push(format!(
                        "blk[{bi}](prs={}, ic={}/{}, pr_wf={}, param_ov={:?}, u_wf={}, untouched={:#x})",
                        mb.entry_pub_ranges.len(),
                        mb.inst_certs.len(),
                        b.inst_hints.len(),
                        pr_wf,
                        p_ov,
                        u_wf,
                        mb.entry_untouched_regions,
                    ));
                    break;
                }
            }
            return Err(format!(
                "partial M3 check: func[{fi}] `{}` failed check_m3_func_wf_exec [{}]",
                check_owned[fi].name,
                reasons.join("; ")
            ));
        }
    }

    for fi in 0..func_refs.len() {
        if stub_indices.contains(&(fi as u16)) {
            continue;
        }
        for bi in 0..func_refs[fi].blocks.len() {
            if !if func_refs[fi].uses_simd {
                uws_x86_ct::symbolic::simd_block::check_simd_leaf_block_cert(
                    &func_refs,
                    Some(&m3_func_refs),
                    fi,
                    bi,
                    rps,
                    code,
                    code_base,
                    rdata_base,
                    rdata,
                    SymbolicPolicy::M3,
                )
            } else {
                check_symbolic_block_cert(
                    &func_refs,
                    Some(&m3_func_refs),
                    fi,
                    bi,
                    rps,
                    code,
                    code_base,
                    rdata_base,
                    rdata,
                    SymbolicPolicy::M3,
                )
            } {
                let b = &check_owned[fi].blocks[bi];
                let mb = &check_m3_owned[fi].blocks[bi];
                let term_tag = match &b.term {
                    OwnedTermCert::Jmp(_) => "Jmp",
                    OwnedTermCert::Jcc { .. } => "Jcc",
                    OwnedTermCert::Ret(_) => "Ret",
                    OwnedTermCert::Iretq(_) => "Iretq",
                    OwnedTermCert::Call(cc) => {
                        let callee_name = check_owned
                            .get(cc.callee_idx as usize)
                            .map(|c| c.name.as_str())
                            .unwrap_or("?");
                        let m1_ok = check_symbolic_block_cert(
                            &func_refs,
                            None,
                            fi,
                            bi,
                            &[],
                            code,
                            code_base,
                            rdata_base,
                            rdata,
                            SymbolicPolicy::M1,
                        );
                        return Err(format!(
                            "partial M3 check: func[{fi}] `{}` block[{bi}] @ 0x{:x} (Call -> func[{}] `{}`, m1_ok={m1_ok}, entry_prs={}, ic={}, term_prs={}) failed check_m3_block_cert",
                            check_owned[fi].name,
                            b.entry_core.rip,
                            cc.callee_idx,
                            callee_name,
                            mb.entry_pub_ranges.len(),
                            mb.inst_certs.len(),
                            mb.call_cert.as_ref().map_or(0, |c| c.pre_releases.len()),
                        ));
                    }
                    OwnedTermCert::Hlt(_) => "Hlt",
                    OwnedTermCert::Rep(_) => "Rep",
                    OwnedTermCert::Ud2Unreachable(_) => "Ud2",
                    OwnedTermCert::Fallthrough { .. } => "Fallthrough",
                };
                let m1_ok = check_symbolic_block_cert(
                    &func_refs,
                    None,
                    fi,
                    bi,
                    &[],
                    code,
                    code_base,
                    rdata_base,
                    rdata,
                    SymbolicPolicy::M1,
                );
                return Err(format!(
                    "partial M3 check: func[{fi}] `{}` block[{bi}] @ 0x{:x} (term={term_tag}, m1_ok={m1_ok}, entry_prs={}, ic={}, term_rel={}, exit_ranges={}) failed check_m3_block_cert",
                    check_owned[fi].name,
                    b.entry_core.rip,
                    mb.entry_pub_ranges.len(),
                    mb.inst_certs.len(),
                    mb.term_releases.len(),
                    mb.exit_ranges.len(),
                ));
            }
        }
    }
    Ok(())
}
