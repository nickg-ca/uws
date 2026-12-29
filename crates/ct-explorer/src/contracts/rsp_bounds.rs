//! Per-block M2 `RSP` stack-region proof injection and per-function 512 KiB stack mirrors.

use uws_x86_ct::isa::model::{AluOp, Width, X86Inst};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, FreshLoadBind, MAX_BLOCK_NODES, ProofRule,
    RegionKind, SymNode, TrackedMemByte, VerifiedStep, check_proof_steps,
};
use uws_x86_ct::symbolic::step::{
    MAX_OVERRIDES, SingleTracePromote, StepBlockCtx, SymCoreState, is_ext_nonterm_inst,
    step_sym_ext_inst, step_sym_hw_rng_single_trace, step_sym_inst,
};

use crate::explorer::{OwnedFuncCert, OwnedTermCert, decode_at_rip, prove_constraint_in_ctx};
use uws_ct_dag::dag::{ProofCtx, SymDag};
use uws_ct_dag::pe::PeSections;
use uws_ct_dag::pe::STEADY_STATE_STACK_BYTES;

pub fn replay_apply_st_promote(
    core: &mut SymCoreState,
    cur_var: &mut u16,
    prom: SingleTracePromote,
) {
    *cur_var = cur_var.wrapping_add(1);
    match prom {
        SingleTracePromote::Flag { which, var_node } => match which {
            FlagId::Cf => core.flags.cf = AbsFlag::Sym(var_node),
            FlagId::Pf => core.flags.pf = AbsFlag::Sym(var_node),
            FlagId::Af => core.flags.af = AbsFlag::Sym(var_node),
            FlagId::Zf => core.flags.zf = AbsFlag::Sym(var_node),
            FlagId::Sf => core.flags.sf = AbsFlag::Sym(var_node),
            FlagId::Of => core.flags.of = AbsFlag::Sym(var_node),
        },
        SingleTracePromote::Reg {
            reg,
            width,
            var_node,
        } => {
            let nbytes = match width {
                Width::W8 => 1usize,
                Width::W16 => 2usize,
                Width::W32 => 4usize,
                Width::W64 => 8usize,
            };
            let base = (reg as usize) * 8;
            for k in 0..nbytes {
                core.regs[base + k] = AbsByte::PubExpr {
                    node: var_node,
                    byte_idx: k as u8,
                };
            }
        }
    }
}

/// Check if `regs[RSP]` already satisfies frozen `uws_x86_ct::symbolic::safety_cfi::check_sym_rsp_in_stack_region`'s
/// fast paths (concrete const, `== stack_base`, `AddrVal(stack_base, disp <= stack_len)`,
/// `stack_base == AddrVal(r4_n, -d)` with `d <= stack_len`, or `Const` in range) or existing steps.
///
/// Returns:
/// - `Ok(None)` if frozen `check_sym_rsp_in_stack_region` already returns `true`,
/// - `Ok(Some(r4_n))` if `regs[RSP]` is `PubExpr(r4_n)` and needs `Ule(stack_base, r4_n)` / `Ule(r4_n, end_n)`,
/// - `Err(msg)` if `regs[RSP]` cannot be accepted by `check_sym_rsp_in_stack_region` (out-of-range
///   or non-const-stack concrete `Const`, or `Secret`/mixed bytes).
fn rsp_already_checked_in_stack(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    stack_base: u16,
    stack_len: u16,
    regs: &[AbsByte; 128],
) -> Result<Option<u16>, String> {
    // Concrete Const fast path (Fast path 0).
    let mut all_const = true;
    let mut c = 0u64;
    for k in 0..8usize {
        if let AbsByte::Const(b) = regs[32 + k] {
            c |= (b as u64) << (8 * k);
        } else {
            all_const = false;
            break;
        }
    }
    if all_const {
        if let (Some(&SymNode::Const(sb_c)), Some(&SymNode::Const(sl_c))) = (
            nodes.get(stack_base as usize),
            nodes.get(stack_len as usize),
        ) {
            if sb_c <= c && (c as u128) <= (sb_c as u128) + (sl_c as u128) {
                return Ok(None);
            }
        }
        return Err(format!(
            "concrete Const RSP={c:#x} not in const stack [{:?}, +{:?}]",
            nodes.get(stack_base as usize),
            nodes.get(stack_len as usize),
        ));
    }

    let AbsByte::PubExpr {
        node: r4_n,
        byte_idx: 0,
    } = regs[32]
    else {
        return Err(format!("non-PubExpr RSP bytes: {:?}", &regs[32..40]));
    };
    for k in 1..8usize {
        if regs[32 + k]
            != (AbsByte::PubExpr {
                node: r4_n,
                byte_idx: k as u8,
            })
        {
            return Err(format!("mixed RSP bytes: {:?}", &regs[32..40]));
        }
    }
    if r4_n == stack_base {
        return Ok(None);
    }
    if let Some(&SymNode::AddrVal {
        base: Some(b0),
        index: None,
        disp,
        mask: u64::MAX,
        ..
    }) = nodes.get(r4_n as usize)
    {
        if b0 == stack_base {
            if let Some(&SymNode::Const(sl_c)) = nodes.get(stack_len as usize) {
                if disp <= sl_c {
                    return Ok(None);
                }
            }
            if steps.iter().any(|st| {
                matches!(
                    st.out,
                    Constraint::Ule { a, b }
                        if b == stack_len
                            && matches!(nodes.get(a as usize), Some(&SymNode::Const(ca)) if disp <= ca)
                )
            }) {
                return Ok(None);
            }
        }
    }
    if let Some(&SymNode::AddrVal {
        base: Some(b0),
        index: None,
        disp,
        mask: u64::MAX,
        ..
    }) = nodes.get(stack_base as usize)
    {
        if b0 == r4_n {
            if let Some(&SymNode::Const(sl_c)) = nodes.get(stack_len as usize) {
                let d = 0u64.wrapping_sub(disp);
                if d <= sl_c {
                    return Ok(None);
                }
            }
        }
    }
    if let (Some(&SymNode::Const(cv)), Some(&SymNode::Const(sb_c)), Some(&SymNode::Const(sl_c))) = (
        nodes.get(r4_n as usize),
        nodes.get(stack_base as usize),
        nodes.get(stack_len as usize),
    ) {
        if sb_c <= cv && (cv as u128) <= (sb_c as u128) + (sl_c as u128) {
            return Ok(None);
        }
    }
    // Check if General path 4 is already satisfied by existing `steps`.
    let has_lo = steps.iter().any(|st| {
        st.out
            == Constraint::Ule {
                a: stack_base,
                b: r4_n,
            }
    });
    let has_hi = steps.iter().any(|st| {
        if let Constraint::Ule { a, b: end_n } = st.out {
            if a == r4_n {
                return match nodes.get(end_n as usize) {
                    Some(&SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: xa,
                        b: xb,
                        cf_in: AbsFlagPub::Const(false),
                    }) => {
                        (xa == stack_base && xb == stack_len)
                            || (xa == stack_len && xb == stack_base)
                    }
                    Some(&SymNode::AddrVal {
                        base: Some(b0),
                        index: None,
                        disp,
                        mask: u64::MAX,
                        ..
                    }) => {
                        b0 == stack_base
                            && matches!(nodes.get(stack_len as usize), Some(&SymNode::Const(sl_c)) if disp <= sl_c)
                    }
                    Some(&SymNode::Const(ce)) => matches!(
                        (nodes.get(stack_base as usize), nodes.get(stack_len as usize)),
                        (Some(&SymNode::Const(sb_c)), Some(&SymNode::Const(sl_c)))
                            if (ce as u128) <= (sb_c as u128) + (sl_c as u128)
                    ),
                    _ => false,
                };
            }
        }
        false
    });
    if has_lo && has_hi {
        Ok(None)
    } else {
        Ok(Some(r4_n))
    }
}

/// Ensure every block in a non-ISR function carries the `Ule(stack_base, rsp)` and
/// `Ule(rsp, stack_end)` proof steps required by frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_block_exec`
/// at block entry and after every non-terminator instruction modifying `RSP` (e.g. `sub rsp, N`,
/// `add rsp, N`, `lea rsp, [rsp - N]`, `push`, `pop`).
pub fn ensure_safety_rsp_bounds_in_func(
    pe: &PeSections,
    func: &mut OwnedFuncCert,
) -> Result<(), String> {
    if func.isr_frame_region.is_some() || func.regions.is_empty() {
        return Ok(());
    }
    let stack_base = func.regions[0].base_node;
    let stack_len = func.regions[0].len_node;

    for (bi, blk) in func.blocks.iter_mut().enumerate() {
        let mut needed: Vec<u16> = Vec::new();
        let mut core = blk.entry_core;
        let mut ymm_opt = func.uses_simd.then(|| func.block_entry_ymms[bi]);
        let mut ov_buf = [TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Secret,
        }; MAX_OVERRIDES];
        let mut ov_len = blk.entry_overrides.len();
        ov_buf[..ov_len].copy_from_slice(&blk.entry_overrides);
        let mut cur_var = blk.num_entry_vars;

        if let Some(rn) =
            rsp_already_checked_in_stack(&blk.nodes, &blk.steps, stack_base, stack_len, &core.regs)
                .map_err(|e| {
                    format!(
                        "ensure_m2_rsp_bounds: entry RSP invalid in `{}` block[{bi}] @ {:#x}: {e}",
                        func.name, blk.entry_core.rip
                    )
                })?
        {
            if !needed.contains(&rn) {
                needed.push(rn);
            }
        }

        let bctx = StepBlockCtx {
            num_entry_vars: blk.num_entry_vars,
            fresh_vars: &blk.fresh_vars,
            region_invs: &func.region_invs,
        };
        for hint in &blk.inst_hints {
            let (inst, inst_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
            if let Some(prom) = hint.st_promote {
                replay_apply_st_promote(&mut core, &mut cur_var, prom);
            }
            let mut bound_load: Option<FreshLoadBind> = None;
            let is_st_hw_rng = matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. })
                && hint.res_hi_node.is_some();
            let ok = if let Some(ymm) = ymm_opt.as_mut() {
                if let X86Inst::Simd(si) = inst {
                    uws_x86_ct::symbolic::simd::step_sym_simd_inst(
                        &blk.nodes,
                        blk.num_vars,
                        &func.regions,
                        &blk.steps,
                        pe.rdata_base,
                        &pe.rdata,
                        &mut core,
                        ymm,
                        &mut ov_buf,
                        &mut ov_len,
                        bctx,
                        &mut cur_var,
                        si,
                        inst_len as u64,
                        hint,
                    )
                } else {
                    step_sym_inst(
                        &blk.nodes,
                        blk.num_vars,
                        &func.regions,
                        &blk.steps,
                        pe.rdata_base,
                        &pe.rdata,
                        &mut core,
                        &mut ov_buf,
                        &mut ov_len,
                        bctx,
                        &mut cur_var,
                        &mut bound_load,
                        inst,
                        inst_len as u64,
                        hint,
                    )
                }
            } else if is_st_hw_rng {
                step_sym_hw_rng_single_trace(
                    &blk.nodes,
                    blk.num_vars,
                    &func.regions,
                    &blk.steps,
                    pe.rdata_base,
                    &pe.rdata,
                    &mut core,
                    &ov_buf,
                    ov_len,
                    bctx,
                    &mut cur_var,
                    inst,
                    inst_len as u64,
                    hint,
                )
            } else if is_ext_nonterm_inst(inst) {
                step_sym_ext_inst(
                    &blk.nodes,
                    blk.num_vars,
                    &func.regions,
                    &blk.steps,
                    pe.rdata_base,
                    &pe.rdata,
                    &mut core,
                    &ov_buf,
                    ov_len,
                    bctx,
                    &mut cur_var,
                    inst,
                    inst_len as u64,
                    hint,
                )
            } else {
                step_sym_inst(
                    &blk.nodes,
                    blk.num_vars,
                    &func.regions,
                    &blk.steps,
                    pe.rdata_base,
                    &pe.rdata,
                    &mut core,
                    &mut ov_buf,
                    &mut ov_len,
                    bctx,
                    &mut cur_var,
                    &mut bound_load,
                    inst,
                    inst_len as u64,
                    hint,
                )
            };
            if !ok {
                return Err(format!(
                    "ensure_m2_rsp_bounds: replay failed on `{}` block[{bi}] @ {:#x}",
                    func.name, core.rip
                ));
            }
            if let Some(rn) = rsp_already_checked_in_stack(
                &blk.nodes,
                &blk.steps,
                stack_base,
                stack_len,
                &core.regs,
            )
            .map_err(|e| {
                format!(
                    "ensure_m2_rsp_bounds: post-inst RSP invalid in `{}` block[{bi}] @ {:#x} (entry {:#x}): {e}",
                    func.name, core.rip, blk.entry_core.rip
                )
            })? {
                if !needed.contains(&rn) {
                    needed.push(rn);
                }
            }
        }

        if needed.is_empty() {
            continue;
        }
        let mut dag = SymDag::from_nodes(blk.num_vars, blk.nodes.clone());
        let mut ctx = ProofCtx::with_existing_steps(blk.assumptions.clone(), blk.steps.clone());
        let end_n = match (
            dag.nodes.get(stack_base as usize).copied(),
            dag.nodes.get(stack_len as usize).copied(),
        ) {
            (Some(SymNode::Const(sb_c)), Some(SymNode::Const(sl_c))) => {
                dag.const_u64(sb_c.wrapping_add(sl_c))
            }
            (_, Some(SymNode::Const(sl_c))) => dag.addr_offset(stack_base, sl_c),
            _ => dag.intern(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: stack_base,
                b: stack_len,
                cf_in: AbsFlagPub::Const(false),
            }),
        };
        let mut premises_loaded = false;
        let ensure_premises = |ctx: &mut ProofCtx, done: &mut bool| {
            if *done {
                return;
            }
            *done = true;
            let mut steps = ctx.steps.clone();
            let old_len = steps.len();
            for (ai, &c) in blk.assumptions.iter().enumerate() {
                if !steps.iter().any(|st| st.out == c) {
                    steps.push(VerifiedStep {
                        rule: ProofRule::Premise { idx: ai as u16 },
                        out: c,
                    });
                }
            }
            if steps.len() > old_len {
                *ctx = ProofCtx::with_existing_steps(blk.assumptions.clone(), steps);
            }
        };
        for rn in needed {
            let mut lo_ok = ctx.prove_ule(&mut dag, stack_base, rn).is_some();
            if !lo_ok {
                ensure_premises(&mut ctx, &mut premises_loaded);
                lo_ok = ctx.prove_ule(&mut dag, stack_base, rn).is_some();
            }
            // Handle `___rust_probestack` loop form `Sub(Add(stack_base, Sub(C1, m)), b)` where
            // `assumptions` has `Ule(c_lo, Sub(C0, m))` with `b <= c_lo` and `C0 <= C1`:
            // reassociate to `Add(stack_base, Sub(y, b))` and prove `Ule(stack_base, reassoc)`.
            if !lo_ok {
                if let Some(&SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: lhs_n,
                    b: sub_b,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(rn as usize)
                {
                    if let Some(&SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: add_a,
                        b: add_b,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(lhs_n as usize)
                    {
                        let y_opt = if add_a == stack_base {
                            Some(add_b)
                        } else if add_b == stack_base {
                            Some(add_a)
                        } else {
                            None
                        };
                        if let Some(y_n) = y_opt {
                            // Bridge `Sub(C0, m) <= Sub(C1, m)` if `y_n == Sub(C1, m)`.
                            if let Some(&SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: y_lhs,
                                b: y_rhs,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(y_n as usize)
                            {
                                let n_len = dag.nodes.len();
                                for other_idx in 0..n_len {
                                    if let SymNode::AluVal {
                                        bin_op: AluOp::Sub,
                                        w: Width::W64,
                                        a: o_lhs,
                                        b: o_rhs,
                                        cf_in: AbsFlagPub::Const(false),
                                    } = dag.nodes[other_idx]
                                    {
                                        if o_rhs == y_rhs && o_lhs != y_lhs {
                                            let _ = ctx.prove_ule(&mut dag, other_idx as u16, y_n);
                                        }
                                    }
                                }
                            }
                            // Exact 2-step Verus `AddSubOrder` proof:
                            //   1. `NoOverflowAdd(stack_base, sub_b)`
                            //   2. `Ule(Add(stack_base, sub_b), Add(stack_base, y_n))` via `AddMono`
                            //   3. `AddSubOrder(p1, p2) ==> Ule(stack_base, Sub(Add(stack_base, y_n), sub_b))`
                            if let (Some(p_novf_b), Some(p_ule_by), Some(p_novf_y), Some(p_refl)) = (
                                prove_constraint_in_ctx(
                                    &mut dag,
                                    &mut ctx,
                                    Constraint::NoOverflowAdd {
                                        a: stack_base,
                                        b: sub_b,
                                    },
                                ),
                                ctx.prove_ule(&mut dag, sub_b, y_n),
                                prove_constraint_in_ctx(
                                    &mut dag,
                                    &mut ctx,
                                    Constraint::NoOverflowAdd {
                                        a: stack_base,
                                        b: y_n,
                                    },
                                ),
                                ctx.prove_ule(&mut dag, stack_base, stack_base),
                            ) {
                                let sum_ac = dag.intern(SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: stack_base,
                                    b: sub_b,
                                    cf_in: AbsFlagPub::Const(false),
                                });
                                let p_sum_ule = ctx.steps.len() as u16;
                                ctx.steps.push(VerifiedStep {
                                    rule: ProofRule::AddSubOrder {
                                        p1: p_refl,
                                        p2: Some(p_ule_by),
                                        p3: Some(p_novf_y),
                                    },
                                    out: Constraint::Ule {
                                        a: sum_ac,
                                        b: lhs_n,
                                    },
                                });
                                ctx.steps.push(VerifiedStep {
                                    rule: ProofRule::AddSubOrder {
                                        p1: p_novf_b,
                                        p2: Some(p_sum_ule),
                                        p3: None,
                                    },
                                    out: Constraint::Ule {
                                        a: stack_base,
                                        b: rn,
                                    },
                                });
                                // Rebuild index so subsequent `prove_ule` queries see the new steps.
                                ctx = ProofCtx::with_existing_steps(
                                    blk.assumptions.clone(),
                                    ctx.steps,
                                );
                                lo_ok = true;
                            }
                        }
                    }
                }
            }
            if !lo_ok {
                return Err(format!(
                    "ensure_m2_rsp_bounds: failed to prove stack_base({stack_base}) <= rsp({rn}={:?}) in `{}` block[{bi}] @ {:#x}",
                    dag.nodes.get(rn as usize),
                    func.name,
                    blk.entry_core.rip,
                ));
            }
            let mut hi_ok = ctx.prove_ule(&mut dag, rn, end_n).is_some();
            if !hi_ok {
                ensure_premises(&mut ctx, &mut premises_loaded);
                hi_ok = ctx.prove_ule(&mut dag, rn, end_n).is_some();
            }
            if !hi_ok {
                let (norm_rn, _) = ctx.normalize_node(&mut dag, rn);
                if norm_rn != rn {
                    let _ = ctx.prove_ule(&mut dag, norm_rn, end_n);
                    let _ = ctx.prove_eq(&mut dag, rn, norm_rn);
                    hi_ok = ctx.prove_ule(&mut dag, rn, end_n).is_some();
                }
            }
            if !hi_ok {
                // Also try bridging via any already-equal node in `ctx.steps` (e.g. `add rsp, rax`
                // in `___rust_probestack` epilogue proved equal to `rbp` / `AddrVal(sb, frame - 8)`).
                let eq_peers: Vec<u16> = ctx
                    .steps
                    .iter()
                    .filter_map(|st| match st.out {
                        Constraint::Eq { a, b } if a == rn => Some(b),
                        Constraint::Eq { a, b } if b == rn => Some(a),
                        _ => None,
                    })
                    .collect();
                for peer in eq_peers {
                    if ctx.prove_ule(&mut dag, peer, end_n).is_some()
                        && ctx.prove_ule(&mut dag, rn, end_n).is_some()
                    {
                        hi_ok = true;
                        break;
                    }
                }
            }
            if !hi_ok {
                // Handle `___rust_probestack` epilogue `add rsp, rax`:
                //   `rn == Add(sub_xy, c0)` where `sub_xy` is either:
                //     - `Sub(x, c0)` -> `rn == x <= end_n`, OR
                //     - `Sub(Sub(x, d), Sub(y, d))` -> first cancel `d` via `(x - d) - z == x - (d + z)`
                //       to get `sub_xy == Sub(x, y)`, then for `x == Add(sb, Sub(c1, m))`, `y == Sub(c0, m)`,
                //       prove `rn == Add(sb, c1) == AddrVal(sb, c1) <= end_n`!
                if let Some(&SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: sub_xy,
                    b: c0_n,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(rn as usize)
                {
                    let mk_add = |d: &mut SymDag, a: u16, b: u16| {
                        d.intern(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a,
                            b,
                            cf_in: AbsFlagPub::Const(false),
                        })
                    };
                    let mk_sub = |d: &mut SymDag, a: u16, b: u16| {
                        d.intern(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a,
                            b,
                            cf_in: AbsFlagPub::Const(false),
                        })
                    };
                    if let Some(&SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: raw_x,
                        b: raw_y,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(sub_xy as usize)
                    {
                        let push_st = |steps: &mut Vec<VerifiedStep>,
                                       rule: ProofRule,
                                       out: Constraint|
                         -> u16 {
                            let idx = steps.len() as u16;
                            steps.push(VerifiedStep { rule, out });
                            idx
                        };
                        let mut steps = ctx.steps.clone();
                        // Step A: if `raw_x == Sub(x0, d)` and `raw_y == Sub(y0, d)`, emit exact
                        // Verus `RingAddrId` + `Congruence` proof of `sub_xy == Sub(x0, y0)`.
                        let (eff_sub, eff_x, eff_y, eq_rn_eff) = match (
                            dag.nodes.get(raw_x as usize).copied(),
                            dag.nodes.get(raw_y as usize).copied(),
                        ) {
                            (
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: x0,
                                    b: d1,
                                    cf_in: AbsFlagPub::Const(false),
                                }),
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: y0,
                                    b: d2,
                                    cf_in: AbsFlagPub::Const(false),
                                }),
                            ) if d1 == d2 => {
                                let sum_yd = mk_add(&mut dag, raw_y, d1);
                                let sub_x_syd = mk_sub(&mut dag, x0, sum_yd);
                                let sub_x0_y0 = mk_sub(&mut dag, x0, y0);
                                let eff_rn = mk_add(&mut dag, sub_x0_y0, c0_n);
                                let s0 = push_st(
                                    &mut steps,
                                    ProofRule::RingAddrId { aux_node: None },
                                    Constraint::Eq {
                                        a: sub_xy,
                                        b: sub_x_syd,
                                    },
                                );
                                let s1 = push_st(
                                    &mut steps,
                                    ProofRule::RingAddrId { aux_node: None },
                                    Constraint::Eq { a: sum_yd, b: y0 },
                                );
                                let s2 = push_st(
                                    &mut steps,
                                    ProofRule::Congruence {
                                        eq1: None,
                                        eq2: Some(s1),
                                        eq3: None,
                                        feq: None,
                                    },
                                    Constraint::Eq {
                                        a: sub_x_syd,
                                        b: sub_x0_y0,
                                    },
                                );
                                let s3 = push_st(
                                    &mut steps,
                                    ProofRule::EqTrans { idx1: s0, idx2: s2 },
                                    Constraint::Eq {
                                        a: sub_xy,
                                        b: sub_x0_y0,
                                    },
                                );
                                let s4 = push_st(
                                    &mut steps,
                                    ProofRule::Congruence {
                                        eq1: Some(s3),
                                        eq2: None,
                                        eq3: None,
                                        feq: None,
                                    },
                                    Constraint::Eq { a: rn, b: eff_rn },
                                );
                                (sub_x0_y0, x0, y0, Some((eff_rn, s4)))
                            }
                            _ => (sub_xy, raw_x, raw_y, None),
                        };
                        let eff_rn = eq_rn_eff.map(|(r, _)| r).unwrap_or(rn);
                        if eff_y == c0_n {
                            let s_cancel = push_st(
                                &mut steps,
                                ProofRule::RingAddrId { aux_node: None },
                                Constraint::Eq {
                                    a: eff_rn,
                                    b: eff_x,
                                },
                            );
                            if let Some((_, s4)) = eq_rn_eff {
                                push_st(
                                    &mut steps,
                                    ProofRule::EqTrans {
                                        idx1: s4,
                                        idx2: s_cancel,
                                    },
                                    Constraint::Eq { a: rn, b: eff_x },
                                );
                            }
                            ctx = ProofCtx::with_existing_steps(blk.assumptions.clone(), steps);
                            if ctx.prove_ule(&mut dag, eff_x, end_n).is_some()
                                && ctx.prove_ule(&mut dag, rn, end_n).is_some()
                            {
                                hi_ok = true;
                            }
                        } else if let (
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: sb_n,
                                b: sub_c1_m,
                                cf_in: AbsFlagPub::Const(false),
                            }),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: y_c0,
                                b: m_n,
                                cf_in: AbsFlagPub::Const(false),
                            }),
                        ) = (
                            dag.nodes.get(eff_x as usize).copied(),
                            dag.nodes.get(eff_y as usize).copied(),
                        ) {
                            if sb_n == stack_base && y_c0 == c0_n {
                                if let Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: c1_n,
                                    b: m2_n,
                                    cf_in: AbsFlagPub::Const(false),
                                }) = dag.nodes.get(sub_c1_m as usize).copied()
                                {
                                    if m2_n == m_n {
                                        let add_y_m = mk_add(&mut dag, eff_y, m_n);
                                        let add_sub_ym = mk_add(&mut dag, eff_sub, add_y_m);
                                        let add_sub_y = mk_add(&mut dag, eff_sub, eff_y);
                                        let add_suby_m = mk_add(&mut dag, add_sub_y, m_n);
                                        let add_x_m = mk_add(&mut dag, eff_x, m_n);
                                        let add_c1m_m = mk_add(&mut dag, sub_c1_m, m_n);
                                        let add_sb_c1mm = mk_add(&mut dag, stack_base, add_c1m_m);
                                        let add_sb_c1 = mk_add(&mut dag, stack_base, c1_n);

                                        let s5 = push_st(
                                            &mut steps,
                                            ProofRule::RingAddrId { aux_node: None },
                                            Constraint::Eq {
                                                a: add_y_m,
                                                b: c0_n,
                                            },
                                        );
                                        let s6 = push_st(
                                            &mut steps,
                                            ProofRule::EqSym { idx: s5 },
                                            Constraint::Eq {
                                                a: c0_n,
                                                b: add_y_m,
                                            },
                                        );
                                        let s7 = push_st(
                                            &mut steps,
                                            ProofRule::Congruence {
                                                eq1: None,
                                                eq2: Some(s6),
                                                eq3: None,
                                                feq: None,
                                            },
                                            Constraint::Eq {
                                                a: eff_rn,
                                                b: add_sub_ym,
                                            },
                                        );
                                        let s8 = push_st(
                                            &mut steps,
                                            ProofRule::RingAddrId { aux_node: None },
                                            Constraint::Eq {
                                                a: add_suby_m,
                                                b: add_sub_ym,
                                            },
                                        );
                                        let s9 = push_st(
                                            &mut steps,
                                            ProofRule::EqSym { idx: s8 },
                                            Constraint::Eq {
                                                a: add_sub_ym,
                                                b: add_suby_m,
                                            },
                                        );
                                        let s10 = push_st(
                                            &mut steps,
                                            ProofRule::RingAddrId { aux_node: None },
                                            Constraint::Eq {
                                                a: add_sub_y,
                                                b: eff_x,
                                            },
                                        );
                                        let s11 = push_st(
                                            &mut steps,
                                            ProofRule::Congruence {
                                                eq1: Some(s10),
                                                eq2: None,
                                                eq3: None,
                                                feq: None,
                                            },
                                            Constraint::Eq {
                                                a: add_suby_m,
                                                b: add_x_m,
                                            },
                                        );
                                        let s12 = push_st(
                                            &mut steps,
                                            ProofRule::RingAddrId { aux_node: None },
                                            Constraint::Eq {
                                                a: add_x_m,
                                                b: add_sb_c1mm,
                                            },
                                        );
                                        let s13 = push_st(
                                            &mut steps,
                                            ProofRule::RingAddrId { aux_node: None },
                                            Constraint::Eq {
                                                a: add_c1m_m,
                                                b: c1_n,
                                            },
                                        );
                                        let s14 = push_st(
                                            &mut steps,
                                            ProofRule::Congruence {
                                                eq1: None,
                                                eq2: Some(s13),
                                                eq3: None,
                                                feq: None,
                                            },
                                            Constraint::Eq {
                                                a: add_sb_c1mm,
                                                b: add_sb_c1,
                                            },
                                        );
                                        let t1 = if let Some((_, s4)) = eq_rn_eff {
                                            push_st(
                                                &mut steps,
                                                ProofRule::EqTrans { idx1: s4, idx2: s7 },
                                                Constraint::Eq {
                                                    a: rn,
                                                    b: add_sub_ym,
                                                },
                                            )
                                        } else {
                                            s7
                                        };
                                        let t2 = push_st(
                                            &mut steps,
                                            ProofRule::EqTrans { idx1: t1, idx2: s9 },
                                            Constraint::Eq {
                                                a: rn,
                                                b: add_suby_m,
                                            },
                                        );
                                        let t3 = push_st(
                                            &mut steps,
                                            ProofRule::EqTrans {
                                                idx1: t2,
                                                idx2: s11,
                                            },
                                            Constraint::Eq { a: rn, b: add_x_m },
                                        );
                                        let t4 = push_st(
                                            &mut steps,
                                            ProofRule::EqTrans {
                                                idx1: t3,
                                                idx2: s12,
                                            },
                                            Constraint::Eq {
                                                a: rn,
                                                b: add_sb_c1mm,
                                            },
                                        );
                                        let t5 = push_st(
                                            &mut steps,
                                            ProofRule::EqTrans {
                                                idx1: t4,
                                                idx2: s14,
                                            },
                                            Constraint::Eq {
                                                a: rn,
                                                b: add_sb_c1,
                                            },
                                        );
                                        let mut target_n = add_sb_c1;
                                        if let Some(c1_val) = dag.const_of(c1_n) {
                                            let av = dag.addr_offset(stack_base, c1_val);
                                            if (stack_base as usize) < (av as usize)
                                                && (c1_n as usize) < (av as usize)
                                            {
                                                let s15 = push_st(
                                                    &mut steps,
                                                    ProofRule::RingAddrId { aux_node: None },
                                                    Constraint::Eq {
                                                        a: add_sb_c1,
                                                        b: av,
                                                    },
                                                );
                                                push_st(
                                                    &mut steps,
                                                    ProofRule::EqTrans {
                                                        idx1: t5,
                                                        idx2: s15,
                                                    },
                                                    Constraint::Eq { a: rn, b: av },
                                                );
                                                target_n = av;
                                            }
                                        }
                                        ctx = ProofCtx::with_existing_steps(
                                            blk.assumptions.clone(),
                                            steps,
                                        );
                                        if ctx.prove_ule(&mut dag, target_n, end_n).is_some()
                                            && ctx.prove_ule(&mut dag, rn, end_n).is_some()
                                        {
                                            hi_ok = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if !hi_ok {
                return Err(format!(
                    "ensure_m2_rsp_bounds: failed to prove rsp({rn}={:?}) <= stack_end({end_n}={:?}) in `{}` block[{bi}] @ {:#x}",
                    dag.nodes.get(rn as usize),
                    dag.nodes.get(end_n as usize),
                    func.name,
                    blk.entry_core.rip
                ));
            }
        }
        blk.nodes = dag.nodes;
        blk.steps = ctx.steps;
    }
    for bi in 0..func.blocks.len() {
        check_safety_block_exec_mirror(pe, func, bi)?;
    }
    Ok(())
}

/// Mirror of frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_func_stack_ok`: checks that a function's
/// `StackFrame` (`regions[0]`) satisfies the 512 KiB M2 stack bounds (or valid ISR shape)
/// using only `func.func_nodes` and `func.precond_steps`.
pub fn check_safety_func_stack_ok_mirror(
    func: &OwnedFuncCert,
    stack_top: u64,
) -> Result<(), String> {
    if stack_top < STEADY_STATE_STACK_BYTES || func.regions.is_empty() {
        return Err(format!(
            "stack_ok: `{}` missing StackFrame region or invalid stack_top {stack_top:#x}",
            func.name
        ));
    }
    if func.regions[0].kind != RegionKind::StackFrame {
        return Err(format!(
            "stack_ok: `{}` regions[0] is {:?}, expected StackFrame",
            func.name, func.regions[0].kind
        ));
    }
    if func.isr_frame_region.is_some() {
        if func.func_nodes.len() != 8 {
            return Err(format!(
                "stack_ok: ISR `{}` func_nodes len {} != 8",
                func.name,
                func.func_nodes.len()
            ));
        }
        match func.func_nodes[3] {
            SymNode::Const(s) if s <= 8 => return Ok(()),
            other => {
                return Err(format!(
                    "stack_ok: ISR `{}` scratch size node[3]={other:?} invalid (expected Const <= 8)",
                    func.name
                ));
            }
        }
    }

    let non_isr_floor = (stack_top - STEADY_STATE_STACK_BYTES) + 128;
    let nodes = &func.func_nodes;
    let steps = &func.precond_steps;
    let sb = func.regions[0].base_node;
    let sl = func.regions[0].len_node;
    if (sb as usize) >= nodes.len() || (sl as usize) >= nodes.len() {
        return Err(format!(
            "stack_ok: `{}` stack region nodes ({sb}, {sl}) out of range (len={})",
            func.name,
            nodes.len()
        ));
    }

    // Part A: `non_isr_floor <= sb`
    let mut lo_ok = matches!(nodes[sb as usize], SymNode::Const(sb_c) if non_isr_floor <= sb_c);
    if !lo_ok {
        lo_ok = steps.iter().any(|st| {
            matches!(
                st.out,
                Constraint::Ule { a, b }
                    if b == sb
                        && matches!(nodes.get(a as usize), Some(&SymNode::Const(ca)) if non_isr_floor <= ca)
            )
        });
    }
    if !lo_ok {
        return Err(format!(
            "stack_ok: `{}` missing lower bound `non_isr_floor({non_isr_floor:#x}) <= sb({sb}={:?})` in precond_steps",
            func.name, nodes[sb as usize]
        ));
    }

    // Part B1: both `sb` and `sl` are constants.
    if let (SymNode::Const(sb_c), SymNode::Const(sl_c)) = (nodes[sb as usize], nodes[sl as usize]) {
        if (sb_c as u128) + (sl_c as u128) <= (stack_top as u128) {
            return Ok(());
        }
    }

    // Part B2: `sl == Const(sl_c)` and `steps` proves `Ule(sb, Const(cb <= stack_top - sl_c))`.
    if let SymNode::Const(sl_c) = nodes[sl as usize] {
        if sl_c <= stack_top {
            let max_sb = stack_top - sl_c;
            let hi_ok = steps.iter().any(|st| {
                matches!(
                    st.out,
                    Constraint::Ule { a, b }
                        if a == sb
                            && matches!(nodes.get(b as usize), Some(&SymNode::Const(cb)) if cb <= max_sb)
                )
            });
            if hi_ok {
                return Ok(());
            }
        }
    }

    // Part B3: `steps` proves `Ule(end_n, Const(ct <= stack_top))` and `Ule(sb, end_n)`.
    let b3_ok = steps.iter().any(|st| {
        let Constraint::Ule { a: end_n, b: top_n } = st.out else {
            return false;
        };
        let Some(&SymNode::Const(ct)) = nodes.get(top_n as usize) else {
            return false;
        };
        if ct > stack_top
            || !steps
                .iter()
                .any(|s2| s2.out == Constraint::Ule { a: sb, b: end_n })
        {
            return false;
        }
        match nodes.get(end_n as usize) {
            Some(&SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: xa,
                b: xb,
                cf_in: AbsFlagPub::Const(false),
            }) => (xa == sb && xb == sl) || (xa == sl && xb == sb),
            Some(&SymNode::AddrVal {
                base: Some(b0),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) => b0 == sb && matches!(nodes[sl as usize], SymNode::Const(sl_c) if disp == sl_c),
            _ => false,
        }
    });
    if b3_ok {
        return Ok(());
    }

    Err(format!(
        "stack_ok: `{}` missing upper bound `sb({sb}={:?}) + sl({sl}={:?}) <= stack_top({stack_top:#x})` in precond_steps",
        func.name, nodes[sb as usize], nodes[sl as usize]
    ))
}

/// Ensure a non-ISR function's `precond_steps` materializes any `Premise` stack-bound steps
/// required by frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_func_stack_ok`, then verify the mirror check.
pub fn ensure_safety_func_stack_steps(
    func: &mut OwnedFuncCert,
    stack_top: u64,
) -> Result<(), String> {
    if check_safety_func_stack_ok_mirror(func, stack_top).is_ok() {
        return Ok(());
    }
    if func.isr_frame_region.is_none() && !func.regions.is_empty() {
        let non_isr_floor = stack_top
            .saturating_sub(STEADY_STATE_STACK_BYTES)
            .saturating_add(128);
        let sb = func.regions[0].base_node;
        let sl = func.regions[0].len_node;
        let max_sb_opt = match func.func_nodes.get(sl as usize) {
            Some(&SymNode::Const(sl_c)) if sl_c <= stack_top => Some(stack_top - sl_c),
            _ => None,
        };
        let mut to_add: Vec<VerifiedStep> = Vec::new();
        for (pi, c) in func.preconditions.iter().enumerate() {
            if func.precond_steps.iter().any(|st| st.out == *c) {
                continue;
            }
            let relevant = match *c {
                Constraint::Ule { a, b } => {
                    (b == sb
                        && matches!(func.func_nodes.get(a as usize), Some(&SymNode::Const(ca)) if ca >= non_isr_floor))
                        || (a == sb
                            && max_sb_opt.is_some_and(|msb| {
                                matches!(func.func_nodes.get(b as usize), Some(&SymNode::Const(cb)) if cb <= msb)
                            }))
                        || (a == sb)
                        || matches!(func.func_nodes.get(b as usize), Some(&SymNode::Const(ct)) if ct <= stack_top)
                }
                _ => false,
            };
            if relevant {
                to_add.push(VerifiedStep {
                    rule: ProofRule::Premise { idx: pi as u16 },
                    out: *c,
                });
            }
        }
        func.precond_steps.extend(to_add);
    }
    check_safety_func_stack_ok_mirror(func, stack_top)
}

/// Exact diagnostic mirror of frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_block_exec`: checks entry/post-inst
/// RSP bounds, `MAX_BLOCK_NODES`, `check_proof_steps`, instruction replay, and `Hlt` decoding.
pub fn check_safety_block_exec_mirror(
    pe: &PeSections,
    func: &OwnedFuncCert,
    bi: usize,
) -> Result<(), String> {
    let blk = &func.blocks[bi];
    if func.regions.is_empty() || blk.entry_overrides.len() > MAX_OVERRIDES {
        return Err(format!(
            "check_m2_block_exec: `{}` block[{bi}] @ {:#x} empty regions or entry_overrides len {} > {}",
            func.name,
            blk.entry_core.rip,
            blk.entry_overrides.len(),
            MAX_OVERRIDES
        ));
    }
    if blk.nodes.len() > MAX_BLOCK_NODES {
        return Err(format!(
            "check_m2_block_exec: `{}` block[{bi}] @ {:#x} nodes len {} > MAX_BLOCK_NODES ({})",
            func.name,
            blk.entry_core.rip,
            blk.nodes.len(),
            MAX_BLOCK_NODES
        ));
    }
    if !check_proof_steps(&blk.nodes, blk.num_vars, &blk.assumptions, &blk.steps) {
        return Err(format!(
            "check_m2_block_exec: `{}` block[{bi}] @ {:#x} check_proof_steps failed",
            func.name, blk.entry_core.rip
        ));
    }
    let stack_base = func.regions[0].base_node;
    let stack_len = func.regions[0].len_node;
    if (stack_base as usize) >= blk.nodes.len() || (stack_len as usize) >= blk.nodes.len() {
        return Err(format!(
            "check_m2_block_exec: `{}` block[{bi}] @ {:#x} stack nodes ({stack_base}, {stack_len}) out of range ({})",
            func.name,
            blk.entry_core.rip,
            blk.nodes.len()
        ));
    }
    let mut core = blk.entry_core;
    let mut ov_buf = [TrackedMemByte {
        region_idx: 0,
        off: 0,
        val: AbsByte::Secret,
    }; MAX_OVERRIDES];
    let mut ov_len = blk.entry_overrides.len();
    ov_buf[..ov_len].copy_from_slice(&blk.entry_overrides);
    let mut cur_var = blk.num_entry_vars;
    let mut ymm_opt = func.uses_simd.then(|| func.block_entry_ymms[bi]);

    match rsp_already_checked_in_stack(&blk.nodes, &blk.steps, stack_base, stack_len, &core.regs) {
        Ok(None) => {}
        Ok(Some(rn)) => {
            return Err(format!(
                "check_m2_block_exec: `{}` block[{bi}] @ {:#x} entry RSP node {rn}={:?} lacks stack bounds (sb={stack_base}={:?}, sl={stack_len}={:?})",
                func.name,
                blk.entry_core.rip,
                blk.nodes.get(rn as usize),
                blk.nodes.get(stack_base as usize),
                blk.nodes.get(stack_len as usize),
            ));
        }
        Err(e) => {
            return Err(format!(
                "check_m2_block_exec: `{}` block[{bi}] @ {:#x} entry RSP failed: {e}",
                func.name, blk.entry_core.rip
            ));
        }
    }

    let bctx = StepBlockCtx {
        num_entry_vars: blk.num_entry_vars,
        fresh_vars: &blk.fresh_vars,
        region_invs: &func.region_invs,
    };
    for (idx, hint) in blk.inst_hints.iter().enumerate() {
        let (inst, inst_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
        if let Some(prom) = hint.st_promote {
            replay_apply_st_promote(&mut core, &mut cur_var, prom);
        }
        let pre_rip = core.rip;
        let mut bound_load: Option<FreshLoadBind> = None;
        let is_st_hw_rng = matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. })
            && hint.res_hi_node.is_some();
        let ok = if let Some(ymm) = ymm_opt.as_mut() {
            if let X86Inst::Simd(si) = inst {
                uws_x86_ct::symbolic::simd::step_sym_simd_inst(
                    &blk.nodes,
                    blk.num_vars,
                    &func.regions,
                    &blk.steps,
                    pe.rdata_base,
                    &pe.rdata,
                    &mut core,
                    ymm,
                    &mut ov_buf,
                    &mut ov_len,
                    bctx,
                    &mut cur_var,
                    si,
                    inst_len as u64,
                    hint,
                )
            } else {
                step_sym_inst(
                    &blk.nodes,
                    blk.num_vars,
                    &func.regions,
                    &blk.steps,
                    pe.rdata_base,
                    &pe.rdata,
                    &mut core,
                    &mut ov_buf,
                    &mut ov_len,
                    bctx,
                    &mut cur_var,
                    &mut bound_load,
                    inst,
                    inst_len as u64,
                    hint,
                )
            }
        } else if is_st_hw_rng {
            step_sym_hw_rng_single_trace(
                &blk.nodes,
                blk.num_vars,
                &func.regions,
                &blk.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &ov_buf,
                ov_len,
                bctx,
                &mut cur_var,
                inst,
                inst_len as u64,
                hint,
            )
        } else if is_ext_nonterm_inst(inst) {
            step_sym_ext_inst(
                &blk.nodes,
                blk.num_vars,
                &func.regions,
                &blk.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &ov_buf,
                ov_len,
                bctx,
                &mut cur_var,
                inst,
                inst_len as u64,
                hint,
            )
        } else {
            step_sym_inst(
                &blk.nodes,
                blk.num_vars,
                &func.regions,
                &blk.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &mut ov_buf,
                &mut ov_len,
                bctx,
                &mut cur_var,
                &mut bound_load,
                inst,
                inst_len as u64,
                hint,
            )
        };
        if !ok || core.rip != pre_rip.wrapping_add(inst_len as u64) {
            return Err(format!(
                "check_m2_block_exec: `{}` block[{bi}] inst[{idx}] @ {pre_rip:#x} ({inst:?}) replay failed",
                func.name
            ));
        }
        match rsp_already_checked_in_stack(
            &blk.nodes, &blk.steps, stack_base, stack_len, &core.regs,
        ) {
            Ok(None) => {}
            Ok(Some(rn)) => {
                return Err(format!(
                    "check_m2_block_exec: `{}` block[{bi}] inst[{idx}] @ {pre_rip:#x} ({inst:?}) post-inst RSP node {rn}={:?} lacks stack bounds (sb={stack_base}={:?}, sl={stack_len}={:?})",
                    func.name,
                    blk.nodes.get(rn as usize),
                    blk.nodes.get(stack_base as usize),
                    blk.nodes.get(stack_len as usize),
                ));
            }
            Err(e) => {
                return Err(format!(
                    "check_m2_block_exec: `{}` block[{bi}] inst[{idx}] @ {pre_rip:#x} ({inst:?}) post-inst RSP failed: {e}",
                    func.name
                ));
            }
        }
    }
    let (term_inst, _) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
    if matches!(blk.term, OwnedTermCert::Hlt(_)) && !matches!(term_inst, X86Inst::Hlt) {
        return Err(format!(
            "check_m2_block_exec: `{}` block[{bi}] @ {:#x} Hlt terminator decoded as {term_inst:?}",
            func.name, core.rip
        ));
    }
    Ok(())
}
