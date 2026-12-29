//! Rule B5 strided `rep movs*` public-range copy witness synthesis.

use super::secrecy_pub_ranges::make_ule_step;
use uws_ct_dag::dag::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::cert::{M3RepStridedCopyCert, PubMemRange};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlagPub, MemRegionSpec, RegionDefault, RegionValInv, SymNode, TrackedMemByte,
    check_secret_ranges_wf, region_is_writable_exec, region_uses_overrides_exec,
};
use uws_x86_ct::symbolic::step::{MemAccessCert, MemStrideSlotCert, check_stride_slot_at_off_node};

fn collect_add_terms_w64(
    dag: &SymDag,
    node: u16,
    terms: &mut Vec<u16>,
    disp_sum: &mut u64,
    depth: u8,
) {
    if depth == 0 {
        terms.push(node);
        return;
    }
    match dag.nodes.get(node as usize).copied() {
        Some(SymNode::Const(c)) => {
            *disp_sum = disp_sum.wrapping_add(c);
        }
        Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
        }) => {
            collect_add_terms_w64(dag, a, terms, disp_sum, depth - 1);
            collect_add_terms_w64(dag, b, terms, disp_sum, depth - 1);
        }
        Some(SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask: u64::MAX,
        }) => {
            *disp_sum = disp_sum.wrapping_add(disp);
            if let Some(b) = base {
                collect_add_terms_w64(dag, b, terms, disp_sum, depth - 1);
            }
            if let Some(ix) = index {
                if scale == 1 {
                    collect_add_terms_w64(dag, ix, terms, disp_sum, depth - 1);
                } else {
                    terms.push(node);
                }
            }
        }
        _ => terms.push(node),
    }
}

fn build_sum_from_terms(dag: &mut SymDag, terms: &[u16], disp: u64) -> u16 {
    let mut acc: Option<u16> = if disp != 0 || terms.is_empty() {
        Some(dag.const_u64(disp))
    } else {
        None
    };
    for &t in terms {
        acc = Some(match acc {
            None => t,
            Some(prev) => dag.alu_val_cf(Width::W64, AluOp::Add, prev, t, AbsFlagPub::Const(false)),
        });
    }
    acc.unwrap_or_else(|| dag.const_u64(0))
}

fn check_local_strided_copy_coverage(
    dag: &SymDag,
    cur_prs: &[PubMemRange],
    src_ridx: u8,
    win_lo: u32,
    win_hi: u32,
    src_win_lo: u64,
    num_ranges: u8,
    ranges: uws_x86_ct::symbolic::domain::SecRangeTable,
) -> bool {
    if win_lo >= win_hi || src_win_lo > u64::MAX - ((win_hi - win_lo) as u64) {
        return false;
    }
    let rngs = [
        ranges.r0, ranges.r1, ranges.r2, ranges.r3, ranges.r4, ranges.r5, ranges.r6, ranges.r7,
    ];
    let n_rngs = (num_ranges as usize).min(8);
    let mut cur = win_lo;
    while cur < win_hi {
        let mut next = cur;
        for sr in &rngs[..n_rngs] {
            if sr.start <= cur && cur < sr.end {
                next = next.max(sr.end.min(win_hi));
            }
        }
        let src_cur = src_win_lo + ((cur - win_lo) as u64);
        for pr in cur_prs {
            if pr.region_idx != src_ridx {
                continue;
            }
            if let (Some(po), Some(pl)) = (dag.const_of(pr.off_node), dag.const_of(pr.len_node)) {
                if let Some(pe) = po.checked_add(pl) {
                    if po <= src_cur && src_cur < pe {
                        let cover = (pe - src_cur).min((win_hi - cur) as u64) as u32;
                        next = next.max(cur + cover);
                    }
                }
            }
        }
        if next <= cur {
            return false;
        }
        cur = next;
    }
    true
}

/// Rule B5 synthesis for `RepMovs` into a writable non-DMA non-sink `StridedSecretRanges` region
/// copying a sub-slot window `[win_lo, win_hi)` from a distinct non-DMA override region `src_mc`
/// whose non-secret offsets are covered by constant `cur_prs`.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_synthesize_rep_strided_copy(
    dag: &mut SymDag,
    body_ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    cur_ovs: &[TrackedMemByte],
    cur_prs: &[PubMemRange],
    width: Width,
    dst_mc: &MemAccessCert,
    src_mc: &MemAccessCert,
    rcx_node: u16,
    zero_node: u16,
) -> Option<(M3RepStridedCopyCert, u64, u64)> {
    let dst_ridx = dst_mc.region_idx;
    let src_ridx = src_mc.region_idx;
    if dst_ridx == src_ridx || cur_prs.is_empty() {
        return None;
    }
    let dst_reg = *regions.get(dst_ridx as usize)?;
    let src_reg = *regions.get(src_ridx as usize)?;
    if !region_is_writable_exec(dst_reg.kind) || dst_reg.is_dma || dst_reg.is_sink {
        return None;
    }
    if src_reg.is_dma || !region_uses_overrides_exec(src_reg.kind) {
        return None;
    }
    let RegionDefault::StridedSecretRanges {
        stride,
        num_ranges,
        ranges,
    } = dst_reg.default_class
    else {
        return None;
    };
    if stride == 0 || num_ranges > 8 || !check_secret_ranges_wf(stride, num_ranges, ranges) {
        return None;
    }
    if cur_ovs.iter().any(|ov| {
        matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
            && (ov.region_idx == src_ridx
                || cur_prs.iter().any(|pr| pr.region_idx == ov.region_idx))
    }) {
        return None;
    }
    if !cur_prs.iter().any(|pr| {
        pr.region_idx == src_ridx
            && dag.const_of(pr.off_node).is_some()
            && dag.const_of(pr.len_node).is_some_and(|l| l > 0)
    }) {
        return None;
    }
    let wb_u64 = width.byte_len() as u64;
    if wb_u64 > (stride as u64) {
        return None;
    }

    let saved_s = body_ctx.steps.len();
    let saved_n = dag.nodes.len();

    // If `rcx_node == Sub(n_bnd, v_i)`, derive `Ult(v_i, n_bnd)` from `Ne(rcx_node, 0)`.
    if let Some(SymNode::AluVal {
        bin_op: AluOp::Sub,
        w: Width::W64,
        a: n_bnd,
        b: v_i,
        cf_in: AbsFlagPub::Const(false),
    }) = dag.nodes.get(rcx_node as usize).copied()
    {
        let _ = body_ctx.prove_ult(dag, v_i, n_bnd);
    }

    let stride64 = stride as u64;
    let src_const_len = dag.const_of(src_reg.len_node);

    // Build candidate `(start_off, slot_cert, slot_base_node, rel_off_node, rel_disp_lb)`.
    enum DecompKind {
        Const {
            start_off: u32,
            rel_c: u64,
            rel_off_node: u16,
            slot_base_node: u16,
        },
        StaticSlot {
            start_off: u32,
            slot_base_node: u16,
            rel_off_node: u16,
            dst_off_add_node: u16,
            dst_off_no_ovf_step: Option<u16>,
            dst_off_eq_step: Option<u16>,
            rel_lb_cand: u64,
            rel_ub_cand: Option<u64>,
        },
        DynSlot {
            start_off: u32,
            slot_cert: MemStrideSlotCert,
            slot_base_node: u16,
            rel_off_node: u16,
            dst_off_add_node: u16,
            dst_off_no_ovf_step: Option<u16>,
            dst_off_eq_step: Option<u16>,
            rel_lb_cand: u64,
            rel_ub_cand: Option<u64>,
        },
    }

    let decomp: DecompKind = if let Some(c_dst) = dst_mc.const_off {
        let start_off_u64 = ((c_dst as u64) / stride64) * stride64;
        let rel_c = (c_dst as u64) - start_off_u64;
        if rel_c + wb_u64 > stride64 {
            body_ctx.rollback_to(dag, saved_s, saved_n);
            return None;
        }
        let start_off = u32::try_from(start_off_u64).ok()?;
        let slot_base_node = dag.const_u64(start_off_u64);
        let rel_off_node = dag.const_u64(rel_c);
        DecompKind::Const {
            start_off,
            rel_c,
            rel_off_node,
            slot_base_node,
        }
    } else {
        let off_n = dst_mc.off_node;
        let mut chosen: Option<DecompKind> = None;

        // First check if `[lb_d, ub_d]` fits in a single static slot `[start_off, start_off + stride)`.
        let mut lb_cand = body_ctx.proven_const_lb_of(dag, off_n);
        if lb_cand.is_none() {
            let mut ts = Vec::new();
            let mut dc = 0u64;
            collect_add_terms_w64(dag, off_n, &mut ts, &mut dc, 6);
            if dc < (1u64 << 32) {
                lb_cand = Some(dc);
            }
        }
        let ub_cand = body_ctx.tight_const_max_of(dag, off_n);
        let single_slot_start: Option<u32> = if dag
            .const_of(dst_reg.len_node)
            .is_some_and(|dl| dl <= stride64)
        {
            Some(0)
        } else if let (Some(lb), Some(ub)) = (lb_cand, ub_cand) {
            if let Some(end_max) = ub.checked_add(wb_u64) {
                if end_max > 0 && (lb / stride64) == ((end_max - 1) / stride64) {
                    u32::try_from((lb / stride64) * stride64).ok()
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };

        if let Some(start_off) = single_slot_start {
            if let Some(rel_lb) = lb_cand.filter(|&lb| lb >= (start_off as u64)) {
                let s_n = dag.const_u64(start_off as u64);
                let rel_off_node = if start_off == 0 {
                    off_n
                } else {
                    let mut ts = Vec::new();
                    let mut dc = 0u64;
                    collect_add_terms_w64(dag, off_n, &mut ts, &mut dc, 6);
                    if dc >= (start_off as u64) && dc < (start_off as u64) + stride64 {
                        build_sum_from_terms(dag, &ts, dc - (start_off as u64))
                    } else {
                        dag.alu_val(Width::W64, AluOp::Sub, off_n, s_n)
                    }
                };
                if let Some((dst_off_add_node, dst_off_no_ovf_step, dst_off_eq_step)) =
                    if start_off == 0 {
                        Some((zero_node, None, None))
                    } else {
                        let sum_n = dag.alu_val_cf(
                            Width::W64,
                            AluOp::Add,
                            s_n,
                            rel_off_node,
                            AbsFlagPub::Const(false),
                        );
                        body_ctx
                            .prove_no_overflow_add(dag, s_n, rel_off_node)
                            .and_then(|novf| {
                                let eq_s = if off_n == sum_n {
                                    None
                                } else {
                                    Some(body_ctx.prove_eq(dag, off_n, sum_n)?)
                                };
                                Some((sum_n, Some(novf), eq_s))
                            })
                    }
                {
                    let rel_ub_cand = ub_cand
                        .filter(|&ub| ub >= (start_off as u64))
                        .map(|ub| ub - (start_off as u64));
                    chosen = Some(DecompKind::StaticSlot {
                        start_off,
                        slot_base_node: s_n,
                        rel_off_node,
                        dst_off_add_node,
                        dst_off_no_ovf_step,
                        dst_off_eq_step,
                        rel_lb_cand: rel_lb - (start_off as u64),
                        rel_ub_cand,
                    });
                }
            }
        }

        // Otherwise decompose `off_n` into `(slot_base_node, MemStrideSlotCert{start_off:0, field_off:0}, rel_off_node)`.
        if chosen.is_none() && stride > 1 {
            let mut ts = Vec::new();
            let mut dc = 0u64;
            collect_add_terms_w64(dag, off_n, &mut ts, &mut dc, 6);
            for (ti, &term) in ts.iter().enumerate() {
                let Some(ss_raw) = body_ctx.try_infer_mem_stride_slot(dag, dst_reg, term, 0) else {
                    continue;
                };
                if ss_raw.stride != stride || ss_raw.start_off != 0 || ss_raw.field_off != 0 {
                    continue;
                }
                let start_off_u64 = (dc / stride64) * stride64;
                let Ok(start_off) = u32::try_from(start_off_u64) else {
                    continue;
                };
                let rel_disp = dc - start_off_u64;
                let rem_terms: Vec<u16> = ts
                    .iter()
                    .enumerate()
                    .filter_map(|(j, &t)| (j != ti).then_some(t))
                    .collect();
                let rel_off_node = build_sum_from_terms(dag, &rem_terms, rel_disp);
                let slot_base_node = if start_off == 0 {
                    term
                } else {
                    let s_n = dag.const_u64(start_off_u64);
                    dag.alu_val_cf(Width::W64, AluOp::Add, term, s_n, AbsFlagPub::Const(false))
                };
                let ss = MemStrideSlotCert {
                    start_off,
                    stride,
                    field_off: 0,
                    max_count: ss_raw.max_count,
                    idx_node: ss_raw.idx_node,
                    idx_bound_step: ss_raw.idx_bound_step,
                    mul_node: ss_raw.mul_node,
                    mul_eq_step: ss_raw.mul_eq_step,
                };
                if !check_stride_slot_at_off_node(
                    &dag.nodes,
                    dag.num_vars,
                    &body_ctx.steps,
                    slot_base_node,
                    0,
                    ss,
                ) {
                    continue;
                }
                let dst_off_add_node = dag.alu_val_cf(
                    Width::W64,
                    AluOp::Add,
                    slot_base_node,
                    rel_off_node,
                    AbsFlagPub::Const(false),
                );
                let Some(novf) = body_ctx.prove_no_overflow_add(dag, slot_base_node, rel_off_node)
                else {
                    continue;
                };
                let eq_s = if off_n == dst_off_add_node {
                    None
                } else {
                    let Some(eq) = body_ctx.prove_eq(dag, off_n, dst_off_add_node) else {
                        continue;
                    };
                    Some(eq)
                };
                chosen = Some(DecompKind::DynSlot {
                    start_off,
                    slot_cert: ss,
                    slot_base_node,
                    rel_off_node,
                    dst_off_add_node,
                    dst_off_no_ovf_step: Some(novf),
                    dst_off_eq_step: eq_s,
                    rel_lb_cand: body_ctx
                        .proven_const_lb_of(dag, rel_off_node)
                        .unwrap_or(rel_disp),
                    rel_ub_cand: body_ctx.tight_const_max_of(dag, rel_off_node),
                });
                break;
            }
        }

        match chosen {
            Some(c) => c,
            None => {
                body_ctx.rollback_to(dag, saved_s, saved_n);
                return None;
            }
        }
    };

    let (
        start_off,
        slot_cert,
        slot_base_node,
        rel_off_node,
        dst_off_add_node,
        dst_off_no_ovf_step,
        dst_off_eq_step,
        rel_lb_cand,
        rel_ub_cand,
    ) = match decomp {
        DecompKind::Const {
            start_off,
            rel_c,
            rel_off_node,
            slot_base_node,
        } => {
            let (dst_off_add_node, dst_off_no_ovf_step) = if start_off == 0 {
                (zero_node, None)
            } else {
                (dag.const_u64((start_off as u64) + rel_c), None)
            };
            (
                start_off,
                None,
                slot_base_node,
                rel_off_node,
                dst_off_add_node,
                dst_off_no_ovf_step,
                None,
                rel_c,
                Some(rel_c),
            )
        }
        DecompKind::StaticSlot {
            start_off,
            slot_base_node,
            rel_off_node,
            dst_off_add_node,
            dst_off_no_ovf_step,
            dst_off_eq_step,
            rel_lb_cand,
            rel_ub_cand,
        } => (
            start_off,
            None,
            slot_base_node,
            rel_off_node,
            dst_off_add_node,
            dst_off_no_ovf_step,
            dst_off_eq_step,
            rel_lb_cand,
            rel_ub_cand,
        ),
        DecompKind::DynSlot {
            start_off,
            slot_cert,
            slot_base_node,
            rel_off_node,
            dst_off_add_node,
            dst_off_no_ovf_step,
            dst_off_eq_step,
            rel_lb_cand,
            rel_ub_cand,
        } => (
            start_off,
            Some(slot_cert),
            slot_base_node,
            rel_off_node,
            dst_off_add_node,
            dst_off_no_ovf_step,
            dst_off_eq_step,
            rel_lb_cand,
            rel_ub_cand,
        ),
    };

    let (wipe_lo, wipe_hi): (u64, u64) = match slot_cert {
        Some(ss) => (
            start_off as u64,
            (start_off as u64) + (ss.max_count as u64) * (ss.stride as u64),
        ),
        None => {
            // Checked after `win_lo`/`win_hi` are selected.
            (0, 0)
        }
    };

    // Determine `win_lo` and verify `win_lo <= rel_off_node`.
    let win_lo = u32::try_from(rel_lb_cand).ok()?;
    if (win_lo as u64) + wb_u64 > stride64 {
        body_ctx.rollback_to(dag, saved_s, saved_n);
        return None;
    }
    let win_lo_const_node = dag.const_u64(win_lo as u64);
    let Some(rel_lo_ule_step) = make_ule_step(dag, body_ctx, win_lo_const_node, rel_off_node)
    else {
        body_ctx.rollback_to(dag, saved_s, saved_n);
        return None;
    };

    // Determine `rel_end_node = rel_off_node + wb_u64`.
    let (rel_end_node, rel_end_no_ovf_step) = if let Some(c_rel) = dag.const_of(rel_off_node) {
        if c_rel > u64::MAX - wb_u64 {
            body_ctx.rollback_to(dag, saved_s, saved_n);
            return None;
        }
        (dag.const_u64(c_rel + wb_u64), None)
    } else {
        let wb_n = dag.const_u64(wb_u64);
        let end_n = dag.alu_val_cf(
            Width::W64,
            AluOp::Add,
            rel_off_node,
            wb_n,
            AbsFlagPub::Const(false),
        );
        let Some(novf) = body_ctx.prove_no_overflow_add(dag, rel_off_node, wb_n) else {
            body_ctx.rollback_to(dag, saved_s, saved_n);
            return None;
        };
        (end_n, Some(novf))
    };

    // Compute signed constant alignment offset `src_off - rel_off`.
    let delta_signed: i128 = if let Some(c_src) = src_mc.const_off {
        let rel_c_opt = dag
            .const_of(rel_off_node)
            .or_else(|| rel_ub_cand.filter(|&ub| ub == rel_lb_cand));
        let Some(rel_c) = rel_c_opt else {
            body_ctx.rollback_to(dag, saved_s, saved_n);
            return None;
        };
        (c_src as i128) - (rel_c as i128)
    } else {
        let mut r_terms = Vec::new();
        let mut r_disp = 0u64;
        collect_add_terms_w64(dag, rel_off_node, &mut r_terms, &mut r_disp, 6);
        let mut s_terms = Vec::new();
        let mut s_disp = 0u64;
        collect_add_terms_w64(dag, src_mc.off_node, &mut s_terms, &mut s_disp, 6);
        // Common terms must align `src_off - rel_off` to a small constant difference.
        (s_disp as i64 as i128) - (r_disp as i64 as i128)
    };
    let src_win_lo_i128 = (win_lo as i128) + delta_signed;
    if src_win_lo_i128 < 0 || src_win_lo_i128 > (u64::MAX as i128) {
        body_ctx.rollback_to(dag, saved_s, saved_n);
        return None;
    }
    let src_win_lo = src_win_lo_i128 as u64;

    // Collect candidate `win_hi` bounds, smallest first.
    let mut hi_cands: Vec<u32> = Vec::new();
    let mut push_hi_cand = |hi: u64| {
        if hi >= (win_lo as u64) + wb_u64 && hi <= stride64 {
            if let Ok(h32) = u32::try_from(hi) {
                if !hi_cands.contains(&h32) {
                    hi_cands.push(h32);
                }
            }
        }
    };
    if let Some(c_end) = dag.const_of(rel_end_node) {
        push_hi_cand(c_end);
    }
    if let Some(ub) = body_ctx.tight_const_max_of(dag, rel_end_node) {
        push_hi_cand(ub);
    }
    if let Some(ub) = rel_ub_cand {
        push_hi_cand(ub.saturating_add(wb_u64));
    }
    if let Some(sl) = src_const_len {
        if sl >= src_win_lo {
            push_hi_cand((win_lo as u64).saturating_add(sl - src_win_lo));
        }
    }
    for pr in cur_prs {
        if pr.region_idx != src_ridx {
            continue;
        }
        if let (Some(po), Some(pl)) = (dag.const_of(pr.off_node), dag.const_of(pr.len_node)) {
            if let Some(pe) = po.checked_add(pl) {
                if pe > src_win_lo {
                    push_hi_cand((win_lo as u64).saturating_add(pe - src_win_lo));
                }
            }
        }
    }
    push_hi_cand(stride64);
    hi_cands.sort_unstable();

    let mut win_hi_chosen: Option<(u32, u16, Option<u16>)> = None;
    for hi in hi_cands {
        if src_win_lo > u64::MAX - ((hi - win_lo) as u64) {
            continue;
        }
        if !check_local_strided_copy_coverage(
            dag, cur_prs, src_ridx, win_lo, hi, src_win_lo, num_ranges, ranges,
        ) {
            continue;
        }
        let eff_wipe_lo = if slot_cert.is_some() {
            wipe_lo
        } else {
            (start_off as u64) + (win_lo as u64)
        };
        let eff_wipe_hi = if slot_cert.is_some() {
            wipe_hi
        } else {
            (start_off as u64) + (hi as u64)
        };
        let invs_ok = region_invs.iter().all(|inv| {
            inv.region_idx != dst_ridx
                || eff_wipe_hi <= (inv.start_off as u64)
                || (inv.end_off as u64) <= eff_wipe_lo
        });
        if !invs_ok {
            continue;
        }
        let s_try = body_ctx.steps.len();
        let n_try = dag.nodes.len();
        let hi_cn = dag.const_u64(hi as u64);
        if let Some(rel_hi_ule_step) = make_ule_step(dag, body_ctx, rel_end_node, hi_cn) {
            win_hi_chosen = Some((hi, hi_cn, rel_hi_ule_step));
            break;
        }
        body_ctx.rollback_to(dag, s_try, n_try);
    }

    let Some((win_hi, win_hi_const_node, rel_hi_ule_step)) = win_hi_chosen else {
        body_ctx.rollback_to(dag, saved_s, saved_n);
        return None;
    };

    // Synthesize `src_align` proof steps matching `m3_term.rs:9175-9225`.
    let win_lo_u64 = win_lo as u64;
    let src_align_res: Option<(u16, u16, Option<u16>, Option<u16>)> = if src_win_lo == win_lo_u64 {
        let eq_opt = match src_mc.const_off {
            Some(c_src) => {
                if dag.const_of(rel_off_node) == Some(c_src as u64) {
                    Some(None)
                } else {
                    let cn = dag.const_u64(c_src as u64);
                    body_ctx.prove_eq(dag, rel_off_node, cn).map(Some)
                }
            }
            None => {
                if src_mc.off_node == rel_off_node {
                    Some(None)
                } else {
                    body_ctx
                        .prove_eq(dag, src_mc.off_node, rel_off_node)
                        .map(Some)
                }
            }
        };
        eq_opt.map(|eq_s| (zero_node, zero_node, None, eq_s))
    } else if src_win_lo > win_lo_u64 {
        let delta = src_win_lo - win_lo_u64;
        let d_cn = dag.const_u64(delta);
        let sum_opt = if let Some(c_rel) = dag.const_of(rel_off_node) {
            c_rel.checked_add(delta).map(|s| (dag.const_u64(s), None))
        } else {
            let sum_n = dag.alu_val_cf(
                Width::W64,
                AluOp::Add,
                rel_off_node,
                d_cn,
                AbsFlagPub::Const(false),
            );
            body_ctx
                .prove_no_overflow_add(dag, rel_off_node, d_cn)
                .map(|novf| (sum_n, Some(novf)))
        };
        sum_opt.and_then(|(sum_n, novf)| {
            let eq_opt = match src_mc.const_off {
                Some(c_src) => {
                    if dag.const_of(sum_n) == Some(c_src as u64) {
                        Some(None)
                    } else {
                        let cn = dag.const_u64(c_src as u64);
                        body_ctx.prove_eq(dag, sum_n, cn).map(Some)
                    }
                }
                None => {
                    if src_mc.off_node == sum_n {
                        Some(None)
                    } else {
                        body_ctx.prove_eq(dag, src_mc.off_node, sum_n).map(Some)
                    }
                }
            };
            eq_opt.map(|eq_s| (d_cn, sum_n, novf, eq_s))
        })
    } else {
        let delta = win_lo_u64 - src_win_lo;
        let d_cn = dag.const_u64(delta);
        match src_mc.const_off {
            Some(c_src) => (c_src as u64).checked_add(delta).and_then(|want| {
                let eq_opt = if dag.const_of(rel_off_node) == Some(want) {
                    Some(None)
                } else {
                    let wn = dag.const_u64(want);
                    body_ctx.prove_eq(dag, rel_off_node, wn).map(Some)
                };
                eq_opt.map(|eq_s| (d_cn, zero_node, None, eq_s))
            }),
            None => {
                let sum_opt = if let Some(c_src) = dag.const_of(src_mc.off_node) {
                    c_src.checked_add(delta).map(|s| (dag.const_u64(s), None))
                } else {
                    let sum_n = dag.alu_val_cf(
                        Width::W64,
                        AluOp::Add,
                        src_mc.off_node,
                        d_cn,
                        AbsFlagPub::Const(false),
                    );
                    body_ctx
                        .prove_no_overflow_add(dag, src_mc.off_node, d_cn)
                        .map(|novf| (sum_n, Some(novf)))
                };
                sum_opt.and_then(|(sum_n, novf)| {
                    let eq_opt = if sum_n == rel_off_node {
                        Some(None)
                    } else {
                        body_ctx.prove_eq(dag, sum_n, rel_off_node).map(Some)
                    };
                    eq_opt.map(|eq_s| (d_cn, sum_n, novf, eq_s))
                })
            }
        }
    };

    let Some((src_delta_const_node, src_align_add_node, src_align_no_ovf_step, src_align_eq_step)) =
        src_align_res
    else {
        body_ctx.rollback_to(dag, saved_s, saved_n);
        return None;
    };

    let (eff_wipe_lo, eff_wipe_hi) = if slot_cert.is_some() {
        (wipe_lo, wipe_hi)
    } else {
        (
            (start_off as u64) + (win_lo as u64),
            (start_off as u64) + (win_hi as u64),
        )
    };

    Some((
        M3RepStridedCopyCert {
            start_off,
            slot_cert,
            slot_base_node,
            win_lo,
            win_hi,
            rel_off_node,
            win_lo_const_node,
            rel_lo_ule_step,
            rel_end_node,
            rel_end_no_ovf_step,
            win_hi_const_node,
            rel_hi_ule_step,
            dst_off_add_node,
            dst_off_no_ovf_step,
            dst_off_eq_step,
            src_win_lo,
            src_delta_const_node,
            src_align_add_node,
            src_align_no_ovf_step,
            src_align_eq_step,
        },
        eff_wipe_lo,
        eff_wipe_hi,
    ))
}
