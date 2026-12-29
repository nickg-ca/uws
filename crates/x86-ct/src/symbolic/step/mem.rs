//! Effective address, bounds checking, stride slots, memory override read/write, and `RegionValInv` preservation.

use super::state::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use crate::symbolic::domain::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Effective Address, Bounds Checking, & Memory Override Read / Write
// ============================================================================

#[verifier::rlimit(25)]
pub fn check_mem_addr_is_node(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    regs: &[AbsByte; 128],
    addr: MemAddr,
    fallthrough: u64,
    mc: &MemAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(regs@, nodes@.len() as int),
    ensures
        ok ==> (
            (mc.addr_node as nat) < nodes@.len()
            && spec_addr_regs_valid(addr)
            && (forall|env: PubEnv, rel: SpecRelState|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && rel.regs == #[trigger] spec_instantiate_regs(nodes@, regs@, env)
                ==> #[trigger] spec_eval_addr_ct(rel, addr, fallthrough)
                        == Some(spec_eval_node(nodes@, mc.addr_node as nat, env)))
        ),
{
    if (mc.raw_addr_node as usize) >= nodes.len() || (mc.addr_node as usize) >= nodes.len() {
        return false;
    }
    if !check_step_proves_eq(steps, mc.addr_eq_step, mc.raw_addr_node, mc.addr_node) {
        return false;
    }
    let disp_u64 = addr.disp as u64;
    if addr.rip_rel {
        let target_ea = fallthrough.wrapping_add(disp_u64);
        if !sym_node_eq(nodes[mc.raw_addr_node as usize], SymNode::Const(target_ea)) {
            return false;
        }
        proof {
            assert forall|env: PubEnv, rel: SpecRelState|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && rel.regs == #[trigger] spec_instantiate_regs(nodes@, regs@, env)
                implies #[trigger] spec_eval_addr_ct(rel, addr, fallthrough)
                        == Some(spec_eval_node(nodes@, mc.addr_node as nat, env))
            by {
                lemma_eval_const_node(nodes@, mc.raw_addr_node as nat, target_ea, env);
                if mc.raw_addr_node != mc.addr_node {
                    assert(spec_eval_constraint(nodes@, steps@[mc.addr_eq_step.unwrap() as int].out, env));
                }
            };
        }
        return true;
    }

    // Check `addr.base` against `mc.base_node`.
    match (addr.base, mc.base_node) {
        (None, None) => {}
        (Some(b_reg), Some(bn)) => {
            if b_reg >= 16 {
                return false;
            }
            let aw_b = read_reg_abs_exec(regs, b_reg, Width::W64, true, Ghost(nodes@.len() as int));
            if !check_word_pub_masked(nodes, num_vars, steps, aw_b, Width::W64, PubOpHint { node: bn, eq_step: None }) {
                return false;
            }
        }
        _ => return false,
    }

    // Check `addr.index` against `mc.index_node`.
    let mut sc_val: u8 = 1;
    match (addr.index, mc.index_node) {
        (None, None) => {}
        (Some((ix_reg, sc)), Some(ixn)) => {
            if ix_reg >= 16 || (sc != 1 && sc != 2 && sc != 4 && sc != 8) {
                return false;
            }
            sc_val = sc;
            let aw_ix = read_reg_abs_exec(regs, ix_reg, Width::W64, true, Ghost(nodes@.len() as int));
            if !check_word_pub_masked(nodes, num_vars, steps, aw_ix, Width::W64, PubOpHint { node: ixn, eq_step: None }) {
                return false;
            }
        }
        _ => return false,
    }

    // Match `mc.raw_addr_node`:
    // (1) `[reg]` with `index == None && disp == 0`: `raw_addr_node == bn`.
    if mc.index_node.is_none() && disp_u64 == 0 {
        if let Some(bn) = mc.base_node {
            if mc.raw_addr_node == bn {
                proof {
                    let b_reg = addr.base.unwrap();
                    let aw_b = spec_read_reg_abs(regs@, b_reg, Width::W64, true);
                    assert forall|env: PubEnv, rel: SpecRelState|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && rel.regs == #[trigger] spec_instantiate_regs(nodes@, regs@, env)
                        implies #[trigger] spec_eval_addr_ct(rel, addr, fallthrough)
                                == Some(spec_eval_node(nodes@, mc.addr_node as nat, env))
                    by {
                        reveal(spec_read_reg_rel);
                        let sw_b = spec_instantiate_word(nodes@, aw_b, env);
                        assert(sw_b == spec_read_reg_rel(rel.regs, b_reg, Width::W64, true));
                        let vb = spec_eval_node(nodes@, bn as nat, env);
                        assert(spec_word_to_public(sw_b, Width::W64) == Some(vb));
                        assert(vb.wrapping_add(0u64).wrapping_add(0u64) == vb);
                        if mc.raw_addr_node != mc.addr_node {
                            assert(spec_eval_constraint(nodes@, steps@[mc.addr_eq_step.unwrap() as int].out, env));
                        }
                    };
                }
                return true;
            }
        }
    }

    // (2) `[reg + disp]` as `AluVal { Add, W64, bn, c_disp, Const(false) }` where `nodes[c_disp] == Const(disp_u64)`.
    if mc.index_node.is_none() {
        if let Some(bn) = mc.base_node {
            if let SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } = nodes[mc.raw_addr_node as usize]
            {
                if a == bn && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(disp_u64)) {
                    proof {
                        let b_reg = addr.base.unwrap();
                        let aw_b = spec_read_reg_abs(regs@, b_reg, Width::W64, true);
                        assert forall|env: PubEnv, rel: SpecRelState|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                && rel.regs == #[trigger] spec_instantiate_regs(nodes@, regs@, env)
                            implies #[trigger] spec_eval_addr_ct(rel, addr, fallthrough)
                                    == Some(spec_eval_node(nodes@, mc.addr_node as nat, env))
                        by {
                            reveal(spec_read_reg_rel);
                            let sw_b = spec_instantiate_word(nodes@, aw_b, env);
                            assert(sw_b == spec_read_reg_rel(rel.regs, b_reg, Width::W64, true));
                            let vb = spec_eval_node(nodes@, bn as nat, env);
                            lemma_eval_const_node(nodes@, b as nat, disp_u64, env);
                            lemma_eval_alu_val_node(
                                nodes@, num_vars as int, mc.raw_addr_node as nat,
                                AluOp::Add, Width::W64, bn, b, false, env,
                            );
                            lemma_alu_w64_val_props(vb, disp_u64);
                            assert(vb.wrapping_add(0u64).wrapping_add(disp_u64) == vb.wrapping_add(disp_u64));
                            if mc.raw_addr_node != mc.addr_node {
                                assert(spec_eval_constraint(nodes@, steps@[mc.addr_eq_step.unwrap() as int].out, env));
                            }
                        };
                    }
                    return true;
                }
            }
        }
    }

    // (3) General `SymNode::AddrVal { base, index, scale, disp, mask: u64::MAX }`.
    if sym_node_eq(
        nodes[mc.raw_addr_node as usize],
        SymNode::AddrVal {
            base: mc.base_node,
            index: mc.index_node,
            scale: sc_val,
            disp: disp_u64,
            mask: u64::MAX,
        },
    ) {
        proof {
            assert forall|env: PubEnv, rel: SpecRelState|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && rel.regs == #[trigger] spec_instantiate_regs(nodes@, regs@, env)
                implies #[trigger] spec_eval_addr_ct(rel, addr, fallthrough)
                        == Some(spec_eval_node(nodes@, mc.addr_node as nat, env))
            by {
                reveal(spec_read_reg_rel);
                if let (Some(b_reg), Some(bn)) = (addr.base, mc.base_node) {
                    let aw_b = spec_read_reg_abs(regs@, b_reg, Width::W64, true);
                    let sw_b = spec_instantiate_word(nodes@, aw_b, env);
                    assert(sw_b == spec_read_reg_rel(rel.regs, b_reg, Width::W64, true));
                }
                if let (Some((ix_reg, _)), Some(ixn)) = (addr.index, mc.index_node) {
                    let aw_ix = spec_read_reg_abs(regs@, ix_reg, Width::W64, true);
                    let sw_ix = spec_instantiate_word(nodes@, aw_ix, env);
                    assert(sw_ix == spec_read_reg_rel(rel.regs, ix_reg, Width::W64, true));
                }
                lemma_eval_addr_val_node(
                    nodes@, num_vars as int, mc.raw_addr_node as nat,
                    mc.base_node, mc.index_node, sc_val, disp_u64, u64::MAX, env,
                );
                assert forall|u: u64| #[trigger] (u & u64::MAX) == u by {
                    assert((u & 0xffff_ffff_ffff_ffffu64) == u) by (bit_vector);
                };
                if mc.raw_addr_node != mc.addr_node {
                    assert(spec_eval_constraint(nodes@, steps@[mc.addr_eq_step.unwrap() as int].out, env));
                }
            };
        }
        return true;
    }
    false
}

/// Generalized `spec_mem_access_valid` for arbitrary byte widths `1 <= access_bytes <= 32`
/// (used by 16-byte / 32-byte SIMD memory loads and stores).
pub open spec fn spec_mem_access_valid_n(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    access_bytes: int,
    mc: MemAccessCert,
    env: PubEnv,
) -> bool {
    let reg = regions[mc.region_idx as int];
    let rbase = spec_region_base(nodes, reg, env);
    let rlen = spec_region_len(nodes, reg, env);
    let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
    1 <= access_bytes
        && (ea as int) + access_bytes <= (u64::MAX as int) + 1
        && (forall|k: int| 0 <= k < access_bytes ==>
            spec_region_contains(rbase, rlen, #[trigger] ((ea + k) as u64)))
        && (match mc.const_off {
            None => true,
            Some(c_off) => (ea as int) == (rbase as int) + (c_off as int),
        })
        && (match (mc.const_off, mc.sub_range) {
            (None, Some(sr)) =>
                (sr.lo as int) <= (ea as int) - (rbase as int)
                && (ea as int) - (rbase as int) + access_bytes <= (sr.hi as int),
            _ => true,
        })
        && (match (mc.const_off, mc.stride_slot) {
            (None, Some(ss)) =>
                ss.stride > 0
                && (ss.field_off as int) + access_bytes <= (ss.stride as int)
                && (ss.start_off as int) + (ss.max_count as int) * (ss.stride as int) <= (u32::MAX as int) - 8
                && (exists|q: int| 0 <= q && q < (ss.max_count as int)
                    && (#[trigger] (q * (ss.stride as int)))
                        == (ea as int) - (rbase as int) - (ss.start_off as int) - (ss.field_off as int)),
            _ => true,
        })
}

pub open spec fn spec_mem_access_valid(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    w: Width,
    mc: MemAccessCert,
    env: PubEnv,
) -> bool {
    let reg = regions[mc.region_idx as int];
    let rbase = spec_region_base(nodes, reg, env);
    let rlen = spec_region_len(nodes, reg, env);
    let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
    (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1
        && (forall|k: int| 0 <= k < w.spec_bytes() ==>
            spec_region_contains(rbase, rlen, #[trigger] ((ea + k) as u64)))
        && (match mc.const_off {
            None => true,
            Some(c_off) => (ea as int) == (rbase as int) + (c_off as int),
        })
        && (match (mc.const_off, mc.sub_range) {
            (None, Some(sr)) =>
                (sr.lo as int) <= (ea as int) - (rbase as int)
                && (ea as int) - (rbase as int) + w.spec_bytes() <= (sr.hi as int),
            _ => true,
        })
        && (match (mc.const_off, mc.stride_slot) {
            (None, Some(ss)) =>
                ss.stride > 0
                && (ss.field_off as int) + w.spec_bytes() <= (ss.stride as int)
                && (ss.start_off as int) + (ss.max_count as int) * (ss.stride as int) <= (u32::MAX as int) - 8
                && (exists|q: int| 0 <= q && q < (ss.max_count as int)
                    && (#[trigger] (q * (ss.stride as int)))
                        == (ea as int) - (rbase as int) - (ss.start_off as int) - (ss.field_off as int)),
            _ => true,
        })
}

pub proof fn lemma_stride_slot_mod(q: int, stride: int, r: int)
    requires
        stride > 0,
        0 <= q,
        0 <= r < stride,
    ensures
        (q * stride + r) % stride == r,
{
    vstd::arithmetic::mul::lemma_mul_is_commutative(q, stride);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(q, r, stride);
    vstd::arithmetic::div_mod::lemma_small_mod(r as nat, stride as nat);
}

pub proof fn lemma_aligned_start_stride_mod(start_off: u32, q: int, stride: u32, r: int)
    requires
        stride > 0,
        (start_off % stride) == 0,
        0 <= q,
        0 <= r < (stride as int),
    ensures
        ((start_off as int) + q * (stride as int) + r) % (stride as int) == r,
{
    let s = stride as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(start_off as int, s);
    let q0 = (start_off as int) / s;
    assert(q0 >= 0) by {
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(start_off as int, s);
    };
    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q0);
    assert((start_off as int) == q0 * s);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(s, q0, q);
    assert((start_off as int) + q * s + r == (q0 + q) * s + r);
    lemma_stride_slot_mod(q0 + q, s, r);
}

/// Shows that any `x` in `[lo, hi)` when `lo` and `hi - 1` share a stride quotient
/// satisfies `(lo % stride) <= (x % stride) < ((hi - 1) % stride) + 1 <= stride`.
proof fn lemma_same_stride_slot_mod(lo: int, hi: int, stride: int, x: int)
    requires
        stride > 0,
        0 <= lo,
        lo < hi,
        lo / stride == (hi - 1) / stride,
        lo <= x && x < hi,
    ensures
        lo % stride <= x % stride,
        x % stride < ((hi - 1) % stride) + 1,
        ((hi - 1) % stride) + 1 <= stride,
{
    let q = lo / stride;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(lo, stride);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(hi - 1, stride);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, stride);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(lo, x, stride);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(x, hi - 1, stride);
    assert(x / stride == q);
}

fn check_mem_sub_range(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    w: Width,
    mc: &MemAccessCert,
    sr: MemSubRangeCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (mc.off_node as usize) < nodes.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                let voff = #[trigger] spec_eval_node(nodes@, mc.off_node as nat, env);
                (sr.lo as int) <= (voff as int)
                    && (voff as int) + w.spec_bytes() <= (sr.hi as int)
            })),
{
    if sr.lo > sr.hi {
        return false;
    }
    let wb = w.byte_len();
    let wb_u64 = wb as u64;

    let lo_ok = if sr.lo == 0 {
        true
    } else if let Some(ls) = sr.lo_step {
        (ls as usize) < steps.len()
            && (sr.lo_const_node as usize) < nodes.len()
            && sym_node_eq(nodes[sr.lo_const_node as usize], SymNode::Const(sr.lo as u64))
            && constraint_eq_exec(
                steps[ls as usize].out,
                Constraint::Ule { a: sr.lo_const_node, b: mc.off_node },
            )
    } else {
        false
    };
    if !lo_ok {
        return false;
    }
    if (sr.hi_step as usize) >= steps.len()
        || (sr.hi_const_node as usize) >= nodes.len()
        || !sym_node_eq(nodes[sr.hi_const_node as usize], SymNode::Const(sr.hi as u64))
    {
        return false;
    }

    if wb == 1
        && constraint_eq_exec(
            steps[sr.hi_step as usize].out,
            Constraint::Ult { a: mc.off_node, b: sr.hi_const_node },
        )
    {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies ({
                    let voff = #[trigger] spec_eval_node(nodes@, mc.off_node as nat, env);
                    (sr.lo as int) <= (voff as int)
                        && (voff as int) + w.spec_bytes() <= (sr.hi as int)
                })
            by {
                if sr.lo != 0 {
                    let ls = sr.lo_step.unwrap();
                    assert(spec_eval_constraint(nodes@, steps@[ls as int].out, env));
                    lemma_eval_const_node(nodes@, sr.lo_const_node as nat, sr.lo as u64, env);
                }
                assert(spec_eval_constraint(nodes@, steps@[sr.hi_step as int].out, env));
                lemma_eval_const_node(nodes@, sr.hi_const_node as nat, sr.hi as u64, env);
            };
        }
        return true;
    }

    let Some(nos) = mc.no_ovf_step else { return false; };
    if (nos as usize) >= steps.len() || (mc.wb_add_node as usize) >= nodes.len() {
        return false;
    }
    let SymNode::AluVal {
        bin_op: AluOp::Add,
        w: Width::W64,
        a: wa,
        b: wb_node,
        cf_in: AbsFlagPub::Const(false),
    } = nodes[mc.wb_add_node as usize]
    else {
        return false;
    };
    if wa != mc.off_node
        || (wb_node as usize) >= nodes.len()
        || !sym_node_eq(nodes[wb_node as usize], SymNode::Const(wb_u64))
    {
        return false;
    }
    let no_ovf_ok = match steps[nos as usize].out {
        Constraint::NoOverflowAdd { a, b } =>
            (a == mc.off_node && b == wb_node) || (a == wb_node && b == mc.off_node),
        _ => false,
    };
    let ule_ok = constraint_eq_exec(
        steps[sr.hi_step as usize].out,
        Constraint::Ule { a: mc.wb_add_node, b: sr.hi_const_node },
    );
    if !no_ovf_ok || !ule_ok {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies ({
                let voff = #[trigger] spec_eval_node(nodes@, mc.off_node as nat, env);
                (sr.lo as int) <= (voff as int)
                    && (voff as int) + w.spec_bytes() <= (sr.hi as int)
            })
        by {
            let voff = spec_eval_node(nodes@, mc.off_node as nat, env);
            if sr.lo != 0 {
                let ls = sr.lo_step.unwrap();
                assert(spec_eval_constraint(nodes@, steps@[ls as int].out, env));
                lemma_eval_const_node(nodes@, sr.lo_const_node as nat, sr.lo as u64, env);
            }
            lemma_eval_const_node(nodes@, wb_node as nat, wb_u64, env);
            lemma_eval_const_node(nodes@, sr.hi_const_node as nat, sr.hi as u64, env);
            lemma_eval_alu_val_node(
                nodes@, num_vars as int, mc.wb_add_node as nat,
                AluOp::Add, Width::W64, wa, wb_node, false, env,
            );
            lemma_alu_w64_val_props(voff, wb_u64);
            assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
            assert(spec_eval_constraint(nodes@, steps@[sr.hi_step as int].out, env));
        };
    }
    true
}

#[verifier::rlimit(35)]
pub fn check_stride_slot_at_off_node(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    off_node: u16,
    span_bytes: u64,
    ss: MemStrideSlotCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (off_node as usize) < nodes.len(),
    ensures
        ok ==> (
            ss.stride > 0
            && (ss.field_off as int) + (span_bytes as int) <= (ss.stride as int)
            && (ss.start_off as int) + (ss.max_count as int) * (ss.stride as int) <= (u32::MAX as int) - 8
            && (forall|env: PubEnv|
                #[trigger] spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                    let voff = spec_eval_node(nodes@, off_node as nat, env);
                    exists|q: int| 0 <= q && q < (ss.max_count as int)
                        && (#[trigger] (q * (ss.stride as int)))
                            == (voff as int) - (ss.start_off as int) - (ss.field_off as int)
                }))
        ),
{
    if ss.stride == 0
        || ss.max_count == 0
        || span_bytes > (ss.stride as u64)
        || (ss.field_off as u64) > (ss.stride as u64) - span_bytes
    {
        return false;
    }
    proof {
        assert((ss.max_count as u128) * (ss.stride as u128) <= 0xffff_ffffu128 * 0xffff_ffffu128)
            by (nonlinear_arith)
            requires
                ss.max_count <= 0xffff_ffffu32,
                ss.stride <= 0xffff_ffffu32;
    }
    let span128 = (ss.max_count as u128) * (ss.stride as u128);
    let max_off128 = (u32::MAX - 8) as u128;
    if span128 > max_off128 || (ss.start_off as u128) + span128 > max_off128 {
        return false;
    }
    if (ss.idx_node as usize) >= nodes.len()
        || (ss.idx_bound_step as usize) >= steps.len()
        || (ss.mul_node as usize) >= nodes.len()
    {
        return false;
    }
    let max_m1 = (ss.max_count - 1) as u64;
    let idx_bound_ok = match steps[ss.idx_bound_step as usize].out {
        Constraint::Ult { a, b } =>
            a == ss.idx_node
            && (b as usize) < nodes.len()
            && sym_node_eq(nodes[b as usize], SymNode::Const(ss.max_count as u64)),
        Constraint::Ule { a, b } =>
            a == ss.idx_node
            && (b as usize) < nodes.len()
            && sym_node_eq(nodes[b as usize], SymNode::Const(max_m1)),
        _ => false,
    };
    if !idx_bound_ok {
        return false;
    }

    let stride_u64 = ss.stride as u64;
    let stride1_eq = ss.stride == 1 && check_step_proves_eq(steps, ss.mul_eq_step, ss.mul_node, ss.idx_node);
    let mul_ok = if stride1_eq {
        true
    } else if ss.mul_eq_step.is_none() {
        match nodes[ss.mul_node as usize] {
            SymNode::MulLo { signed: _, w: Width::W64, a, b } =>
                (a == ss.idx_node && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(stride_u64)))
                || (b == ss.idx_node && (a as usize) < nodes.len() && sym_node_eq(nodes[a as usize], SymNode::Const(stride_u64))),
            SymNode::AddrVal { base: None, index: Some(ix), scale, disp: 0, mask: u64::MAX } =>
                ix == ss.idx_node && (scale as u32) == ss.stride,
            _ => false,
        }
    } else {
        false
    };
    if !mul_ok {
        return false;
    }

    let disp_total: u64 = (ss.start_off as u64) + (ss.field_off as u64);
    let off_ok = if disp_total == 0 {
        off_node == ss.mul_node
    } else {
        match nodes[off_node as usize] {
            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                (a == ss.mul_node && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(disp_total)))
                || (b == ss.mul_node && (a as usize) < nodes.len() && sym_node_eq(nodes[a as usize], SymNode::Const(disp_total))),
            SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp, mask: u64::MAX } =>
                bn == ss.mul_node && disp == disp_total,
            SymNode::AddrVal { base: None, index: Some(ix), scale, disp, mask: u64::MAX } =>
                ix == ss.idx_node && (scale as u32) == ss.stride && disp == disp_total,
            _ => false,
        }
    };
    if !off_ok {
        return false;
    }

    proof {
        assert((max_m1 as int) * (stride_u64 as int) <= (span128 as int)) by (nonlinear_arith)
            requires
                max_m1 == ((ss.max_count - 1) as u64),
                stride_u64 == (ss.stride as u64),
                span128 == (ss.max_count as u128) * (ss.stride as u128),
                ss.max_count > 0;
        assert forall|env: PubEnv|
            #[trigger] spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies ({
                let voff = spec_eval_node(nodes@, off_node as nat, env);
                exists|q: int| 0 <= q && q < (ss.max_count as int)
                    && (#[trigger] (q * (ss.stride as int)))
                        == (voff as int) - (ss.start_off as int) - (ss.field_off as int)
            })
        by {
            let vq = spec_eval_node(nodes@, ss.idx_node as nat, env);
            assert(spec_eval_constraint(nodes@, steps@[ss.idx_bound_step as int].out, env));
            match steps@[ss.idx_bound_step as int].out {
                Constraint::Ult { b, .. } => {
                    lemma_eval_const_node(nodes@, b as nat, ss.max_count as u64, env);
                }
                Constraint::Ule { b, .. } => {
                    lemma_eval_const_node(nodes@, b as nat, max_m1, env);
                }
                _ => {}
            }
            assert(vq <= max_m1);
            lemma_no_overflow_u64_mul_mono(vq, max_m1, stride_u64);
            let vmul = spec_eval_node(nodes@, ss.mul_node as nat, env);
            if stride1_eq {
                if ss.mul_node != ss.idx_node {
                    assert(spec_eval_constraint(nodes@, steps@[ss.mul_eq_step.unwrap() as int].out, env));
                }
                assert(vmul == vq);
                vstd::arithmetic::mul::lemma_mul_basics(vq as int);
                assert((vmul as int) == (vq as int) * (ss.stride as int));
            } else {
                match nodes@[ss.mul_node as int] {
                    SymNode::MulLo { signed, w: Width::W64, a, b } => {
                        lemma_eval_mul_lo_node(nodes@, num_vars as int, ss.mul_node as nat, signed, Width::W64, a, b, env);
                        if a == ss.idx_node {
                            lemma_eval_const_node(nodes@, b as nat, stride_u64, env);
                            lemma_mul128_w64_lo(signed, vq, stride_u64);
                        } else {
                            lemma_eval_const_node(nodes@, a as nat, stride_u64, env);
                            lemma_mul128_w64_lo(signed, stride_u64, vq);
                            assert(stride_u64.wrapping_mul(vq) == vq.wrapping_mul(stride_u64)) by (bit_vector);
                        }
                        assert(vmul == vq.wrapping_mul(stride_u64));
                    }
                    SymNode::AddrVal { base: None, index: Some(ix), scale, disp: 0, mask: u64::MAX } => {
                        assert(ix == ss.idx_node);
                        lemma_eval_addr_val_node(nodes@, num_vars as int, ss.mul_node as nat, None, Some(ix), scale, 0, u64::MAX, env);
                        assert((scale as u64) == stride_u64);
                        lemma_mul128_w64_lo(false, vq, stride_u64);
                        let p = vq.wrapping_mul(stride_u64);
                        assert((0u64.wrapping_add(p).wrapping_add(0u64) & 0xffff_ffff_ffff_ffffu64) == p) by (bit_vector);
                        assert(vmul == p);
                    }
                    _ => {}
                }
            }
            assert((vmul as int) == (vq as int) * (ss.stride as int));
            assert((vmul as int) + (disp_total as int) <= (u64::MAX as int));

            let voff = spec_eval_node(nodes@, off_node as nat, env);
            if disp_total == 0 {
                assert(voff == vmul);
            } else {
                match nodes@[off_node as int] {
                    SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                        lemma_eval_alu_val_node(nodes@, num_vars as int, off_node as nat, AluOp::Add, Width::W64, a, b, false, env);
                        if a == ss.mul_node {
                            lemma_eval_const_node(nodes@, b as nat, disp_total, env);
                            lemma_alu_w64_val_props(vmul, disp_total);
                        } else {
                            lemma_eval_const_node(nodes@, a as nat, disp_total, env);
                            lemma_alu_w64_val_props(disp_total, vmul);
                        }
                    }
                    SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp, mask: u64::MAX } => {
                        lemma_eval_addr_val_node(nodes@, num_vars as int, off_node as nat, Some(bn), None, 1, disp, u64::MAX, env);
                        assert((vmul.wrapping_add(0u64).wrapping_add(disp_total) & 0xffff_ffff_ffff_ffffu64) == vmul.wrapping_add(disp_total)) by (bit_vector);
                    }
                    SymNode::AddrVal { base: None, index: Some(ix), scale, disp, mask: u64::MAX } => {
                        lemma_eval_addr_val_node(nodes@, num_vars as int, off_node as nat, None, Some(ix), scale, disp, u64::MAX, env);
                        let p = vq.wrapping_mul(stride_u64);
                        assert((0u64.wrapping_add(p).wrapping_add(disp_total) & 0xffff_ffff_ffff_ffffu64) == p.wrapping_add(disp_total)) by (bit_vector);
                    }
                    _ => {}
                }
            }
            let qi = vq as int;
            assert(0 <= qi && qi < (ss.max_count as int));
            assert(qi * (ss.stride as int) == (voff as int) - (ss.start_off as int) - (ss.field_off as int));
        };
    }
    true
}

fn check_mem_stride_slot(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    w: Width,
    mc: &MemAccessCert,
    ss: MemStrideSlotCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (mc.off_node as usize) < nodes.len(),
    ensures
        ok ==> (
            ss.stride > 0
            && (ss.field_off as int) + w.spec_bytes() <= (ss.stride as int)
            && (ss.start_off as int) + (ss.max_count as int) * (ss.stride as int) <= (u32::MAX as int) - 8
            && (forall|env: PubEnv|
                #[trigger] spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                    let voff = spec_eval_node(nodes@, mc.off_node as nat, env);
                    exists|q: int| 0 <= q && q < (ss.max_count as int)
                        && (#[trigger] (q * (ss.stride as int)))
                            == (voff as int) - (ss.start_off as int) - (ss.field_off as int)
                }))
        ),
{
    check_stride_slot_at_off_node(nodes, num_vars, steps, mc.off_node, w.u8_len() as u64, ss)
}

#[verifier::rlimit(45)]
fn check_mem_sub_range_n(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    access_bytes: u64,
    mc: &MemAccessCert,
    sr: MemSubRangeCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (mc.off_node as usize) < nodes.len(),
        1 <= access_bytes <= 32,
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                let voff = #[trigger] spec_eval_node(nodes@, mc.off_node as nat, env);
                (sr.lo as int) <= (voff as int)
                    && (voff as int) + (access_bytes as int) <= (sr.hi as int)
            })),
{
    if sr.lo > sr.hi {
        return false;
    }
    let lo_ok = if sr.lo == 0 {
        true
    } else if let Some(ls) = sr.lo_step {
        (ls as usize) < steps.len()
            && (sr.lo_const_node as usize) < nodes.len()
            && sym_node_eq(nodes[sr.lo_const_node as usize], SymNode::Const(sr.lo as u64))
            && constraint_eq_exec(
                steps[ls as usize].out,
                Constraint::Ule { a: sr.lo_const_node, b: mc.off_node },
            )
    } else {
        false
    };
    if !lo_ok {
        return false;
    }
    if (sr.hi_step as usize) >= steps.len()
        || (sr.hi_const_node as usize) >= nodes.len()
        || !sym_node_eq(nodes[sr.hi_const_node as usize], SymNode::Const(sr.hi as u64))
    {
        return false;
    }

    if access_bytes == 1
        && constraint_eq_exec(
            steps[sr.hi_step as usize].out,
            Constraint::Ult { a: mc.off_node, b: sr.hi_const_node },
        )
    {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies ({
                    let voff = #[trigger] spec_eval_node(nodes@, mc.off_node as nat, env);
                    (sr.lo as int) <= (voff as int)
                        && (voff as int) + (access_bytes as int) <= (sr.hi as int)
                })
            by {
                if sr.lo != 0 {
                    let ls = sr.lo_step.unwrap();
                    assert(spec_eval_constraint(nodes@, steps@[ls as int].out, env));
                    lemma_eval_const_node(nodes@, sr.lo_const_node as nat, sr.lo as u64, env);
                }
                assert(spec_eval_constraint(nodes@, steps@[sr.hi_step as int].out, env));
                lemma_eval_const_node(nodes@, sr.hi_const_node as nat, sr.hi as u64, env);
            };
        }
        return true;
    }

    let Some(nos) = mc.no_ovf_step else { return false; };
    if (nos as usize) >= steps.len() || (mc.wb_add_node as usize) >= nodes.len() {
        return false;
    }
    let SymNode::AluVal {
        bin_op: AluOp::Add,
        w: Width::W64,
        a: wa,
        b: wb_node,
        cf_in: AbsFlagPub::Const(false),
    } = nodes[mc.wb_add_node as usize]
    else {
        return false;
    };
    if wa != mc.off_node
        || (wb_node as usize) >= nodes.len()
        || !sym_node_eq(nodes[wb_node as usize], SymNode::Const(access_bytes))
    {
        return false;
    }
    let no_ovf_ok = match steps[nos as usize].out {
        Constraint::NoOverflowAdd { a, b } =>
            (a == mc.off_node && b == wb_node) || (a == wb_node && b == mc.off_node),
        _ => false,
    };
    let ule_ok = constraint_eq_exec(
        steps[sr.hi_step as usize].out,
        Constraint::Ule { a: mc.wb_add_node, b: sr.hi_const_node },
    );
    if !no_ovf_ok || !ule_ok {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies ({
                let voff = #[trigger] spec_eval_node(nodes@, mc.off_node as nat, env);
                (sr.lo as int) <= (voff as int)
                    && (voff as int) + (access_bytes as int) <= (sr.hi as int)
            })
        by {
            let voff = spec_eval_node(nodes@, mc.off_node as nat, env);
            if sr.lo != 0 {
                let ls = sr.lo_step.unwrap();
                assert(spec_eval_constraint(nodes@, steps@[ls as int].out, env));
                lemma_eval_const_node(nodes@, sr.lo_const_node as nat, sr.lo as u64, env);
            }
            lemma_eval_const_node(nodes@, wb_node as nat, access_bytes, env);
            lemma_eval_const_node(nodes@, sr.hi_const_node as nat, sr.hi as u64, env);
            lemma_eval_alu_val_node(
                nodes@, num_vars as int, mc.wb_add_node as nat,
                AluOp::Add, Width::W64, wa, wb_node, false, env,
            );
            lemma_alu_w64_val_props(voff, access_bytes);
            assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
            assert(spec_eval_constraint(nodes@, steps@[sr.hi_step as int].out, env));
        };
    }
    true
}

/// Checks that `mc.addr_node` lies completely inside `regions[mc.region_idx]` for `access_bytes`
/// (`1..=32`, handling both constant and symbolic `reg.len_node` plus optional `sub_range` and
/// `stride_slot` witnesses).
#[verifier::rlimit(55)]
pub fn check_mem_access_in_bounds_n(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    access_bytes: u64,
    mc: &MemAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        (mc.addr_node as usize) < nodes.len(),
        1 <= access_bytes <= 32,
    ensures
        ok ==> (
            (mc.region_idx as int) < regions@.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                ==> #[trigger] spec_mem_access_valid_n(nodes@, regions@, access_bytes as int, *mc, env))
        ),
{
    let r_idx = mc.region_idx as usize;
    if r_idx >= regions.len() {
        return false;
    }
    let reg = regions[r_idx];
    proof {
        assert(spec_region_wf(regions@[r_idx as int], nodes@.len() as int));
    }

    match mc.const_off {
        Some(c_off) => {
            if mc.sub_range.is_some() || mc.stride_slot.is_some() {
                return false;
            }
            let c_off_u64 = c_off as u64;
            if let (SymNode::Const(cb), SymNode::Const(cl)) =
                (nodes[reg.base_node as usize], nodes[reg.len_node as usize])
            {
                if c_off_u64 <= cl && cl - c_off_u64 >= access_bytes {
                    if cb <= u64::MAX - (c_off_u64 + access_bytes - 1) {
                        let target_ea = cb + c_off_u64;
                        if sym_node_eq(nodes[mc.addr_node as usize], SymNode::Const(target_ea)) {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                                    implies #[trigger] spec_mem_access_valid_n(nodes@, regions@, access_bytes as int, *mc, env)
                                by {
                                    assert(regions@[r_idx as int] == reg);
                                    lemma_eval_const_node(nodes@, reg.base_node as nat, cb, env);
                                    lemma_eval_const_node(nodes@, reg.len_node as nat, cl, env);
                                    lemma_eval_const_node(nodes@, mc.addr_node as nat, target_ea, env);
                                };
                            }
                            return true;
                        }
                    }
                }
            }

            let base_zero_case = c_off == 0 && check_step_proves_eq(steps, mc.off_eq_step, mc.addr_node, reg.base_node);
            let addr_matches_off = if base_zero_case {
                true
            } else if (mc.off_add_node as usize) < nodes.len()
                && check_step_proves_eq(steps, mc.off_eq_step, mc.addr_node, mc.off_add_node)
            {
                match nodes[mc.off_add_node as usize] {
                    SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                        a == reg.base_node && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(c_off_u64)),
                    SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp, mask: u64::MAX } =>
                        bn == reg.base_node && disp == c_off_u64,
                    _ => false,
                }
            } else {
                false
            };
            if !addr_matches_off {
                return false;
            }

            let end_u64 = c_off_u64 + access_bytes;
            let bound_ok = if let SymNode::Const(const_rlen) = nodes[reg.len_node as usize] {
                end_u64 <= const_rlen
            } else if let Some(bs) = mc.bound_step {
                if (bs as usize) < steps.len() {
                    if let Constraint::Ule { a, b } = steps[bs as usize].out {
                        b == reg.len_node && (a as usize) < nodes.len() && sym_node_eq(nodes[a as usize], SymNode::Const(end_u64))
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            };
            if !bound_ok {
                return false;
            }

            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies #[trigger] spec_mem_access_valid_n(nodes@, regions@, access_bytes as int, *mc, env)
                by {
                    assert(regions@[r_idx as int] == reg);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    if let SymNode::Const(const_rlen) = nodes@[reg.len_node as int] {
                        lemma_eval_const_node(nodes@, reg.len_node as nat, const_rlen, env);
                    } else {
                        let bs = mc.bound_step.unwrap();
                        assert(spec_eval_constraint(nodes@, steps@[bs as int].out, env));
                        if let Constraint::Ule { a, .. } = steps@[bs as int].out {
                            lemma_eval_const_node(nodes@, a as nat, end_u64, env);
                        }
                    }
                    assert((c_off as int) + (access_bytes as int) <= (rlen as int));
                    assert((rbase as int) + (rlen as int) <= (u64::MAX as int) + 1);
                    assert((rbase as int) + (c_off as int) <= (u64::MAX as int));

                    if base_zero_case {
                        if mc.addr_node != reg.base_node {
                            assert(spec_eval_constraint(nodes@, steps@[mc.off_eq_step.unwrap() as int].out, env));
                        }
                    } else {
                        if mc.addr_node != mc.off_add_node {
                            assert(spec_eval_constraint(nodes@, steps@[mc.off_eq_step.unwrap() as int].out, env));
                        }
                        match nodes@[mc.off_add_node as int] {
                            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                                lemma_eval_const_node(nodes@, b as nat, c_off_u64, env);
                                lemma_eval_alu_val_node(
                                    nodes@, num_vars as int, mc.off_add_node as nat,
                                    AluOp::Add, Width::W64, a, b, false, env,
                                );
                                lemma_alu_w64_val_props(rbase, c_off_u64);
                            }
                            SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp, mask: u64::MAX } => {
                                lemma_eval_addr_val_node(
                                    nodes@, num_vars as int, mc.off_add_node as nat,
                                    Some(bn), None, 1, disp, u64::MAX, env,
                                );
                                assert((rbase.wrapping_add(0u64).wrapping_add(c_off_u64) & 0xffff_ffff_ffff_ffffu64)
                                    == rbase.wrapping_add(c_off_u64)) by (bit_vector);
                            }
                            _ => {}
                        }
                    }
                };
            }
            true
        }
        None => {
            if (mc.off_node as usize) >= nodes.len() || (mc.off_add_node as usize) >= nodes.len() {
                return false;
            }
            if !check_step_proves_eq(steps, mc.off_eq_step, mc.addr_node, mc.off_add_node) {
                return false;
            }
            let off_sum_ok = match nodes[mc.off_add_node as usize] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                    (a == reg.base_node && b == mc.off_node) || (a == mc.off_node && b == reg.base_node),
                SymNode::AddrVal { base: Some(bn), index: Some(ixn), scale: 1, disp: 0, mask: u64::MAX } =>
                    (bn == reg.base_node && ixn == mc.off_node) || (bn == mc.off_node && ixn == reg.base_node),
                _ => false,
            };
            if !off_sum_ok {
                return false;
            }
            let Some(bs) = mc.bound_step else { return false; };
            if (bs as usize) >= steps.len() {
                return false;
            }

            let one_byte_fast = access_bytes == 1
                && constraint_eq_exec(
                    steps[bs as usize].out,
                    Constraint::Ult { a: mc.off_node, b: reg.len_node },
                );
            if !one_byte_fast {
                let Some(nos) = mc.no_ovf_step else { return false; };
                if (nos as usize) >= steps.len() || (mc.wb_add_node as usize) >= nodes.len() {
                    return false;
                }
                let SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: wa,
                    b: wb_node,
                    cf_in: AbsFlagPub::Const(false),
                } = nodes[mc.wb_add_node as usize]
                else {
                    return false;
                };
                if wa != mc.off_node
                    || (wb_node as usize) >= nodes.len()
                    || !sym_node_eq(nodes[wb_node as usize], SymNode::Const(access_bytes))
                {
                    return false;
                }
                let no_ovf_ok = match steps[nos as usize].out {
                    Constraint::NoOverflowAdd { a, b } =>
                        (a == mc.off_node && b == wb_node) || (a == wb_node && b == mc.off_node),
                    _ => false,
                };
                let ule_ok = constraint_eq_exec(
                    steps[bs as usize].out,
                    Constraint::Ule { a: mc.wb_add_node, b: reg.len_node },
                );
                if !no_ovf_ok || !ule_ok {
                    return false;
                }
            }

            if let Some(sr) = mc.sub_range {
                if !check_mem_sub_range_n(nodes, num_vars, steps, access_bytes, mc, sr) {
                    return false;
                }
            }
            if let Some(ss) = mc.stride_slot {
                if !check_stride_slot_at_off_node(nodes, num_vars, steps, mc.off_node, access_bytes, ss) {
                    return false;
                }
            }

            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies #[trigger] spec_mem_access_valid_n(nodes@, regions@, access_bytes as int, *mc, env)
                by {
                    assert(regions@[r_idx as int] == reg);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let voff = spec_eval_node(nodes@, mc.off_node as nat, env);
                    if one_byte_fast {
                        assert(spec_eval_constraint(nodes@, steps@[bs as int].out, env));
                        assert((voff as int) + (access_bytes as int) <= (rlen as int));
                    } else {
                        let nos = mc.no_ovf_step.unwrap();
                        if let SymNode::AluVal { a: wa, b: wb_node, .. } = nodes@[mc.wb_add_node as int] {
                            lemma_eval_const_node(nodes@, wb_node as nat, access_bytes, env);
                            lemma_eval_alu_val_node(
                                nodes@, num_vars as int, mc.wb_add_node as nat,
                                AluOp::Add, Width::W64, wa, wb_node, false, env,
                            );
                            lemma_alu_w64_val_props(voff, access_bytes);
                            assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[bs as int].out, env));
                        }
                        assert((voff as int) + (access_bytes as int) <= (rlen as int));
                    }
                    assert((rbase as int) + (rlen as int) <= (u64::MAX as int) + 1);
                    assert((rbase as int) + (voff as int) <= (u64::MAX as int));

                    if mc.addr_node != mc.off_add_node {
                        assert(spec_eval_constraint(nodes@, steps@[mc.off_eq_step.unwrap() as int].out, env));
                    }
                    match nodes@[mc.off_add_node as int] {
                        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: na, b: nb_n, cf_in: AbsFlagPub::Const(false) } => {
                            lemma_eval_alu_val_node(
                                nodes@, num_vars as int, mc.off_add_node as nat,
                                AluOp::Add, Width::W64, na, nb_n, false, env,
                            );
                            lemma_alu_w64_val_props(
                                spec_eval_node(nodes@, na as nat, env),
                                spec_eval_node(nodes@, nb_n as nat, env),
                            );
                        }
                        SymNode::AddrVal { base: Some(bn), index: Some(ixn), scale: 1, disp: 0, mask: u64::MAX } => {
                            lemma_eval_addr_val_node(
                                nodes@, num_vars as int, mc.off_add_node as nat,
                                Some(bn), Some(ixn), 1, 0, u64::MAX, env,
                            );
                            let x = spec_eval_node(nodes@, bn as nat, env);
                            let y = spec_eval_node(nodes@, ixn as nat, env);
                            assert(y.wrapping_mul(1u64) == y);
                            assert((x.wrapping_add(y).wrapping_add(0u64) & 0xffff_ffff_ffff_ffffu64)
                                == x.wrapping_add(y)) by (bit_vector);
                        }
                        _ => {}
                    }
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    assert((ea as int) == (rbase as int) + (voff as int));
                    assert((ea as int) - (rbase as int) == (voff as int));
                };
            }
            true
        }
    }
}

/// Checks that `mc.addr_node` lies completely inside `regions[mc.region_idx]` for width `w`
/// (plus any optional `sub_range` and `stride_slot` witnesses).
#[verifier::rlimit(35)]
pub fn check_mem_access_in_bounds(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    w: Width,
    mc: &MemAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        (mc.addr_node as usize) < nodes.len(),
    ensures
        ok ==> (
            (mc.region_idx as int) < regions@.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *mc, env))
        ),
{
    let r_idx = mc.region_idx as usize;
    if r_idx >= regions.len() {
        return false;
    }
    let reg = regions[r_idx];
    proof {
        assert(spec_region_wf(regions@[r_idx as int], nodes@.len() as int));
    }
    let wb = w.byte_len();
    let wb_u64 = wb as u64;

    match mc.const_off {
        Some(c_off) => {
            if mc.sub_range.is_some() || mc.stride_slot.is_some() {
                return false;
            }
            let c_off_u64 = c_off as u64;
            // Special zero-step fast path for constant-base constant-length regions (e.g. `ImageRdata` & `.rdata` `SecretRo`):
            if let (SymNode::Const(cb), SymNode::Const(cl)) =
                (nodes[reg.base_node as usize], nodes[reg.len_node as usize])
            {
                if c_off_u64 <= cl && cl - c_off_u64 >= wb_u64 {
                    if cb <= u64::MAX - (c_off_u64 + wb_u64 - 1) {
                        let target_ea = cb + c_off_u64;
                        if sym_node_eq(nodes[mc.addr_node as usize], SymNode::Const(target_ea)) {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                                    implies #[trigger] spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                                by {
                                    assert(regions@[r_idx as int] == reg);
                                    lemma_eval_const_node(nodes@, reg.base_node as nat, cb, env);
                                    lemma_eval_const_node(nodes@, reg.len_node as nat, cl, env);
                                    lemma_eval_const_node(nodes@, mc.addr_node as nat, target_ea, env);
                                };
                            }
                            return true;
                        }
                    }
                }
            }

            // Check `ea == rbase.wrapping_add(c_off_u64)`.
            let base_zero_case = c_off == 0 && check_step_proves_eq(steps, mc.off_eq_step, mc.addr_node, reg.base_node);
            let addr_matches_off = if base_zero_case {
                true
            } else if (mc.off_add_node as usize) < nodes.len()
                && check_step_proves_eq(steps, mc.off_eq_step, mc.addr_node, mc.off_add_node)
            {
                match nodes[mc.off_add_node as usize] {
                    SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                        a == reg.base_node && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(c_off_u64)),
                    SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp, mask: u64::MAX } =>
                        bn == reg.base_node && disp == c_off_u64,
                    _ => false,
                }
            } else {
                false
            };
            if !addr_matches_off {
                return false;
            }

            let end_u64 = c_off_u64 + wb_u64;
            let bound_ok = if let SymNode::Const(const_rlen) = nodes[reg.len_node as usize] {
                end_u64 <= const_rlen
            } else if let Some(bs) = mc.bound_step {
                if (bs as usize) < steps.len() {
                    if let Constraint::Ule { a, b } = steps[bs as usize].out {
                        b == reg.len_node && (a as usize) < nodes.len() && sym_node_eq(nodes[a as usize], SymNode::Const(end_u64))
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            };
            if !bound_ok {
                return false;
            }

            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies #[trigger] spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                by {
                    assert(regions@[r_idx as int] == reg);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    if let SymNode::Const(const_rlen) = nodes@[reg.len_node as int] {
                        lemma_eval_const_node(nodes@, reg.len_node as nat, const_rlen, env);
                    } else {
                        let bs = mc.bound_step.unwrap();
                        assert(spec_eval_constraint(nodes@, steps@[bs as int].out, env));
                        if let Constraint::Ule { a, .. } = steps@[bs as int].out {
                            lemma_eval_const_node(nodes@, a as nat, end_u64, env);
                        }
                    }
                    assert((c_off as int) + w.spec_bytes() <= (rlen as int));
                    assert((rbase as int) + (rlen as int) <= (u64::MAX as int) + 1);
                    assert((rbase as int) + (c_off as int) <= (u64::MAX as int));

                    if base_zero_case {
                        if mc.addr_node != reg.base_node {
                            assert(spec_eval_constraint(nodes@, steps@[mc.off_eq_step.unwrap() as int].out, env));
                        }
                    } else {
                        if mc.addr_node != mc.off_add_node {
                            assert(spec_eval_constraint(nodes@, steps@[mc.off_eq_step.unwrap() as int].out, env));
                        }
                        match nodes@[mc.off_add_node as int] {
                            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                                lemma_eval_const_node(nodes@, b as nat, c_off_u64, env);
                                lemma_eval_alu_val_node(
                                    nodes@, num_vars as int, mc.off_add_node as nat,
                                    AluOp::Add, Width::W64, a, b, false, env,
                                );
                                lemma_alu_w64_val_props(rbase, c_off_u64);
                            }
                            SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp, mask: u64::MAX } => {
                                lemma_eval_addr_val_node(
                                    nodes@, num_vars as int, mc.off_add_node as nat,
                                    Some(bn), None, 1, disp, u64::MAX, env,
                                );
                                assert((rbase.wrapping_add(0u64).wrapping_add(c_off_u64) & 0xffff_ffff_ffff_ffffu64)
                                    == rbase.wrapping_add(c_off_u64)) by (bit_vector);
                            }
                            _ => {}
                        }
                    }
                };
            }
            true
        }
        None => {
            if (mc.off_node as usize) >= nodes.len() || (mc.off_add_node as usize) >= nodes.len() {
                return false;
            }
            if !check_step_proves_eq(steps, mc.off_eq_step, mc.addr_node, mc.off_add_node) {
                return false;
            }
            let off_sum_ok = match nodes[mc.off_add_node as usize] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                    (a == reg.base_node && b == mc.off_node) || (a == mc.off_node && b == reg.base_node),
                SymNode::AddrVal { base: Some(bn), index: Some(ixn), scale: 1, disp: 0, mask: u64::MAX } =>
                    (bn == reg.base_node && ixn == mc.off_node) || (bn == mc.off_node && ixn == reg.base_node),
                _ => false,
            };
            if !off_sum_ok {
                return false;
            }
            let Some(bs) = mc.bound_step else { return false; };
            if (bs as usize) >= steps.len() {
                return false;
            }

            let one_byte_fast = wb == 1
                && constraint_eq_exec(
                    steps[bs as usize].out,
                    Constraint::Ult { a: mc.off_node, b: reg.len_node },
                );
            if !one_byte_fast {
                let Some(nos) = mc.no_ovf_step else { return false; };
                if (nos as usize) >= steps.len() || (mc.wb_add_node as usize) >= nodes.len() {
                    return false;
                }
                let SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: wa,
                    b: wb_node,
                    cf_in: AbsFlagPub::Const(false),
                } = nodes[mc.wb_add_node as usize]
                else {
                    return false;
                };
                if wa != mc.off_node
                    || (wb_node as usize) >= nodes.len()
                    || !sym_node_eq(nodes[wb_node as usize], SymNode::Const(wb_u64))
                {
                    return false;
                }
                let no_ovf_ok = match steps[nos as usize].out {
                    Constraint::NoOverflowAdd { a, b } =>
                        (a == mc.off_node && b == wb_node) || (a == wb_node && b == mc.off_node),
                    _ => false,
                };
                let ule_ok = constraint_eq_exec(
                    steps[bs as usize].out,
                    Constraint::Ule { a: mc.wb_add_node, b: reg.len_node },
                );
                if !no_ovf_ok || !ule_ok {
                    return false;
                }
            }

            if let Some(sr) = mc.sub_range {
                if !check_mem_sub_range(nodes, num_vars, steps, w, mc, sr) {
                    return false;
                }
            }
            if let Some(ss) = mc.stride_slot {
                if !check_mem_stride_slot(nodes, num_vars, steps, w, mc, ss) {
                    return false;
                }
            }

            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies #[trigger] spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                by {
                    assert(regions@[r_idx as int] == reg);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let voff = spec_eval_node(nodes@, mc.off_node as nat, env);
                    if one_byte_fast {
                        assert(spec_eval_constraint(nodes@, steps@[bs as int].out, env));
                        assert((voff as int) + w.spec_bytes() <= (rlen as int));
                    } else {
                        let nos = mc.no_ovf_step.unwrap();
                        if let SymNode::AluVal { a: wa, b: wb_node, .. } = nodes@[mc.wb_add_node as int] {
                            lemma_eval_const_node(nodes@, wb_node as nat, wb_u64, env);
                            lemma_eval_alu_val_node(
                                nodes@, num_vars as int, mc.wb_add_node as nat,
                                AluOp::Add, Width::W64, wa, wb_node, false, env,
                            );
                            lemma_alu_w64_val_props(voff, wb_u64);
                            assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[bs as int].out, env));
                        }
                        assert((voff as int) + w.spec_bytes() <= (rlen as int));
                    }
                    assert((rbase as int) + (rlen as int) <= (u64::MAX as int) + 1);
                    assert((rbase as int) + (voff as int) <= (u64::MAX as int));

                    if mc.addr_node != mc.off_add_node {
                        assert(spec_eval_constraint(nodes@, steps@[mc.off_eq_step.unwrap() as int].out, env));
                    }
                    match nodes@[mc.off_add_node as int] {
                        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: na, b: nb_n, cf_in: AbsFlagPub::Const(false) } => {
                            lemma_eval_alu_val_node(
                                nodes@, num_vars as int, mc.off_add_node as nat,
                                AluOp::Add, Width::W64, na, nb_n, false, env,
                            );
                            lemma_alu_w64_val_props(
                                spec_eval_node(nodes@, na as nat, env),
                                spec_eval_node(nodes@, nb_n as nat, env),
                            );
                        }
                        SymNode::AddrVal { base: Some(bn), index: Some(ixn), scale: 1, disp: 0, mask: u64::MAX } => {
                            lemma_eval_addr_val_node(
                                nodes@, num_vars as int, mc.off_add_node as nat,
                                Some(bn), Some(ixn), 1, 0, u64::MAX, env,
                            );
                            let x = spec_eval_node(nodes@, bn as nat, env);
                            let y = spec_eval_node(nodes@, ixn as nat, env);
                            assert(y.wrapping_mul(1u64) == y);
                            assert((x.wrapping_add(y).wrapping_add(0u64) & 0xffff_ffff_ffff_ffffu64)
                                == x.wrapping_add(y)) by (bit_vector);
                        }
                        _ => {}
                    }
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    assert((ea as int) == (rbase as int) + (voff as int));
                    assert((ea as int) - (rbase as int) == (voff as int));
                };
            }
            true
        }
    }
}

pub proof fn lemma_trigger_mem_readable_8(perm: Map<u64, bool>, ea: u64, w: Width)
    requires
        forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] perm[(ea + k) as u64],
    ensures
        perm[ea],
        perm[(ea + 0) as u64],
        w.spec_bytes() >= 2 ==> perm[(ea + 1) as u64],
        w.spec_bytes() >= 4 ==> (perm[(ea + 2) as u64] && perm[(ea + 3) as u64]),
        w.spec_bytes() >= 8 ==> (perm[(ea + 4) as u64] && perm[(ea + 5) as u64] && perm[(ea + 6) as u64] && perm[(ea + 7) as u64]),
{
    assert((ea + 0) as u64 == ea);
    assert(perm[(ea + 0) as u64]);
    if w.spec_bytes() >= 2 { assert(perm[(ea + 1) as u64]); }
    if w.spec_bytes() >= 4 {
        assert(perm[(ea + 2) as u64]);
        assert(perm[(ea + 3) as u64]);
    }
    if w.spec_bytes() >= 8 {
        assert(perm[(ea + 4) as u64]);
        assert(perm[(ea + 5) as u64]);
        assert(perm[(ea + 6) as u64]);
        assert(perm[(ea + 7) as u64]);
    }
}

pub open spec fn spec_bound_load_valid(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    steps: Seq<VerifiedStep>,
    overrides: Seq<TrackedMemByte>,
    region_invs: Seq<RegionValInv>,
    flb: FreshLoadBind,
) -> bool {
    (flb.var_node as nat) < nodes.len()
        && nodes[flb.var_node as int] == SymNode::Var(flb.var_idx)
        && (flb.addr_node as nat) < nodes.len()
        && (flb.region_idx as nat) < regions.len()
        && (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
            ==> ({
                let reg = regions[flb.region_idx as int];
                let rbase = spec_region_base(nodes, reg, env);
                let rlen = spec_region_len(nodes, reg, env);
                let ea = #[trigger] spec_eval_node(nodes, flb.addr_node as nat, env);
                (ea as int) + flb.width.spec_bytes() <= (u64::MAX as int) + 1
                    && (forall|k: int| 0 <= k < flb.width.spec_bytes() ==> (
                        spec_region_contains(rbase, rlen, #[trigger] ((ea + k) as u64))
                        && ({
                            let sb = spec_scan_region_byte(nodes, regions, overrides, env, (ea + k) as u64, 0);
                            sb == SecByte::Public(spec_pub_byte_or_zero(sb))
                        })
                    ))
                    && (match flb.inv_idx {
                        None => true,
                        Some(ii) =>
                            (ii as int) < region_invs.len()
                            && region_invs[ii as int].region_idx == flb.region_idx
                            && region_invs[ii as int].spec_width() == flb.width
                            && spec_inv_slot_active(region_invs[ii as int], rlen, (ea as int) - (rbase as int)),
                    })
            }))
}

pub open spec fn spec_load_bind_step_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    steps: Seq<VerifiedStep>,
    overrides: Seq<TrackedMemByte>,
    bctx: StepBlockCtx<'_>,
    old_cur_var: u16,
    new_cur_var: u16,
    old_bound: Option<FreshLoadBind>,
    new_bound: Option<FreshLoadBind>,
) -> bool {
    if new_bound == old_bound {
        new_cur_var == old_cur_var
    } else {
        old_bound.is_none()
            && match new_bound {
                None => false,
                Some(flb) =>
                    flb.var_idx == old_cur_var
                    && (old_cur_var as int) < 65535
                    && new_cur_var == (old_cur_var + 1) as u16
                    && (bctx.num_entry_vars as int) <= (flb.var_idx as int)
                    && (flb.var_idx as int) - (bctx.num_entry_vars as int) < bctx.fresh_vars@.len()
                    && (match bctx.fresh_vars@[(flb.var_idx - bctx.num_entry_vars) as int] {
                        FreshVarDecl::Unconstrained => flb.inv_idx.is_none(),
                        FreshVarDecl::RegionInv { inv_idx, var_node, .. } =>
                            flb.inv_idx == Some(inv_idx) && flb.var_node == var_node,
                    })
                    && spec_bound_load_valid(
                        nodes, regions, rdata_base, rdata, steps, overrides, bctx.region_invs@, flb,
                    ),
            }
    }
}

/// Verified symbolic memory read producing an `AbsWord` whose instantiation subsumes `spec_read_mem_rel`
/// (and optionally binding one fresh public variable from `bctx.fresh_vars` on `PubUnknown` / `StridedPubPrefix`).
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
pub fn read_mem_abs_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    w: Width,
    mc: &MemAccessCert,
) -> (out: Option<AbsWord>)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
        (mc.addr_node as usize) < nodes.len(),
        (mc.region_idx as usize) < regions.len(),
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *mc, env),
    ensures
        match out {
            None => true,
            Some(aw) => (
                spec_abs_word_wf(aw, nodes@.len() as int)
                && (*final(bound_load) != *old(bound_load) ==> match *final(bound_load) {
                    Some(flb) => flb.region_idx == mc.region_idx && flb.addr_node == mc.addr_node && flb.width == w,
                    None => false,
                })
                && spec_load_bind_step_ok(
                    nodes@, regions@, rdata_base, rdata@, steps@,
                    overrides@.subrange(0, ov_len as int),
                    bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
                )
                && (forall|env: PubEnv, regs: Seq<AbsByte>, sf: SymFlags, rip: u64|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_fresh_load_env_ok(
                            nodes@, regions@, overrides@.subrange(0, ov_len as int), *final(bound_load), env,
                        )
                    ==> ({
                        let ea = #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let rel = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, regs, sf, rip, overrides@.subrange(0, ov_len as int), env,
                        );
                        spec_read_mem_rel(rel, ea, w).is_some()
                            && (forall|k: int| 0 <= k < 8 ==>
                                sec_byte_subsumes(
                                    #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                                    spec_read_mem_rel(rel, ea, w).unwrap().bytes[k],
                                ))
                    }))
            ),
        },
{
    let r_idx = mc.region_idx;
    let reg = regions[r_idx as usize];
    let wb = w.byte_len();

    proof {
        assert(spec_region_wf(reg, nodes@.len() as int));
    }

    // Case 1: `ImageRdata` at constant offset -> fold concrete `.rdata` bytes directly!
    if let (RegionKind::ImageRdata, Some(c_off)) = (reg.kind, mc.const_off) {
        if let (SymNode::Const(cb), SymNode::Const(cl)) =
            (nodes[reg.base_node as usize], nodes[reg.len_node as usize])
        {
            let c_off_u64 = c_off as u64;
            if cb >= rdata_base
                && cb - rdata_base <= (rdata.len() as u64)
                && c_off_u64 <= cl
                && cl - c_off_u64 >= (wb as u64)
                && (c_off as usize) <= rdata.len()
                && ((cb - rdata_base) as usize) <= rdata.len() - (c_off as usize)
                && rdata.len() - (((cb - rdata_base) as usize) + (c_off as usize)) >= wb
            {
                let co = ((cb - rdata_base) as usize) + (c_off as usize);
                let aw = AbsWord {
                    bytes: [
                        AbsByte::Const(rdata[co]),
                        if wb >= 2 { AbsByte::Const(rdata[co + 1]) } else { AbsByte::Const(0) },
                        if wb >= 4 { AbsByte::Const(rdata[co + 2]) } else { AbsByte::Const(0) },
                        if wb >= 4 { AbsByte::Const(rdata[co + 3]) } else { AbsByte::Const(0) },
                        if wb >= 8 { AbsByte::Const(rdata[co + 4]) } else { AbsByte::Const(0) },
                        if wb >= 8 { AbsByte::Const(rdata[co + 5]) } else { AbsByte::Const(0) },
                        if wb >= 8 { AbsByte::Const(rdata[co + 6]) } else { AbsByte::Const(0) },
                        if wb >= 8 { AbsByte::Const(rdata[co + 7]) } else { AbsByte::Const(0) },
                    ],
                };
                proof {
                    let ovs = overrides@.subrange(0, ov_len as int);
                    assert forall|env: PubEnv, regs: Seq<AbsByte>, sf: SymFlags, rip: u64|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                            && spec_fresh_load_env_ok(nodes@, regions@, ovs, *final(bound_load), env)
                        implies ({
                            let ea = #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env);
                            let rel = #[trigger] spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                            spec_read_mem_rel(rel, ea, w).is_some()
                                && (forall|k: int| 0 <= k < 8 ==>
                                    sec_byte_subsumes(
                                        #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                                        spec_read_mem_rel(rel, ea, w).unwrap().bytes[k],
                                    ))
                        })
                    by {
                        assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                        lemma_eval_const_node(nodes@, reg.base_node as nat, cb, env);
                        lemma_eval_const_node(nodes@, reg.len_node as nat, cl, env);
                        let rbase = spec_region_base(nodes@, reg, env);
                        let rlen = spec_region_len(nodes@, reg, env);
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let rel = spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                        reveal(spec_read_mem_rel);
                        assert(regions@[r_idx as int] == reg);
                        assert forall|k: int| 0 <= k < w.spec_bytes() implies (
                            #[trigger] rel.mem_readable[(ea + k) as u64]
                            && rel.mem[(ea + k) as u64] == SecByte::Public(rdata@[(co as int) + k])
                        ) by {
                            let ak = (ea + k) as u64;
                            lemma_all_u64_contains(ak);
                            assert(spec_region_contains(rbase, rlen, ak));
                            assert(spec_region_addr_readable(nodes@, regions@, env, ak));
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, ovs, env, r_idx as int, ak, 0);
                            assert((ak as int) == (rdata_base as int) + ((co as int) + k));
                            assert(ak == (rdata_base + ((co as int) + k)) as u64);
                            assert(env.pub_mem[ak] == rdata@[(co as int) + k]);
                        };
                        lemma_trigger_mem_readable_8(rel.mem_readable, ea, w);
                    };
                }
                return Some(aw);
            }
        }
    }

    // Case 2: `ImageRdata | PublicRo` with `load_pub_node == Some(lp)` -> `SymNode::LoadPub`.
    if region_is_pub_ro_exec(reg.kind) {
        if let Some(lp) = mc.load_pub_node {
            if (lp as usize) >= nodes.len()
                || !sym_node_eq(nodes[lp as usize], SymNode::LoadPub { addr: mc.addr_node, w })
            {
                return None;
            }
            let aw = word_from_node_width_abs(lp, w, nodes.len());
            proof {
                let ovs = overrides@.subrange(0, ov_len as int);
                assert(spec_node_wf(nodes@[lp as int], lp as int, num_vars as int));
                assert forall|env: PubEnv, regs: Seq<AbsByte>, sf: SymFlags, rip: u64|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_fresh_load_env_ok(nodes@, regions@, ovs, *final(bound_load), env)
                    implies ({
                        let ea = #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let rel = #[trigger] spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                        spec_read_mem_rel(rel, ea, w).is_some()
                            && (forall|k: int| 0 <= k < 8 ==>
                                sec_byte_subsumes(
                                    #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                                    spec_read_mem_rel(rel, ea, w).unwrap().bytes[k],
                                ))
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rel = spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                    reveal(spec_read_mem_rel);
                    reveal(spec_eval_node);
                    reveal(spec_pack_pub_mem);
                    assert(regions@[r_idx as int] == reg);
                    assert forall|k: int| 0 <= k < w.spec_bytes() implies (
                        #[trigger] rel.mem_readable[(ea + k) as u64]
                        && rel.mem[(ea + k) as u64] == SecByte::Public(env.pub_mem[(ea + k) as u64])
                        && ea.wrapping_add(k as u64) == ((ea + k) as u64)
                    ) by {
                        let ak = (ea + k) as u64;
                        lemma_all_u64_contains(ak);
                        assert(spec_region_contains(rbase, rlen, ak));
                        assert(spec_region_addr_readable(nodes@, regions@, env, ak));
                        lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, ovs, env, r_idx as int, ak, 0);
                    };
                    lemma_trigger_mem_readable_8(rel.mem_readable, ea, w);
                    let b0 = env.pub_mem[ea];
                    let b1 = if w.spec_bytes() >= 2 { env.pub_mem[(ea + 1) as u64] } else { 0u8 };
                    let b2 = if w.spec_bytes() >= 4 { env.pub_mem[(ea + 2) as u64] } else { 0u8 };
                    let b3 = if w.spec_bytes() >= 4 { env.pub_mem[(ea + 3) as u64] } else { 0u8 };
                    let b4 = if w.spec_bytes() >= 8 { env.pub_mem[(ea + 4) as u64] } else { 0u8 };
                    let b5 = if w.spec_bytes() >= 8 { env.pub_mem[(ea + 5) as u64] } else { 0u8 };
                    let b6 = if w.spec_bytes() >= 8 { env.pub_mem[(ea + 6) as u64] } else { 0u8 };
                    let b7 = if w.spec_bytes() >= 8 { env.pub_mem[(ea + 7) as u64] } else { 0u8 };
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
                };
            }
            return Some(aw);
        }
    }

    // Case 3: `StackRetAddr { ret_node }` with `w == W64 && const_off == Some(0)`.
    if let (RegionKind::StackRetAddr { ret_node }, Width::W64, Some(0u32)) = (reg.kind, w, mc.const_off) {
        let aw = word_from_node_abs(ret_node, nodes.len());
        proof {
            let ovs = overrides@.subrange(0, ov_len as int);
            assert forall|env: PubEnv, regs: Seq<AbsByte>, sf: SymFlags, rip: u64|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_fresh_load_env_ok(nodes@, regions@, ovs, *final(bound_load), env)
                implies ({
                    let ea = #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rel = #[trigger] spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                    spec_read_mem_rel(rel, ea, Width::W64).is_some()
                        && (forall|k: int| 0 <= k < 8 ==>
                            sec_byte_subsumes(
                                #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                                spec_read_mem_rel(rel, ea, Width::W64).unwrap().bytes[k],
                            ))
                })
            by {
                assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                let rbase = spec_region_base(nodes@, reg, env);
                let rlen = spec_region_len(nodes@, reg, env);
                let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                let rel = spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                reveal(spec_read_mem_rel);
                assert(regions@[r_idx as int] == reg);
                assert forall|k: int| 0 <= k < 8 implies (
                    #[trigger] rel.mem_readable[(ea + k) as u64]
                    && rel.mem[(ea + k) as u64]
                        == SecByte::Public(spec_extract_byte(spec_eval_node(nodes@, ret_node as nat, env), k))
                ) by {
                    let ak = (ea + k) as u64;
                    lemma_all_u64_contains(ak);
                    assert(spec_region_contains(rbase, rlen, ak));
                    assert(spec_region_addr_readable(nodes@, regions@, env, ak));
                    lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, ovs, env, r_idx as int, ak, 0);
                    assert((ak as int) - (rbase as int) == k);
                };
                lemma_trigger_mem_readable_8(rel.mem_readable, ea, Width::W64);
            };
        }
        return Some(aw);
    }

    // Case 4a / 4b: `StackFrame | StackArgRo | BufferRw`.
    if region_uses_overrides_exec(reg.kind) {
        if let Some(vn) = mc.load_pub_node {
            // Case 4b: Bind fresh public variable `fv = *cur_var` for a default-public load!
            if bound_load.is_some() {
                return None;
            }
            let fv = *cur_var;
            if fv < bctx.num_entry_vars || fv >= num_vars || fv == 65535 {
                return None;
            }
            let fi = (fv - bctx.num_entry_vars) as usize;
            if fi >= bctx.fresh_vars.len() {
                return None;
            }
            if (vn as usize) >= nodes.len() || !sym_node_eq(nodes[vn as usize], SymNode::Var(fv)) {
                return None;
            }
            let pub_bytes_ok = match mc.const_off {
                Some(c_off) => {
                    c_off <= u32::MAX - 8
                        && check_region_default_is_pub(reg.default_class, c_off)
                        && (wb < 2 || check_region_default_is_pub(reg.default_class, c_off + 1))
                        && (wb < 4 || (
                            check_region_default_is_pub(reg.default_class, c_off + 2)
                            && check_region_default_is_pub(reg.default_class, c_off + 3)
                        ))
                        && (wb < 8 || (
                            check_region_default_is_pub(reg.default_class, c_off + 4)
                            && check_region_default_is_pub(reg.default_class, c_off + 5)
                            && check_region_default_is_pub(reg.default_class, c_off + 6)
                            && check_region_default_is_pub(reg.default_class, c_off + 7)
                        ))
                }
                None => match reg.default_class {
                    RegionDefault::PubUnknown => true,
                    RegionDefault::StridedPubPrefix { stride, pub_prefix_len } => match mc.stride_slot {
                        Some(ss) =>
                            ss.stride == stride
                            && stride > 0
                            && (ss.start_off % stride) == 0
                            && (ss.field_off as u64) + (wb as u64) <= (pub_prefix_len as u64),
                        None => false,
                    },
                    RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } => match mc.stride_slot {
                        Some(ss) =>
                            ss.stride == stride
                            && stride > 0
                            && (ss.start_off % stride) == 0
                            && (ss.field_off as u64) + (wb as u64) <= (stride as u64)
                            && check_range_disjoint_secret_ranges(
                                num_ranges,
                                ranges,
                                ss.field_off as u64,
                                (ss.field_off as u64) + (wb as u64),
                            ),
                        None => match mc.sub_range {
                            Some(sr) =>
                                stride > 0
                                && sr.lo < sr.hi
                                && ((sr.lo as u64) / (stride as u64)) == (((sr.hi - 1) as u64) / (stride as u64))
                                && check_range_disjoint_secret_ranges(
                                    num_ranges,
                                    ranges,
                                    (sr.lo as u64) % (stride as u64),
                                    (((sr.hi - 1) as u64) % (stride as u64)) + 1,
                                ),
                            None => false,
                        },
                    },
                    RegionDefault::Secret => false,
                },
            };
            if !pub_bytes_ok {
                return None;
            }

            let inv_idx_out: Option<u8> = match bctx.fresh_vars[fi] {
                FreshVarDecl::Unconstrained => None,
                FreshVarDecl::RegionInv { inv_idx, var_node, .. } => {
                    if var_node != vn || (inv_idx as usize) >= bctx.region_invs.len() {
                        return None;
                    }
                    let inv = bctx.region_invs[inv_idx as usize];
                    proof {
                        assert(spec_region_inv_basic_wf(inv, regions@, nodes@));
                    }
                    if inv.region_idx != r_idx || !width_eq_exec(inv.width_exec(), w) {
                        return None;
                    }
                    let slot_ok = match mc.const_off {
                        Some(c_off) =>
                            inv.start_off <= c_off
                            && (c_off as u64) + (wb as u64) <= (inv.end_off as u64)
                            && ((c_off - inv.start_off) % inv.stride) == inv.field_off,
                        None => match mc.stride_slot {
                            Some(ss) => {
                                proof {
                                    assert((ss.max_count as u128) * (ss.stride as u128) <= 0xffff_ffffu128 * 0xffff_ffffu128)
                                        by (nonlinear_arith)
                                        requires ss.max_count <= 0xffff_ffffu32, ss.stride <= 0xffff_ffffu32;
                                }
                                let end_span = (ss.start_off as u128) + (ss.max_count as u128) * (ss.stride as u128);
                                ss.start_off == inv.start_off
                                    && ss.stride == inv.stride
                                    && ss.field_off == inv.field_off
                                    && end_span <= (inv.end_off as u128)
                            }
                            None => false,
                        },
                    };
                    if !slot_ok {
                        return None;
                    }
                    Some(inv_idx)
                }
            };

            let flb = FreshLoadBind {
                var_idx: fv,
                var_node: vn,
                addr_node: mc.addr_node,
                region_idx: r_idx,
                width: w,
                inv_idx: inv_idx_out,
            };
            *bound_load = Some(flb);
            *cur_var = fv + 1;
            let aw = word_from_node_width_abs(vn, w, nodes.len());

            proof {
                let ovs = overrides@.subrange(0, ov_len as int);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies ({
                        let rbase = spec_region_base(nodes@, reg, env);
                        let rlen = spec_region_len(nodes@, reg, env);
                        let ea = #[trigger] spec_eval_node(nodes@, flb.addr_node as nat, env);
                        (ea as int) + flb.width.spec_bytes() <= (u64::MAX as int) + 1
                            && (forall|k: int| 0 <= k < flb.width.spec_bytes() ==> (
                                spec_region_contains(rbase, rlen, #[trigger] ((ea + k) as u64))
                                && ({
                                    let sb = spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + k) as u64, 0);
                                    sb == SecByte::Public(spec_pub_byte_or_zero(sb))
                                })
                            ))
                            && (match flb.inv_idx {
                                None => true,
                                Some(ii) =>
                                    (ii as int) < bctx.region_invs@.len()
                                    && bctx.region_invs@[ii as int].region_idx == flb.region_idx
                                    && bctx.region_invs@[ii as int].spec_width() == flb.width
                                    && spec_inv_slot_active(bctx.region_invs@[ii as int], rlen, (ea as int) - (rbase as int)),
                            })
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                    assert(regions@[r_idx as int] == reg);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let off = (ea as int) - (rbase as int);
                    assert(spec_region_contains(rbase, rlen, (ea + 0) as u64));
                    assert((ea + 0) as u64 == ea);
                    assert(off >= 0);
                    let last_k = w.spec_bytes() - 1;
                    assert(spec_region_contains(rbase, rlen, (ea + last_k) as u64));
                    assert(((ea + last_k) as u64) as int == (ea as int) + last_k);
                    assert(off + w.spec_bytes() <= (rlen as int));

                    assert forall|k: int| 0 <= k < w.spec_bytes() implies (
                        spec_region_contains(rbase, rlen, #[trigger] ((ea + k) as u64))
                        && ({
                            let sb = spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + k) as u64, 0);
                            sb == SecByte::Public(spec_pub_byte_or_zero(sb))
                        })
                    ) by {
                        let ak = (ea + k) as u64;
                        assert((ak as int) - (rbase as int) == off + k);
                        lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, ovs, env, r_idx as int, ak, 0);
                        match mc.const_off {
                            Some(c_off) => {
                                assert(off + k == (c_off as int) + k);
                                if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {}
                                else if k == 4 {} else if k == 5 {} else if k == 6 {} else {}
                                assert(spec_region_default_is_pub(reg.default_class, off + k));
                            }
                            None => match reg.default_class {
                                RegionDefault::PubUnknown => {
                                    assert(spec_region_default_is_pub(reg.default_class, off + k));
                                }
                                RegionDefault::StridedPubPrefix { stride, pub_prefix_len } => {
                                    let ss = mc.stride_slot.unwrap();
                                    let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                        && (#[trigger] (q * (ss.stride as int)))
                                            == off - (ss.start_off as int) - (ss.field_off as int);
                                    assert(off + k == (ss.start_off as int) + q * (stride as int) + ((ss.field_off as int) + k));
                                    assert(0 <= (ss.field_off as int) + k && (ss.field_off as int) + k < (pub_prefix_len as int));
                                    lemma_aligned_start_stride_mod(ss.start_off, q, stride, (ss.field_off as int) + k);
                                    assert(spec_region_default_is_pub(reg.default_class, off + k));
                                }
                                RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } => {
                                    if let Some(ss) = mc.stride_slot {
                                        let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                            && (#[trigger] (q * (ss.stride as int)))
                                                == off - (ss.start_off as int) - (ss.field_off as int);
                                        assert(off + k == (ss.start_off as int) + q * (stride as int) + ((ss.field_off as int) + k));
                                        assert(0 <= (ss.field_off as int) + k && (ss.field_off as int) + k < (stride as int));
                                        lemma_aligned_start_stride_mod(ss.start_off, q, stride, (ss.field_off as int) + k);
                                        assert((off + k) % (stride as int) == (ss.field_off as int) + k);
                                        lemma_range_disjoint_implies_not_in_secret_ranges(
                                            num_ranges,
                                            ranges,
                                            ss.field_off as int,
                                            (ss.field_off as int) + (wb as int),
                                            (ss.field_off as int) + k,
                                        );
                                        assert(!spec_in_secret_ranges(num_ranges, ranges, (off + k) % (stride as int)));
                                        assert(spec_region_default_is_pub(reg.default_class, off + k));
                                    } else {
                                        let sr = mc.sub_range.unwrap();
                                        lemma_same_stride_slot_mod(sr.lo as int, sr.hi as int, stride as int, off + k);
                                        lemma_range_disjoint_implies_not_in_secret_ranges(
                                            num_ranges,
                                            ranges,
                                            (sr.lo as int) % (stride as int),
                                            (((sr.hi as int) - 1) % (stride as int)) + 1,
                                            (off + k) % (stride as int),
                                        );
                                        assert(!spec_in_secret_ranges(num_ranges, ranges, (off + k) % (stride as int)));
                                        assert(spec_region_default_is_pub(reg.default_class, off + k));
                                    }
                                }
                                RegionDefault::Secret => {}
                            },
                        }
                        lemma_region_one_byte_default_pub_is_public(nodes@, regions@, r_idx, ovs, env, ak);
                    };

                    if let Some(ii) = flb.inv_idx {
                        let inv = bctx.region_invs@[ii as int];
                        assert(spec_region_inv_basic_wf(inv, regions@, nodes@));
                        match mc.const_off {
                            Some(c_off) => {
                                assert(off == (c_off as int));
                                assert(((c_off as int) - (inv.start_off as int)) % (inv.stride as int) == (off - (inv.start_off as int)) % (inv.stride as int));
                            }
                            None => {
                                let ss = mc.stride_slot.unwrap();
                                let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                    && (#[trigger] (q * (ss.stride as int)))
                                        == off - (ss.start_off as int) - (ss.field_off as int);
                                assert(off - (inv.start_off as int) == q * (inv.stride as int) + (inv.field_off as int));
                                lemma_stride_slot_mod(q, inv.stride as int, inv.field_off as int);
                                vstd::arithmetic::mul::lemma_mul_inequality(0, q, inv.stride as int);
                                assert(q * (inv.stride as int) >= 0);
                                assert(q + 1 <= (ss.max_count as int));
                                vstd::arithmetic::mul::lemma_mul_inequality(q + 1, ss.max_count as int, inv.stride as int);
                                vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(inv.stride as int, q, 1);
                                assert(q * (inv.stride as int) + (inv.stride as int) <= (ss.max_count as int) * (inv.stride as int));
                                assert(off + inv.spec_slot_bytes() <= (inv.end_off as int));
                            }
                        }
                    }
                };

                assert forall|env: PubEnv, regs: Seq<AbsByte>, sf: SymFlags, rip: u64|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_fresh_load_env_ok(nodes@, regions@, ovs, *final(bound_load), env)
                    implies ({
                        let ea = #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let rel = #[trigger] spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                        spec_read_mem_rel(rel, ea, w).is_some()
                            && (forall|k: int| 0 <= k < 8 ==>
                                sec_byte_subsumes(
                                    #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                                    spec_read_mem_rel(rel, ea, w).unwrap().bytes[k],
                                ))
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rel = spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                    reveal(spec_read_mem_rel);
                    reveal(spec_eval_node);
                    assert(spec_eval_node(nodes@, vn as nat, env) == env.vars[fv as int]);
                    assert(env.vars[fv as int] == spec_mem_pub_word_at(nodes@, regions@, ovs, env, ea, w));
                    assert forall|k: int| 0 <= k < w.spec_bytes() implies (
                        #[trigger] rel.mem_readable[(ea + k) as u64]
                        && rel.mem[(ea + k) as u64]
                            == SecByte::Public(spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + k) as u64, 0)))
                    ) by {
                        let ak = (ea + k) as u64;
                        lemma_all_u64_contains(ak);
                        assert(spec_region_contains(rbase, rlen, ak));
                        assert(spec_region_addr_readable(nodes@, regions@, env, ak));
                    };
                    lemma_trigger_mem_readable_8(rel.mem_readable, ea, w);
                    let nb = w.spec_bytes();
                    assert((ea + 0) as u64 == ea);
                    let b0 = spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, ea, 0));
                    let b1 = if nb >= 2 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + 1) as u64, 0)) } else { 0u8 };
                    let b2 = if nb >= 4 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + 2) as u64, 0)) } else { 0u8 };
                    let b3 = if nb >= 4 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + 3) as u64, 0)) } else { 0u8 };
                    let b4 = if nb >= 8 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + 4) as u64, 0)) } else { 0u8 };
                    let b5 = if nb >= 8 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + 5) as u64, 0)) } else { 0u8 };
                    let b6 = if nb >= 8 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + 6) as u64, 0)) } else { 0u8 };
                    let b7 = if nb >= 8 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes@, regions@, ovs, env, (ea + 7) as u64, 0)) } else { 0u8 };
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
                };
            }
            return Some(aw);
        }

        // Case 4a: `const_off == Some(c_off)` with `load_pub_node == None` -> lookup byte overrides directly.
        if let Some(c_off) = mc.const_off {
            if c_off <= u32::MAX - 8 {
                let b0 = lookup_override_abs_exec(overrides, ov_len, r_idx, c_off);
                let b1 = if wb >= 2 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 1) } else { AbsByte::Const(0) };
                let b2 = if wb >= 4 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 2) } else { AbsByte::Const(0) };
                let b3 = if wb >= 4 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 3) } else { AbsByte::Const(0) };
                let b4 = if wb >= 8 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 4) } else { AbsByte::Const(0) };
                let b5 = if wb >= 8 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 5) } else { AbsByte::Const(0) };
                let b6 = if wb >= 8 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 6) } else { AbsByte::Const(0) };
                let b7 = if wb >= 8 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 7) } else { AbsByte::Const(0) };
                let aw = AbsWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] };
                proof {
                    let ovs = overrides@.subrange(0, ov_len as int);
                    lemma_lookup_override_wf(ovs, regions@.len() as int, nodes@.len() as int, r_idx, c_off as int);
                    lemma_lookup_override_wf(ovs, regions@.len() as int, nodes@.len() as int, r_idx, (c_off as int) + 1);
                    lemma_lookup_override_wf(ovs, regions@.len() as int, nodes@.len() as int, r_idx, (c_off as int) + 2);
                    lemma_lookup_override_wf(ovs, regions@.len() as int, nodes@.len() as int, r_idx, (c_off as int) + 3);
                    lemma_lookup_override_wf(ovs, regions@.len() as int, nodes@.len() as int, r_idx, (c_off as int) + 4);
                    lemma_lookup_override_wf(ovs, regions@.len() as int, nodes@.len() as int, r_idx, (c_off as int) + 5);
                    lemma_lookup_override_wf(ovs, regions@.len() as int, nodes@.len() as int, r_idx, (c_off as int) + 6);
                    lemma_lookup_override_wf(ovs, regions@.len() as int, nodes@.len() as int, r_idx, (c_off as int) + 7);
                    assert forall|env: PubEnv, regs: Seq<AbsByte>, sf: SymFlags, rip: u64|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                            && spec_fresh_load_env_ok(nodes@, regions@, ovs, *final(bound_load), env)
                        implies ({
                            let ea = #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env);
                            let rel = #[trigger] spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                            spec_read_mem_rel(rel, ea, w).is_some()
                                && (forall|k: int| 0 <= k < 8 ==>
                                    sec_byte_subsumes(
                                        #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                                        spec_read_mem_rel(rel, ea, w).unwrap().bytes[k],
                                    ))
                        })
                    by {
                        assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                        let rbase = spec_region_base(nodes@, reg, env);
                        let rlen = spec_region_len(nodes@, reg, env);
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let rel = spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                        reveal(spec_read_mem_rel);
                        assert(regions@[r_idx as int] == reg);
                        assert forall|k: int| 0 <= k < w.spec_bytes() implies (
                            #[trigger] rel.mem_readable[(ea + k) as u64]
                            && sec_byte_subsumes(
                                spec_instantiate_byte(nodes@, spec_lookup_override_abs(ovs, r_idx, (c_off as int) + k), env),
                                rel.mem[(ea + k) as u64],
                            )
                        ) by {
                            let ak = (ea + k) as u64;
                            lemma_all_u64_contains(ak);
                            assert(spec_region_contains(rbase, rlen, ak));
                            assert(spec_region_addr_readable(nodes@, regions@, env, ak));
                            lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, ovs, env, r_idx as int, ak, 0);
                            assert((ak as int) - (rbase as int) == (c_off as int) + k);
                            lemma_lookup_override_opt_vs_abs(ovs, r_idx, (c_off as int) + k);
                        };
                        lemma_trigger_mem_readable_8(rel.mem_readable, ea, w);
                    };
                }
                return Some(aw);
            }
        }
    }

    // Case 5: Conservative `Secret` read (rejected only if `load_pub_node` was requested).
    if mc.load_pub_node.is_some() {
        return None;
    }
    let aw = word_secret_width_abs(w);
    proof {
        let ovs = overrides@.subrange(0, ov_len as int);
        assert forall|env: PubEnv, regs: Seq<AbsByte>, sf: SymFlags, rip: u64|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_fresh_load_env_ok(nodes@, regions@, ovs, *final(bound_load), env)
            implies ({
                let ea = #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env);
                let rel = #[trigger] spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
                spec_read_mem_rel(rel, ea, w).is_some()
                    && (forall|k: int| 0 <= k < 8 ==>
                        sec_byte_subsumes(
                            #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                            spec_read_mem_rel(rel, ea, w).unwrap().bytes[k],
                        ))
            })
        by {
            assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
            let rbase = spec_region_base(nodes@, reg, env);
            let rlen = spec_region_len(nodes@, reg, env);
            let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
            let rel = spec_instantiate_rel(nodes@, regions@, regs, sf, rip, ovs, env);
            reveal(spec_read_mem_rel);
            assert(regions@[r_idx as int] == reg);
            assert forall|k: int| 0 <= k < w.spec_bytes() implies #[trigger] rel.mem_readable[(ea + k) as u64] by {
                let ak = (ea + k) as u64;
                lemma_all_u64_contains(ak);
                assert(spec_region_contains(rbase, rlen, ak));
                assert(spec_region_addr_readable(nodes@, regions@, env, ak));
            };
            assert((ea + 0) as u64 == ea);
            let rsw = spec_read_mem_rel(rel, ea, w).unwrap();
            assert forall|k: int| 0 <= k < 8 implies
                sec_byte_subsumes(#[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k], rsw.bytes[k])
            by {};
        };
    }
    Some(aw)
}

pub proof fn lemma_lookup_override_wf(
    ovs: Seq<TrackedMemByte>,
    num_regions: int,
    num_nodes: int,
    r_idx: u8,
    off: int,
)
    requires
        spec_overrides_wf(ovs, num_regions, num_nodes),
    ensures
        spec_abs_byte_wf(spec_lookup_override_abs(ovs, r_idx, off), num_nodes),
    decreases ovs.len(),
{
    if ovs.len() > 0 {
        let last_i = ovs.len() - 1;
        assert(spec_override_wf(ovs[last_i], num_regions, num_nodes));
        if !(ovs[last_i].region_idx == r_idx && (ovs[last_i].off as int) == off) {
            assert forall|i: int| 0 <= i < ovs.drop_last().len() implies
                #[trigger] spec_override_wf(ovs.drop_last()[i], num_regions, num_nodes)
            by {
                assert(ovs.drop_last()[i] == ovs[i]);
            };
            lemma_lookup_override_wf(ovs.drop_last(), num_regions, num_nodes, r_idx, off);
        }
    }
}

proof fn lemma_lookup_override_opt_snoc(
    ovs: Seq<TrackedMemByte>,
    item: TrackedMemByte,
    q_r: u8,
    q_off: int,
)
    ensures
        spec_lookup_override_opt(ovs.push(item), q_r, q_off) == (
            if item.region_idx == q_r && (item.off as int) == q_off {
                Some(item.val)
            } else {
                spec_lookup_override_opt(ovs, q_r, q_off)
            }
        ),
{
    let p = ovs.push(item);
    assert(p[p.len() - 1] == item);
    assert(p.drop_last() =~= ovs);
}

/// Sets `(r_idx, target_off) -> new_val` in `overrides[0 .. *ov_len]`, updating in place if
/// present so repeated writes in loops never grow `*ov_len` unboundedly.
pub fn set_override_byte_exec(
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    r_idx: u8,
    target_off: u32,
    new_val: AbsByte,
    Ghost(regions): Ghost<Seq<MemRegionSpec>>,
    Ghost(num_nodes): Ghost<int>,
) -> (ok: bool)
    requires
        *old(ov_len) <= old(overrides)@.len(),
        (r_idx as int) < regions.len(),
        !regions[r_idx as int].is_dma,
        spec_region_default_is_pub(regions[r_idx as int].default_class, target_off as int)
            ==> spec_abs_byte_is_pub(new_val),
        spec_abs_byte_wf(new_val, num_nodes),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions.len() as int, num_nodes),
        spec_overrides_default_compat(regions, old(overrides)@.subrange(0, *old(ov_len) as int)),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        *old(ov_len) < old(overrides)@.len() ==> ok,
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && *final(ov_len) <= *old(ov_len) + 1
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions.len() as int, num_nodes)
            && spec_overrides_default_compat(regions, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_lookup_override_opt(
                final(overrides)@.subrange(0, *final(ov_len) as int),
                r_idx,
                target_off as int,
            ) == Some(new_val)
            && (forall|qr: u8, qo: int|
                !(qr == r_idx && qo == (target_off as int)) ==>
                    #[trigger] spec_lookup_override_opt(
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        qr,
                        qo,
                    ) == spec_lookup_override_opt(
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        qr,
                        qo,
                    ))
        ),
{
    let ghost num_regions = regions.len() as int;
    let ghost orig_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
    let n = *ov_len;
    let mut found = false;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == *ov_len,
            n <= overrides@.len(),
            orig_ovs.len() == n,
            overrides@.len() == old(overrides)@.len(),
            num_regions == regions.len() as int,
            (r_idx as int) < num_regions,
            !regions[r_idx as int].is_dma,
            spec_region_default_is_pub(regions[r_idx as int].default_class, target_off as int)
                ==> spec_abs_byte_is_pub(new_val),
            spec_abs_byte_wf(new_val, num_nodes),
            spec_overrides_default_compat(regions, orig_ovs),
            forall|j: int| i <= j < n ==> overrides@[j] == #[trigger] orig_ovs[j],
            forall|j: int| 0 <= j < i ==>
                #[trigger] spec_override_wf(overrides@[j], num_regions, num_nodes),
            forall|j: int| 0 <= j < i && ((#[trigger] overrides@[j]).region_idx as int) < regions.len() ==> (
                !regions[overrides@[j].region_idx as int].is_dma
                && (spec_region_default_is_pub(regions[overrides@[j].region_idx as int].default_class, overrides@[j].off as int)
                    ==> spec_abs_byte_is_pub(overrides@[j].val))
            ),
            forall|j: int| i <= j < n ==>
                #[trigger] spec_override_wf(orig_ovs[j], num_regions, num_nodes),
            found ==> spec_lookup_override_opt(overrides@.subrange(0, i as int), r_idx, target_off as int) == Some(new_val),
            !found ==> spec_lookup_override_opt(overrides@.subrange(0, i as int), r_idx, target_off as int).is_none(),
            !found ==> orig_ovs.subrange(0, i as int) == overrides@.subrange(0, i as int),
            forall|qr: u8, qo: int|
                !(qr == r_idx && qo == (target_off as int)) ==>
                    #[trigger] spec_lookup_override_opt(overrides@.subrange(0, i as int), qr, qo)
                        == spec_lookup_override_opt(orig_ovs.subrange(0, i as int), qr, qo),
        decreases n - i,
    {
        let cur = overrides[i];
        let ghost pre_new = overrides@.subrange(0, i as int);
        let ghost pre_old = orig_ovs.subrange(0, i as int);
        proof {
            assert(orig_ovs[i as int] == cur);
            assert(spec_override_wf(orig_ovs[i as int], num_regions, num_nodes));
            assert(orig_ovs.subrange(0, (i + 1) as int) =~= pre_old.push(cur));
            lemma_lookup_override_opt_snoc(pre_old, cur, r_idx, target_off as int);
        }
        if cur.region_idx == r_idx && cur.off == target_off {
            let upd = TrackedMemByte { region_idx: r_idx, off: target_off, val: new_val };
            overrides[i] = upd;
            found = true;
            proof {
                assert(overrides@.subrange(0, (i + 1) as int) =~= pre_new.push(upd));
                lemma_lookup_override_opt_snoc(pre_new, upd, r_idx, target_off as int);
                assert forall|qr: u8, qo: int|
                    !(qr == r_idx && qo == (target_off as int))
                    implies #[trigger] spec_lookup_override_opt(overrides@.subrange(0, (i + 1) as int), qr, qo)
                        == spec_lookup_override_opt(orig_ovs.subrange(0, (i + 1) as int), qr, qo)
                by {
                    lemma_lookup_override_opt_snoc(pre_new, upd, qr, qo);
                    lemma_lookup_override_opt_snoc(pre_old, cur, qr, qo);
                };
            }
        } else {
            proof {
                assert(overrides@.subrange(0, (i + 1) as int) =~= pre_new.push(cur));
                lemma_lookup_override_opt_snoc(pre_new, cur, r_idx, target_off as int);
                if !found {
                    assert(orig_ovs.subrange(0, (i + 1) as int) =~= overrides@.subrange(0, (i + 1) as int));
                }
                assert forall|qr: u8, qo: int|
                    !(qr == r_idx && qo == (target_off as int))
                    implies #[trigger] spec_lookup_override_opt(overrides@.subrange(0, (i + 1) as int), qr, qo)
                        == spec_lookup_override_opt(orig_ovs.subrange(0, (i + 1) as int), qr, qo)
                by {
                    lemma_lookup_override_opt_snoc(pre_new, cur, qr, qo);
                    lemma_lookup_override_opt_snoc(pre_old, cur, qr, qo);
                };
            }
        }
        i += 1;
    }
    proof {
        assert(orig_ovs.subrange(0, n as int) =~= orig_ovs);
    }
    if found {
        proof {
            let post_s = overrides@.subrange(0, n as int);
            assert forall|j: int| 0 <= j < post_s.len() && ((#[trigger] post_s[j]).region_idx as int) < regions.len() implies (
                !regions[post_s[j].region_idx as int].is_dma
                && (spec_region_default_is_pub(regions[post_s[j].region_idx as int].default_class, post_s[j].off as int)
                    ==> spec_abs_byte_is_pub(post_s[j].val))
            ) by {
                assert(post_s[j] == overrides@[j]);
            };
        }
        return true;
    }
    if n >= overrides.len() {
        return false;
    }
    let upd = TrackedMemByte { region_idx: r_idx, off: target_off, val: new_val };
    let ghost pre_new = overrides@.subrange(0, n as int);
    overrides[n] = upd;
    *ov_len = n + 1;
    proof {
        let post_s = overrides@.subrange(0, (n + 1) as int);
        assert(post_s =~= pre_new.push(upd));
        lemma_lookup_override_opt_snoc(pre_new, upd, r_idx, target_off as int);
        assert forall|j: int| 0 <= j < (n + 1) as int implies
            #[trigger] spec_override_wf(post_s[j], num_regions, num_nodes)
        by {
            if j < n as int {
                assert(post_s[j] == pre_new[j]);
            }
        };
        assert forall|j: int| 0 <= j < post_s.len() && ((#[trigger] post_s[j]).region_idx as int) < regions.len() implies (
            !regions[post_s[j].region_idx as int].is_dma
            && (spec_region_default_is_pub(regions[post_s[j].region_idx as int].default_class, post_s[j].off as int)
                ==> spec_abs_byte_is_pub(post_s[j].val))
        ) by {
            if j < n as int {
                assert(post_s[j] == overrides@[j]);
            } else {
                assert(post_s[j] == upd);
            }
        };
        assert forall|qr: u8, qo: int|
            !(qr == r_idx && qo == (target_off as int))
            implies #[trigger] spec_lookup_override_opt(post_s, qr, qo)
                == spec_lookup_override_opt(orig_ovs, qr, qo)
        by {
            lemma_lookup_override_opt_snoc(pre_new, upd, qr, qo);
        };
    }
    true
}

/// Removes all override entries for `(r_idx, off)` with `sub_lo <= off < sub_hi`
/// (use `sub_lo = 0, sub_hi = (u32::MAX as u64) + 1` to wipe an entire region).
pub fn wipe_region_subrange_exec(
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    r_idx: u8,
    sub_lo: u64,
    sub_hi: u64,
    Ghost(regions): Ghost<Seq<MemRegionSpec>>,
    Ghost(num_nodes): Ghost<int>,
)
    requires
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions.len() as int, num_nodes),
        spec_overrides_default_compat(regions, old(overrides)@.subrange(0, *old(ov_len) as int)),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        *final(ov_len) <= *old(ov_len),
        spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions.len() as int, num_nodes),
        spec_overrides_default_compat(regions, final(overrides)@.subrange(0, *final(ov_len) as int)),
        forall|qo: int| (sub_lo as int) <= qo && qo < (sub_hi as int) ==>
            (#[trigger] spec_lookup_override_opt(
                final(overrides)@.subrange(0, *final(ov_len) as int),
                r_idx,
                qo,
            )).is_none(),
        forall|qr: u8, qo: int|
            !(qr == r_idx && (sub_lo as int) <= qo && qo < (sub_hi as int)) ==>
                #[trigger] spec_lookup_override_opt(
                    final(overrides)@.subrange(0, *final(ov_len) as int),
                    qr,
                    qo,
                ) == spec_lookup_override_opt(
                    old(overrides)@.subrange(0, *old(ov_len) as int),
                    qr,
                    qo,
                ),
{
    let ghost num_regions = regions.len() as int;
    let ghost orig_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
    let n = *ov_len;
    let mut dst: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= dst <= i <= n,
            n <= overrides@.len(),
            orig_ovs.len() == n,
            num_regions == regions.len() as int,
            overrides@.len() == old(overrides)@.len(),
            spec_overrides_default_compat(regions, orig_ovs),
            forall|j: int| i <= j < n ==> overrides@[j] == #[trigger] orig_ovs[j],
            forall|j: int| 0 <= j < dst ==>
                #[trigger] spec_override_wf(overrides@[j], num_regions, num_nodes),
            forall|j: int| 0 <= j < dst && ((#[trigger] overrides@[j]).region_idx as int) < regions.len() ==> (
                !regions[overrides@[j].region_idx as int].is_dma
                && (spec_region_default_is_pub(regions[overrides@[j].region_idx as int].default_class, overrides@[j].off as int)
                    ==> spec_abs_byte_is_pub(overrides@[j].val))
            ),
            forall|j: int| i <= j < n ==>
                #[trigger] spec_override_wf(orig_ovs[j], num_regions, num_nodes),
            forall|qo: int| (sub_lo as int) <= qo && qo < (sub_hi as int) ==>
                (#[trigger] spec_lookup_override_opt(overrides@.subrange(0, dst as int), r_idx, qo)).is_none(),
            forall|qr: u8, qo: int|
                !(qr == r_idx && (sub_lo as int) <= qo && qo < (sub_hi as int)) ==>
                    #[trigger] spec_lookup_override_opt(overrides@.subrange(0, dst as int), qr, qo)
                        == spec_lookup_override_opt(orig_ovs.subrange(0, i as int), qr, qo),
        decreases n - i,
    {
        let cur = overrides[i];
        let ghost pre_dst = overrides@.subrange(0, dst as int);
        let ghost pre_old = orig_ovs.subrange(0, i as int);
        proof {
            assert(orig_ovs[i as int] == cur);
            assert(spec_override_wf(orig_ovs[i as int], num_regions, num_nodes));
            assert(orig_ovs.subrange(0, (i + 1) as int) =~= pre_old.push(cur));
        }
        let in_wipe = cur.region_idx == r_idx && (cur.off as u64) >= sub_lo && (cur.off as u64) < sub_hi;
        if !in_wipe {
            overrides[dst] = cur;
            dst += 1;
            proof {
                assert(overrides@.subrange(0, dst as int) =~= pre_dst.push(cur));
                assert forall|qo: int| (sub_lo as int) <= qo && qo < (sub_hi as int) implies
                    (#[trigger] spec_lookup_override_opt(overrides@.subrange(0, dst as int), r_idx, qo)).is_none()
                by {
                    lemma_lookup_override_opt_snoc(pre_dst, cur, r_idx, qo);
                };
                assert forall|qr: u8, qo: int|
                    !(qr == r_idx && (sub_lo as int) <= qo && qo < (sub_hi as int))
                    implies #[trigger] spec_lookup_override_opt(overrides@.subrange(0, dst as int), qr, qo)
                        == spec_lookup_override_opt(orig_ovs.subrange(0, (i + 1) as int), qr, qo)
                by {
                    lemma_lookup_override_opt_snoc(pre_dst, cur, qr, qo);
                    lemma_lookup_override_opt_snoc(pre_old, cur, qr, qo);
                };
            }
        } else {
            proof {
                assert forall|qr: u8, qo: int|
                    !(qr == r_idx && (sub_lo as int) <= qo && qo < (sub_hi as int))
                    implies #[trigger] spec_lookup_override_opt(overrides@.subrange(0, dst as int), qr, qo)
                        == spec_lookup_override_opt(orig_ovs.subrange(0, (i + 1) as int), qr, qo)
                by {
                    lemma_lookup_override_opt_snoc(pre_old, cur, qr, qo);
                };
            }
        }
        i += 1;
    }
    *ov_len = dst;
    proof {
        assert(orig_ovs.subrange(0, n as int) =~= orig_ovs);
        let post_s = overrides@.subrange(0, dst as int);
        assert forall|j: int| 0 <= j < dst as int implies
            #[trigger] spec_override_wf(post_s[j], num_regions, num_nodes)
        by {
            assert(post_s[j] == overrides@[j]);
        };
        assert forall|j: int| 0 <= j < post_s.len() && ((#[trigger] post_s[j]).region_idx as int) < regions.len() implies (
            !regions[post_s[j].region_idx as int].is_dma
            && (spec_region_default_is_pub(regions[post_s[j].region_idx as int].default_class, post_s[j].off as int)
                ==> spec_abs_byte_is_pub(post_s[j].val))
        ) by {
            assert(post_s[j] == overrides@[j]);
        };
    }
}

pub open spec fn spec_abs_word_is_pub(aw: AbsWord, w: Width) -> bool {
    forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] spec_abs_byte_is_pub(aw.bytes[k])
}

pub fn check_abs_word_is_pub(aw: AbsWord, w: Width) -> (ok: bool)
    ensures ok == spec_abs_word_is_pub(aw, w),
{
    let wb = w.byte_len();
    let ok = check_abs_byte_is_pub(aw.bytes[0])
        && (wb < 2 || check_abs_byte_is_pub(aw.bytes[1]))
        && (wb < 4 || (check_abs_byte_is_pub(aw.bytes[2]) && check_abs_byte_is_pub(aw.bytes[3])))
        && (wb < 8 || (
            check_abs_byte_is_pub(aw.bytes[4])
            && check_abs_byte_is_pub(aw.bytes[5])
            && check_abs_byte_is_pub(aw.bytes[6])
            && check_abs_byte_is_pub(aw.bytes[7])
        ));
    proof {
        if ok {
            assert forall|k: int| 0 <= k < w.spec_bytes() implies #[trigger] spec_abs_byte_is_pub(aw.bytes[k]) by {
                if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {}
                else if k == 4 {} else if k == 5 {} else if k == 6 {} else {}
            };
        } else {
            if !spec_abs_byte_is_pub(aw.bytes[0]) {
                assert(0 < w.spec_bytes());
            } else if wb >= 2 && !spec_abs_byte_is_pub(aw.bytes[1]) {
                assert(1 < w.spec_bytes());
            } else if wb >= 4 && !spec_abs_byte_is_pub(aw.bytes[2]) {
                assert(2 < w.spec_bytes());
            } else if wb >= 4 && !spec_abs_byte_is_pub(aw.bytes[3]) {
                assert(3 < w.spec_bytes());
            } else if wb >= 8 && !spec_abs_byte_is_pub(aw.bytes[4]) {
                assert(4 < w.spec_bytes());
            } else if wb >= 8 && !spec_abs_byte_is_pub(aw.bytes[5]) {
                assert(5 < w.spec_bytes());
            } else if wb >= 8 && !spec_abs_byte_is_pub(aw.bytes[6]) {
                assert(6 < w.spec_bytes());
            } else if wb >= 8 && !spec_abs_byte_is_pub(aw.bytes[7]) {
                assert(7 < w.spec_bytes());
            }
        }
    }
    ok
}

pub proof fn lemma_stride_slots_disjoint(
    q1: int,
    f1: int,
    len1: int,
    q2: int,
    f2: int,
    len2: int,
    stride: int,
)
    requires
        stride > 0,
        0 <= q1,
        0 <= q2,
        0 <= f1,
        f1 + len1 <= stride,
        0 <= f2,
        f2 + len2 <= stride,
        f1 + len1 <= f2 || f2 + len2 <= f1,
    ensures
        q1 * stride + f1 + len1 <= q2 * stride + f2
            || q2 * stride + f2 + len2 <= q1 * stride + f1,
{
    if q1 < q2 {
        assert(q1 + 1 <= q2);
        vstd::arithmetic::mul::lemma_mul_inequality(q1 + 1, q2, stride);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(stride, q1, 1);
        assert((q1 + 1) * stride == q1 * stride + stride);
        assert(q1 * stride + f1 + len1 <= q2 * stride + f2);
    } else if q2 < q1 {
        assert(q2 + 1 <= q1);
        vstd::arithmetic::mul::lemma_mul_inequality(q2 + 1, q1, stride);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(stride, q2, 1);
        assert((q2 + 1) * stride == q2 * stride + stride);
        assert(q2 * stride + f2 + len2 <= q1 * stride + f1);
    } else {
        assert(q1 == q2);
        assert(q1 * stride == q2 * stride);
    }
}

pub proof fn lemma_distinct_aligned_inv_slots_disjoint(inv: RegionValInv, off1: int, off2: int)
    requires
        inv.stride > 0,
        (inv.field_off as int) + inv.spec_slot_bytes() <= (inv.stride as int),
        (inv.start_off as int) <= off1,
        (inv.start_off as int) <= off2,
        ((off1 - (inv.start_off as int)) % (inv.stride as int)) == (inv.field_off as int),
        ((off2 - (inv.start_off as int)) % (inv.stride as int)) == (inv.field_off as int),
        off1 != off2,
    ensures
        off1 + inv.spec_slot_bytes() <= off2 || off2 + inv.spec_slot_bytes() <= off1,
{
    let s = inv.stride as int;
    let d1 = off1 - (inv.start_off as int);
    let d2 = off2 - (inv.start_off as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d1, s);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d2, s);
    let q1 = d1 / s;
    let q2 = d2 / s;
    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q1);
    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q2);
    assert(d1 == q1 * s + (inv.field_off as int));
    assert(d2 == q2 * s + (inv.field_off as int));
    if q1 < q2 {
        assert(q1 + 1 <= q2);
        vstd::arithmetic::mul::lemma_mul_inequality(q1 + 1, q2, s);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(s, q1, 1);
        assert(d1 + inv.spec_slot_bytes() <= d2);
    } else {
        assert(q2 < q1);
        assert(q2 + 1 <= q1);
        vstd::arithmetic::mul::lemma_mul_inequality(q2 + 1, q1, s);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(s, q2, 1);
        assert(d2 + inv.spec_slot_bytes() <= d1);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
#[verifier::opaque]
spec fn spec_val_inv_trigger(
    env: PubEnv,
    sw_exact: SecWord,
    param_env: Seq<u8>,
    post_mem: Map<u64, u8>,
    ea: u64,
) -> bool {
    true
}

proof fn lemma_fire_val_inv_trigger(
    env: PubEnv,
    sw_exact: SecWord,
    param_env: Seq<u8>,
    post_mem: Map<u64, u8>,
    ea: u64,
)
    ensures
        spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea),
{
    reveal(spec_val_inv_trigger);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn check_store_val_satisfies_inv(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    inv: RegionValInv,
    w: Width,
    aw: AbsWord,
    ivc_opt: Option<StoreInvValCert>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_inv_basic_wf(inv, regions@, nodes@),
        inv.spec_width() == w,
    ensures
        ok ==> (
            spec_abs_word_is_pub(aw, w)
            && (forall|env: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, post_mem: Map<u64, u8>, ea: u64|
                #![trigger spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea)]
                spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                    && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                        sec_byte_matches(sw_exact.bytes[k], param_env, #[trigger] post_mem[(ea + k) as u64]))
                ==> spec_inv_value_ok(
                    nodes@, regions@, inv, env,
                    spec_post_mem_word_concrete(post_mem, ea, w),
                ))
        ),
{
    let wb = w.byte_len();
    // Fast path 1: `aw` is an immediate constant word (`AbsByte::Const` on `0..wb`) and `inv` is `WordRange`!
    if let RegionValInvKind::WordRange { lo, hi, .. } = inv.kind {
        let b0 = aw.bytes[0];
        let b1 = if wb >= 2 { aw.bytes[1] } else { AbsByte::Const(0) };
        let b2 = if wb >= 4 { aw.bytes[2] } else { AbsByte::Const(0) };
        let b3 = if wb >= 4 { aw.bytes[3] } else { AbsByte::Const(0) };
        let b4 = if wb >= 8 { aw.bytes[4] } else { AbsByte::Const(0) };
        let b5 = if wb >= 8 { aw.bytes[5] } else { AbsByte::Const(0) };
        let b6 = if wb >= 8 { aw.bytes[6] } else { AbsByte::Const(0) };
        let b7 = if wb >= 8 { aw.bytes[7] } else { AbsByte::Const(0) };
        if let (
            AbsByte::Const(c0), AbsByte::Const(c1), AbsByte::Const(c2), AbsByte::Const(c3),
            AbsByte::Const(c4), AbsByte::Const(c5), AbsByte::Const(c6), AbsByte::Const(c7),
        ) = (b0, b1, b2, b3, b4, b5, b6, b7)
        {
            let c_word = pack_u64(c0, c1, c2, c3, c4, c5, c6, c7);
            if lo <= c_word && c_word <= hi {
                let _ = check_abs_word_is_pub(aw, w);
                proof {
                    assert(spec_abs_word_is_pub(aw, w));
                    assert forall|env: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, post_mem: Map<u64, u8>, ea: u64|
                        #![trigger spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea)]
                        spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea)
                            && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                            && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                                sec_byte_matches(sw_exact.bytes[k], param_env, #[trigger] post_mem[(ea + k) as u64]))
                        implies spec_inv_value_ok(
                            nodes@, regions@, inv, env,
                            spec_post_mem_word_concrete(post_mem, ea, w),
                        )
                    by {
                        assert((ea + 0) as u64 == ea);
                        assert(aw.bytes[0] == AbsByte::Const(c0));
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[0], sw_exact.bytes[0]));
                        assert(sec_byte_matches(sw_exact.bytes[0], param_env, post_mem[(ea + 0) as u64]));
                        assert(post_mem[ea] == c0);
                        if w.spec_bytes() >= 2 {
                            assert(aw.bytes[1] == AbsByte::Const(c1));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[1], sw_exact.bytes[1]));
                            assert(sec_byte_matches(sw_exact.bytes[1], param_env, post_mem[(ea + 1) as u64]));
                            assert(post_mem[(ea + 1) as u64] == c1);
                        }
                        if w.spec_bytes() >= 4 {
                            assert(aw.bytes[2] == AbsByte::Const(c2));
                            assert(aw.bytes[3] == AbsByte::Const(c3));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[2], sw_exact.bytes[2]));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[3], sw_exact.bytes[3]));
                            assert(sec_byte_matches(sw_exact.bytes[2], param_env, post_mem[(ea + 2) as u64]));
                            assert(sec_byte_matches(sw_exact.bytes[3], param_env, post_mem[(ea + 3) as u64]));
                            assert(post_mem[(ea + 2) as u64] == c2);
                            assert(post_mem[(ea + 3) as u64] == c3);
                        }
                        if w.spec_bytes() >= 8 {
                            assert(aw.bytes[4] == AbsByte::Const(c4));
                            assert(aw.bytes[5] == AbsByte::Const(c5));
                            assert(aw.bytes[6] == AbsByte::Const(c6));
                            assert(aw.bytes[7] == AbsByte::Const(c7));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[4], sw_exact.bytes[4]));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[5], sw_exact.bytes[5]));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[6], sw_exact.bytes[6]));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[7], sw_exact.bytes[7]));
                            assert(sec_byte_matches(sw_exact.bytes[4], param_env, post_mem[(ea + 4) as u64]));
                            assert(sec_byte_matches(sw_exact.bytes[5], param_env, post_mem[(ea + 5) as u64]));
                            assert(sec_byte_matches(sw_exact.bytes[6], param_env, post_mem[(ea + 6) as u64]));
                            assert(sec_byte_matches(sw_exact.bytes[7], param_env, post_mem[(ea + 7) as u64]));
                            assert(post_mem[(ea + 4) as u64] == c4);
                            assert(post_mem[(ea + 5) as u64] == c5);
                            assert(post_mem[(ea + 6) as u64] == c6);
                            assert(post_mem[(ea + 7) as u64] == c7);
                        }
                        assert(spec_post_mem_word_concrete(post_mem, ea, w) == c_word);
                    };
                }
                return true;
            }
        }
    }

    // Symbolic path via `StoreInvValCert`:
    let Some(ivc) = ivc_opt else { return false; };
    if (ivc.val_node as usize) >= nodes.len() {
        return false;
    }
    let expected_aw = word_from_node_width_abs(ivc.val_node, w, nodes.len());
    let aw_matches = abs_byte_eq_exec(aw.bytes[0], expected_aw.bytes[0])
        && (wb < 2 || abs_byte_eq_exec(aw.bytes[1], expected_aw.bytes[1]))
        && (wb < 4 || (abs_byte_eq_exec(aw.bytes[2], expected_aw.bytes[2]) && abs_byte_eq_exec(aw.bytes[3], expected_aw.bytes[3])))
        && (wb < 8 || (
            abs_byte_eq_exec(aw.bytes[4], expected_aw.bytes[4])
            && abs_byte_eq_exec(aw.bytes[5], expected_aw.bytes[5])
            && abs_byte_eq_exec(aw.bytes[6], expected_aw.bytes[6])
            && abs_byte_eq_exec(aw.bytes[7], expected_aw.bytes[7])
        ));
    if !aw_matches || !check_abs_word_is_pub(aw, w) {
        return false;
    }

    match inv.kind {
        RegionValInvKind::WordRange { lo, hi, .. } => {
            let lo_ok = if lo == 0 {
                true
            } else if let Some(ls) = ivc.lo_step {
                (ls as usize) < steps.len()
                    && (ivc.lo_const_node as usize) < nodes.len()
                    && sym_node_eq(nodes[ivc.lo_const_node as usize], SymNode::Const(lo))
                    && constraint_eq_exec(steps[ls as usize].out, Constraint::Ule { a: ivc.lo_const_node, b: ivc.val_node })
            } else {
                false
            };
            let hi_ok = if let Some(hs) = ivc.hi_step {
                if (hs as usize) < steps.len() && (ivc.hi_const_node as usize) < nodes.len() {
                    (sym_node_eq(nodes[ivc.hi_const_node as usize], SymNode::Const(hi))
                        && constraint_eq_exec(steps[hs as usize].out, Constraint::Ule { a: ivc.val_node, b: ivc.hi_const_node }))
                    || (hi < u64::MAX
                        && sym_node_eq(nodes[ivc.hi_const_node as usize], SymNode::Const(hi + 1))
                        && constraint_eq_exec(steps[hs as usize].out, Constraint::Ult { a: ivc.val_node, b: ivc.hi_const_node }))
                } else {
                    false
                }
            } else {
                false
            };
            if !lo_ok || !hi_ok {
                return false;
            }
            proof {
                assert forall|env: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, post_mem: Map<u64, u8>, ea: u64|
                    #![trigger spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea)]
                    spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                        && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                            sec_byte_matches(sw_exact.bytes[k], param_env, #[trigger] post_mem[(ea + k) as u64]))
                    implies spec_inv_value_ok(
                        nodes@, regions@, inv, env,
                        spec_post_mem_word_concrete(post_mem, ea, w),
                    )
                by {
                    let v = spec_eval_node(nodes@, ivc.val_node as nat, env);
                    if lo != 0 {
                        let ls = ivc.lo_step.unwrap();
                        assert(spec_eval_constraint(nodes@, steps@[ls as int].out, env));
                        lemma_eval_const_node(nodes@, ivc.lo_const_node as nat, lo, env);
                    }
                    let hs = ivc.hi_step.unwrap();
                    assert(spec_eval_constraint(nodes@, steps@[hs as int].out, env));
                    if let SymNode::Const(ch) = nodes@[ivc.hi_const_node as int] {
                        lemma_eval_const_node(nodes@, ivc.hi_const_node as nat, ch, env);
                    }
                    assert(lo <= v && v <= hi);
                    let mask = spec_width_mask(w);
                    assert(v <= mask);
                    assert(mask == 0xffu64 || mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64);
                    assert((v & mask) == v) by (bit_vector)
                        requires
                            v <= mask,
                            mask == 0xffu64
                                || mask == 0xffffu64
                                || mask == 0xffff_ffffu64
                                || mask == 0xffff_ffff_ffff_ffffu64;
                    assert((ea + 0) as u64 == ea);
                    assert(spec_instantiate_word(nodes@, aw, env).bytes[0] == spec_instantiate_word(nodes@, expected_aw, env).bytes[0]);
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[0], sw_exact.bytes[0]));
                    assert(sec_byte_matches(sw_exact.bytes[0], param_env, post_mem[(ea + 0) as u64]));
                    assert(post_mem[ea] == spec_extract_byte(v, 0));
                    if w.spec_bytes() >= 2 {
                        assert(spec_instantiate_word(nodes@, aw, env).bytes[1] == spec_instantiate_word(nodes@, expected_aw, env).bytes[1]);
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[1], sw_exact.bytes[1]));
                        assert(sec_byte_matches(sw_exact.bytes[1], param_env, post_mem[(ea + 1) as u64]));
                        assert(post_mem[(ea + 1) as u64] == spec_extract_byte(v, 1));
                    }
                    if w.spec_bytes() >= 4 {
                        assert(spec_instantiate_word(nodes@, aw, env).bytes[2] == spec_instantiate_word(nodes@, expected_aw, env).bytes[2]);
                        assert(spec_instantiate_word(nodes@, aw, env).bytes[3] == spec_instantiate_word(nodes@, expected_aw, env).bytes[3]);
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[2], sw_exact.bytes[2]));
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[3], sw_exact.bytes[3]));
                        assert(sec_byte_matches(sw_exact.bytes[2], param_env, post_mem[(ea + 2) as u64]));
                        assert(sec_byte_matches(sw_exact.bytes[3], param_env, post_mem[(ea + 3) as u64]));
                        assert(post_mem[(ea + 2) as u64] == spec_extract_byte(v, 2));
                        assert(post_mem[(ea + 3) as u64] == spec_extract_byte(v, 3));
                    }
                    if w.spec_bytes() >= 8 {
                        assert(spec_instantiate_word(nodes@, aw, env).bytes[4] == spec_instantiate_word(nodes@, expected_aw, env).bytes[4]);
                        assert(spec_instantiate_word(nodes@, aw, env).bytes[5] == spec_instantiate_word(nodes@, expected_aw, env).bytes[5]);
                        assert(spec_instantiate_word(nodes@, aw, env).bytes[6] == spec_instantiate_word(nodes@, expected_aw, env).bytes[6]);
                        assert(spec_instantiate_word(nodes@, aw, env).bytes[7] == spec_instantiate_word(nodes@, expected_aw, env).bytes[7]);
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[4], sw_exact.bytes[4]));
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[5], sw_exact.bytes[5]));
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[6], sw_exact.bytes[6]));
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[7], sw_exact.bytes[7]));
                        assert(sec_byte_matches(sw_exact.bytes[4], param_env, post_mem[(ea + 4) as u64]));
                        assert(sec_byte_matches(sw_exact.bytes[5], param_env, post_mem[(ea + 5) as u64]));
                        assert(sec_byte_matches(sw_exact.bytes[6], param_env, post_mem[(ea + 6) as u64]));
                        assert(sec_byte_matches(sw_exact.bytes[7], param_env, post_mem[(ea + 7) as u64]));
                        assert(post_mem[(ea + 4) as u64] == spec_extract_byte(v, 4));
                        assert(post_mem[(ea + 5) as u64] == spec_extract_byte(v, 5));
                        assert(post_mem[(ea + 6) as u64] == spec_extract_byte(v, 6));
                        assert(post_mem[(ea + 7) as u64] == spec_extract_byte(v, 7));
                    }
                    lemma_pack_low_bytes_eq_masked(v, w);
                    assert(spec_post_mem_word_concrete(post_mem, ea, w) == (v & spec_width_mask(w)));
                };
            }
            true
        }
        RegionValInvKind::PtrInRegion { target_region, min_rem_len, min_rem_const_node, .. } => {
            let treg = regions[target_region as usize];
            let lo_ok = if ivc.val_node == treg.base_node {
                true
            } else if let Some(ls) = ivc.lo_step {
                (ls as usize) < steps.len()
                    && constraint_eq_exec(steps[ls as usize].out, Constraint::Ule { a: treg.base_node, b: ivc.val_node })
            } else {
                false
            };
            if !lo_ok
                || (ivc.ptr_off_node as usize) >= nodes.len()
                || (ivc.ptr_end_node as usize) >= nodes.len()
            {
                return false;
            }
            if !sym_node_eq(
                nodes[ivc.ptr_off_node as usize],
                SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: ivc.val_node,
                    b: treg.base_node,
                    cf_in: AbsFlagPub::Const(false),
                },
            ) || !sym_node_eq(
                nodes[ivc.ptr_end_node as usize],
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: ivc.ptr_off_node,
                    b: min_rem_const_node,
                    cf_in: AbsFlagPub::Const(false),
                },
            ) {
                return false;
            }
            let (Some(nos), Some(hs)) = (ivc.no_ovf_step, ivc.hi_step) else { return false; };
            if (nos as usize) >= steps.len() || (hs as usize) >= steps.len() {
                return false;
            }
            let no_ovf_ok = match steps[nos as usize].out {
                Constraint::NoOverflowAdd { a, b } =>
                    (a == ivc.ptr_off_node && b == min_rem_const_node)
                    || (a == min_rem_const_node && b == ivc.ptr_off_node),
                _ => false,
            };
            let hi_ok = constraint_eq_exec(
                steps[hs as usize].out,
                Constraint::Ule { a: ivc.ptr_end_node, b: treg.len_node },
            );
            if !no_ovf_ok || !hi_ok {
                return false;
            }
            proof {
                assert forall|env: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, post_mem: Map<u64, u8>, ea: u64|
                    #![trigger spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea)]
                    spec_val_inv_trigger(env, sw_exact, param_env, post_mem, ea)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                        && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                            sec_byte_matches(sw_exact.bytes[k], param_env, #[trigger] post_mem[(ea + k) as u64]))
                    implies spec_inv_value_ok(
                        nodes@, regions@, inv, env,
                        spec_post_mem_word_concrete(post_mem, ea, w),
                    )
                by {
                    assert(w == Width::W64);
                    let v = spec_eval_node(nodes@, ivc.val_node as nat, env);
                    let tbase = spec_region_base(nodes@, treg, env);
                    let tlen = spec_region_len(nodes@, treg, env);
                    if ivc.val_node != treg.base_node {
                        assert(spec_eval_constraint(nodes@, steps@[ivc.lo_step.unwrap() as int].out, env));
                    }
                    assert(tbase <= v);
                    lemma_eval_const_node(nodes@, min_rem_const_node as nat, min_rem_len, env);
                    lemma_eval_alu_val_node(
                        nodes@, num_vars as int, ivc.ptr_off_node as nat,
                        AluOp::Sub, Width::W64, ivc.val_node, treg.base_node, false, env,
                    );
                    lemma_alu_w64_val_props(v, tbase);
                    assert(v.wrapping_sub(tbase) == sub(v, tbase)) by (bit_vector)
                        requires tbase <= v;
                    let poff = spec_eval_node(nodes@, ivc.ptr_off_node as nat, env);
                    assert((poff as int) == (v as int) - (tbase as int));
                    lemma_eval_alu_val_node(
                        nodes@, num_vars as int, ivc.ptr_end_node as nat,
                        AluOp::Add, Width::W64, ivc.ptr_off_node, min_rem_const_node, false, env,
                    );
                    lemma_alu_w64_val_props(poff, min_rem_len);
                    assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
                    assert(spec_eval_constraint(nodes@, steps@[hs as int].out, env));
                    assert((v as int) + (min_rem_len as int) <= (tbase as int) + (tlen as int));

                    assert((ea + 0) as u64 == ea);
                    assert(forall|k: int| 0 <= k < 8 ==> #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k] == spec_instantiate_word(nodes@, expected_aw, env).bytes[k]);
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[0], sw_exact.bytes[0]));
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[1], sw_exact.bytes[1]));
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[2], sw_exact.bytes[2]));
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[3], sw_exact.bytes[3]));
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[4], sw_exact.bytes[4]));
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[5], sw_exact.bytes[5]));
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[6], sw_exact.bytes[6]));
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[7], sw_exact.bytes[7]));
                    assert(sec_byte_matches(sw_exact.bytes[0], param_env, post_mem[(ea + 0) as u64]));
                    assert(sec_byte_matches(sw_exact.bytes[1], param_env, post_mem[(ea + 1) as u64]));
                    assert(sec_byte_matches(sw_exact.bytes[2], param_env, post_mem[(ea + 2) as u64]));
                    assert(sec_byte_matches(sw_exact.bytes[3], param_env, post_mem[(ea + 3) as u64]));
                    assert(sec_byte_matches(sw_exact.bytes[4], param_env, post_mem[(ea + 4) as u64]));
                    assert(sec_byte_matches(sw_exact.bytes[5], param_env, post_mem[(ea + 5) as u64]));
                    assert(sec_byte_matches(sw_exact.bytes[6], param_env, post_mem[(ea + 6) as u64]));
                    assert(sec_byte_matches(sw_exact.bytes[7], param_env, post_mem[(ea + 7) as u64]));
                    assert(post_mem[ea] == spec_extract_byte(v, 0));
                    lemma_pack_low_bytes_eq_masked(v, Width::W64);
                    assert((v & 0xffff_ffff_ffff_ffffu64) == v) by (bit_vector);
                    assert(spec_post_mem_word_concrete(post_mem, ea, Width::W64) == v);
                };
            }
            true
        }
    }
}

proof fn lemma_pack_low_bytes_eq_masked(v: u64, w: Width)
    ensures
        ({
            let nb = w.spec_bytes();
            let b0 = spec_extract_byte(v, 0);
            let b1 = if nb >= 2 { spec_extract_byte(v, 1) } else { 0u8 };
            let b2 = if nb >= 4 { spec_extract_byte(v, 2) } else { 0u8 };
            let b3 = if nb >= 4 { spec_extract_byte(v, 3) } else { 0u8 };
            let b4 = if nb >= 8 { spec_extract_byte(v, 4) } else { 0u8 };
            let b5 = if nb >= 8 { spec_extract_byte(v, 5) } else { 0u8 };
            let b6 = if nb >= 8 { spec_extract_byte(v, 6) } else { 0u8 };
            let b7 = if nb >= 8 { spec_extract_byte(v, 7) } else { 0u8 };
            spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) == (v & spec_width_mask(w))
        }),
{
    match w {
        Width::W8 => {
            let b0 = ((v & 0xffu64) as u8);
            assert(spec_pack_u64(b0, 0, 0, 0, 0, 0, 0, 0) == (v & 0xffu64)) by (bit_vector)
                requires b0 == ((v & 0xffu64) as u8);
        }
        Width::W16 => {
            let b0 = ((v & 0xffu64) as u8);
            let b1 = (((v >> 8u64) & 0xffu64) as u8);
            assert(spec_pack_u64(b0, b1, 0, 0, 0, 0, 0, 0) == (v & 0xffffu64)) by (bit_vector)
                requires b0 == ((v & 0xffu64) as u8), b1 == (((v >> 8u64) & 0xffu64) as u8);
        }
        Width::W32 => {
            let b0 = ((v & 0xffu64) as u8);
            let b1 = (((v >> 8u64) & 0xffu64) as u8);
            let b2 = (((v >> 16u64) & 0xffu64) as u8);
            let b3 = (((v >> 24u64) & 0xffu64) as u8);
            assert(spec_pack_u64(b0, b1, b2, b3, 0, 0, 0, 0) == (v & 0xffff_ffffu64)) by (bit_vector)
                requires
                    b0 == ((v & 0xffu64) as u8),
                    b1 == (((v >> 8u64) & 0xffu64) as u8),
                    b2 == (((v >> 16u64) & 0xffu64) as u8),
                    b3 == (((v >> 24u64) & 0xffu64) as u8);
        }
        Width::W64 => {
            let b0 = ((v & 0xffu64) as u8);
            let b1 = (((v >> 8u64) & 0xffu64) as u8);
            let b2 = (((v >> 16u64) & 0xffu64) as u8);
            let b3 = (((v >> 24u64) & 0xffu64) as u8);
            let b4 = (((v >> 32u64) & 0xffu64) as u8);
            let b5 = (((v >> 40u64) & 0xffu64) as u8);
            let b6 = (((v >> 48u64) & 0xffu64) as u8);
            let b7 = (((v >> 56u64) & 0xffu64) as u8);
            assert(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) == (v & 0xffff_ffff_ffff_ffffu64)) by (bit_vector)
                requires
                    b0 == ((v & 0xffu64) as u8),
                    b1 == (((v >> 8u64) & 0xffu64) as u8),
                    b2 == (((v >> 16u64) & 0xffu64) as u8),
                    b3 == (((v >> 24u64) & 0xffu64) as u8),
                    b4 == (((v >> 32u64) & 0xffu64) as u8),
                    b5 == (((v >> 40u64) & 0xffu64) as u8),
                    b6 == (((v >> 48u64) & 0xffu64) as u8),
                    b7 == (((v >> 56u64) & 0xffu64) as u8);
        }
    }
}

pub proof fn lemma_unchanged_slot_bytes_eq_word(
    pre_mem: Map<u64, u8>,
    post_mem: Map<u64, u8>,
    slot_ea: u64,
    w: Width,
)
    requires
        forall|k: int| 0 <= k < w.spec_bytes() ==>
            post_mem[#[trigger] ((slot_ea + k) as u64)] == pre_mem[(slot_ea + k) as u64],
    ensures
        spec_post_mem_word_concrete(post_mem, slot_ea, w)
            == spec_post_mem_word_concrete(pre_mem, slot_ea, w),
{
    assert((slot_ea + 0) as u64 == slot_ea);
    assert(post_mem[(slot_ea + 0) as u64] == pre_mem[(slot_ea + 0) as u64]);
    if w.spec_bytes() >= 2 {
        assert(post_mem[(slot_ea + 1) as u64] == pre_mem[(slot_ea + 1) as u64]);
    }
    if w.spec_bytes() >= 4 {
        assert(post_mem[(slot_ea + 2) as u64] == pre_mem[(slot_ea + 2) as u64]);
        assert(post_mem[(slot_ea + 3) as u64] == pre_mem[(slot_ea + 3) as u64]);
    }
    if w.spec_bytes() >= 8 {
        assert(post_mem[(slot_ea + 4) as u64] == pre_mem[(slot_ea + 4) as u64]);
        assert(post_mem[(slot_ea + 5) as u64] == pre_mem[(slot_ea + 5) as u64]);
        assert(post_mem[(slot_ea + 6) as u64] == pre_mem[(slot_ea + 6) as u64]);
        assert(post_mem[(slot_ea + 7) as u64] == pre_mem[(slot_ea + 7) as u64]);
    }
}

#[verifier::opaque]
pub open spec fn spec_store_inv_trigger(
    env: PubEnv,
    env_post: PubEnv,
    sw_exact: SecWord,
    param_env: Seq<u8>,
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
) -> bool {
    true
}

proof fn lemma_fire_store_inv_trigger(
    env: PubEnv,
    env_post: PubEnv,
    sw_exact: SecWord,
    param_env: Seq<u8>,
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
)
    ensures
        spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post),
{
    reveal(spec_store_inv_trigger);
}

#[verifier::opaque]
pub open spec fn spec_mem_frame_inv_trigger(
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
    param_env: Seq<u8>,
) -> bool {
    true
}

proof fn lemma_fire_mem_frame_inv_trigger(
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
    param_env: Seq<u8>,
)
    ensures
        spec_mem_frame_inv_trigger(s_pre, s_post, param_env),
{
    reveal(spec_mem_frame_inv_trigger);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn check_store_preserves_single_inv(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    inv: RegionValInv,
    w: Width,
    aw: AbsWord,
    mc: &MemAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_inv_basic_wf(inv, regions@, nodes@),
        (mc.region_idx as int) < regions@.len(),
        spec_region_is_writable(regions@[mc.region_idx as int].kind),
    ensures
        ok ==> (forall|env: PubEnv, env_post: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, s_pre: SpecConcreteState, s_post: SpecConcreteState|
            #![trigger spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)]
            spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                && env_post.vars == env.vars
                && env_post.pub_mem == env.pub_mem
                && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                && spec_single_region_inv_holds(nodes@, regions@, inv, env, s_pre)
                && (forall|a: u64|
                    !((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) <= (a as int)
                        && (a as int) < (spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + w.spec_bytes())
                    ==> #[trigger] s_post.mem[a] == s_pre.mem[a])
                && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                    sec_byte_matches(
                        sw_exact.bytes[k],
                        param_env,
                        #[trigger] s_post.mem[(spec_eval_node(nodes@, mc.addr_node as nat, env) + k) as u64],
                    ))
            ==> spec_single_region_inv_holds(nodes@, regions@, inv, env_post, s_post)),
{
    let r_idx = mc.region_idx;
    let wb = w.byte_len();
    let slot_wb = inv.slot_bytes_exec();

    // Case 0: Different region (`inv.region_idx != r_idx`) -> disjoint regions!
    if inv.region_idx != r_idx {
        proof {
            assert forall|env: PubEnv, env_post: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, s_pre: SpecConcreteState, s_post: SpecConcreteState|
                #![trigger spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)]
                spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                    && env_post.vars == env.vars
                    && env_post.pub_mem == env.pub_mem
                    && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                    && spec_single_region_inv_holds(nodes@, regions@, inv, env, s_pre)
                    && (forall|a: u64|
                        !((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) <= (a as int)
                            && (a as int) < (spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + w.spec_bytes())
                        ==> #[trigger] s_post.mem[a] == s_pre.mem[a])
                    && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                        sec_byte_matches(
                            sw_exact.bytes[k],
                            param_env,
                            #[trigger] s_post.mem[(spec_eval_node(nodes@, mc.addr_node as nat, env) + k) as u64],
                        ))
                implies spec_single_region_inv_holds(nodes@, regions@, inv, env_post, s_post)
            by {
                let ireg = regions@[inv.region_idx as int];
                let wreg = regions@[r_idx as int];
                assert(spec_region_wf(ireg, nodes@.len() as int));
                assert(spec_region_wf(wreg, nodes@.len() as int));
                lemma_eval_node_same_sym(nodes@, ireg.base_node as nat, env_post, env);
                lemma_eval_node_same_sym(nodes@, ireg.len_node as nat, env_post, env);
                if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                    lemma_eval_node_same_sym(nodes@, regions@[target_region as int].base_node as nat, env_post, env);
                    lemma_eval_node_same_sym(nodes@, regions@[target_region as int].len_node as nat, env_post, env);
                }
                let ibase = spec_region_base(nodes@, ireg, env);
                let ilen = spec_region_len(nodes@, ireg, env);
                let wbase = spec_region_base(nodes@, wreg, env);
                let wlen = spec_region_len(nodes@, wreg, env);
                assert(!spec_regions_may_overlap(ireg.kind, wreg.kind));
                assert(spec_ranges_disjoint(ibase, ilen as nat, wbase, wlen as nat));
                let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                assert forall|off: int| #[trigger] spec_inv_slot_active(inv, ilen, off) implies
                    spec_inv_value_ok(nodes@, regions@, inv, env_post, spec_post_mem_word_concrete(s_post.mem, (ibase + off) as u64, inv.spec_width()))
                by {
                    let slot_ea = (ibase + off) as u64;
                    assert((ibase as int) + (ilen as int) <= (u64::MAX as int) + 1);
                    assert((slot_ea as int) == (ibase as int) + off);
                    assert forall|k: int| 0 <= k < inv.spec_slot_bytes() implies
                        s_post.mem[#[trigger] ((slot_ea + k) as u64)] == s_pre.mem[(slot_ea + k) as u64]
                    by {
                        let ak = (slot_ea + k) as u64;
                        assert((ak as int) == (ibase as int) + off + k);
                        assert(spec_region_contains(ibase, ilen, ak));
                        if (ea as int) <= (ak as int) && (ak as int) < (ea as int) + w.spec_bytes() {
                            let wk = (ak as int) - (ea as int);
                            assert(ak == ((ea + wk) as u64));
                            assert(spec_region_contains(wbase, wlen, ak));
                            assert(false);
                        }
                    };
                    lemma_unchanged_slot_bytes_eq_word(s_pre.mem, s_post.mem, slot_ea, inv.spec_width());
                };
            };
        }
        return true;
    }

    // Same region (`inv.region_idx == r_idx`):
    // Check Case S1 (Non-overlapping) first!
    let disjoint_ok: bool = match mc.const_off {
        Some(c_off) => {
            if (c_off as u64) + (wb as u64) <= (inv.start_off as u64)
                || (inv.end_off as u64) <= (c_off as u64)
            {
                true
            } else if c_off >= inv.start_off {
                let rem = (c_off - inv.start_off) % inv.stride;
                (rem as u64) + (wb as u64) <= (inv.stride as u64)
                    && ((rem as u64) + (wb as u64) <= (inv.field_off as u64)
                        || (inv.field_off as u64) + (slot_wb as u64) <= (rem as u64))
            } else {
                false
            }
        }
        None => {
            let sr_disjoint = match mc.sub_range {
                Some(sr) =>
                    (sr.hi as u64) <= (inv.start_off as u64) + (inv.field_off as u64)
                    || (inv.end_off as u64) <= (sr.lo as u64),
                None => false,
            };
            let ss_disjoint = match mc.stride_slot {
                Some(ss) => {
                    proof {
                        assert(
                            (ss.max_count as u128) * (ss.stride as u128) <= 0xffff_ffffu128 * 0xffff_ffffu128
                            && (((ss.start_off as u128) + (ss.max_count as u128) * (ss.stride as u128)) as int)
                                == (ss.start_off as int) + (ss.max_count as int) * (ss.stride as int)
                        )
                            by (nonlinear_arith)
                            requires
                                0 <= ss.start_off <= 0xffff_ffffu32,
                                0 <= ss.max_count <= 0xffff_ffffu32,
                                0 <= ss.stride <= 0xffff_ffffu32;
                    }
                    let ss_end = (ss.start_off as u128) + (ss.max_count as u128) * (ss.stride as u128);
                    ss_end <= (inv.start_off as u128)
                        || (inv.end_off as u64) <= (ss.start_off as u64)
                        || (ss.start_off == inv.start_off
                            && ss.stride == inv.stride
                            && ((ss.field_off as u64) + (wb as u64) <= (inv.field_off as u64)
                                || (inv.field_off as u64) + (slot_wb as u64) <= (ss.field_off as u64)))
                }
                None => false,
            };
            sr_disjoint || ss_disjoint
        }
    };

    if disjoint_ok {
        proof {
            assert forall|env: PubEnv, env_post: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, s_pre: SpecConcreteState, s_post: SpecConcreteState|
                #![trigger spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)]
                spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                    && env_post.vars == env.vars
                    && env_post.pub_mem == env.pub_mem
                    && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                    && spec_single_region_inv_holds(nodes@, regions@, inv, env, s_pre)
                    && (forall|a: u64|
                        !((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) <= (a as int)
                            && (a as int) < (spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + w.spec_bytes())
                        ==> #[trigger] s_post.mem[a] == s_pre.mem[a])
                    && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                        sec_byte_matches(
                            sw_exact.bytes[k],
                            param_env,
                            #[trigger] s_post.mem[(spec_eval_node(nodes@, mc.addr_node as nat, env) + k) as u64],
                        ))
                implies spec_single_region_inv_holds(nodes@, regions@, inv, env_post, s_post)
            by {
                let reg = regions@[r_idx as int];
                assert(spec_region_wf(reg, nodes@.len() as int));
                lemma_eval_node_same_sym(nodes@, reg.base_node as nat, env_post, env);
                lemma_eval_node_same_sym(nodes@, reg.len_node as nat, env_post, env);
                if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                    lemma_eval_node_same_sym(nodes@, regions@[target_region as int].base_node as nat, env_post, env);
                    lemma_eval_node_same_sym(nodes@, regions@[target_region as int].len_node as nat, env_post, env);
                }
                let rbase = spec_region_base(nodes@, reg, env);
                let rlen = spec_region_len(nodes@, reg, env);
                let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                let w_off = (ea as int) - (rbase as int);
                assert forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen, off) implies
                    spec_inv_value_ok(nodes@, regions@, inv, env_post, spec_post_mem_word_concrete(s_post.mem, (rbase + off) as u64, inv.spec_width()))
                by {
                    let s_stride = inv.stride as int;
                    let d_slot = off - (inv.start_off as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d_slot, s_stride);
                    let q_slot = d_slot / s_stride;
                    assert(q_slot >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(d_slot, s_stride); };
                    vstd::arithmetic::mul::lemma_mul_is_commutative(s_stride, q_slot);
                    assert(d_slot == q_slot * s_stride + (inv.field_off as int));

                    match mc.const_off {
                        Some(c_off) => {
                            assert(w_off == (c_off as int));
                            if (c_off as int) + w.spec_bytes() <= (inv.start_off as int)
                                || (inv.end_off as int) <= (c_off as int)
                            {
                                assert(w_off + w.spec_bytes() <= off || off + inv.spec_slot_bytes() <= w_off);
                            } else {
                                let d_w = (c_off as int) - (inv.start_off as int);
                                let rem = d_w % s_stride;
                                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d_w, s_stride);
                                let q_w = d_w / s_stride;
                                assert(q_w >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(d_w, s_stride); };
                                vstd::arithmetic::mul::lemma_mul_is_commutative(s_stride, q_w);
                                assert(d_w == q_w * s_stride + rem);
                                lemma_stride_slots_disjoint(
                                    q_w, rem, w.spec_bytes(),
                                    q_slot, inv.field_off as int, inv.spec_slot_bytes(), s_stride,
                                );
                                assert(w_off + w.spec_bytes() <= off || off + inv.spec_slot_bytes() <= w_off);
                            }
                        }
                        None => {
                            let sr_dis = match mc.sub_range {
                                Some(sr) =>
                                    (sr.hi as int) <= (inv.start_off as int) + (inv.field_off as int)
                                    || (inv.end_off as int) <= (sr.lo as int),
                                None => false,
                            };
                            if sr_dis {
                                assert(w_off + w.spec_bytes() <= off || off + inv.spec_slot_bytes() <= w_off);
                            } else {
                                let ss = mc.stride_slot.unwrap();
                                let q_w = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                    && (#[trigger] (q * (ss.stride as int)))
                                        == w_off - (ss.start_off as int) - (ss.field_off as int);
                                vstd::arithmetic::mul::lemma_mul_inequality(0, q_w, ss.stride as int);
                                assert(q_w + 1 <= (ss.max_count as int));
                                vstd::arithmetic::mul::lemma_mul_inequality(q_w + 1, ss.max_count as int, ss.stride as int);
                                vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(ss.stride as int, q_w, 1);
                                let ss_end = (ss.start_off as int) + (ss.max_count as int) * (ss.stride as int);
                                if ss_end <= (inv.start_off as int) || (inv.end_off as int) <= (ss.start_off as int) {
                                    assert(w_off + w.spec_bytes() <= off || off + inv.spec_slot_bytes() <= w_off);
                                } else {
                                    lemma_stride_slots_disjoint(
                                        q_w, ss.field_off as int, w.spec_bytes(),
                                        q_slot, inv.field_off as int, inv.spec_slot_bytes(), s_stride,
                                    );
                                    assert(w_off + w.spec_bytes() <= off || off + inv.spec_slot_bytes() <= w_off);
                                }
                            }
                        }
                    }

                    let slot_ea = (rbase + off) as u64;
                    assert((rbase as int) + (rlen as int) <= (u64::MAX as int) + 1);
                    assert((slot_ea as int) == (rbase as int) + off);
                    assert forall|k: int| 0 <= k < inv.spec_slot_bytes() implies
                        s_post.mem[#[trigger] ((slot_ea + k) as u64)] == s_pre.mem[(slot_ea + k) as u64]
                    by {
                        let ak = (slot_ea + k) as u64;
                        assert((ak as int) == (rbase as int) + off + k);
                        assert(!((ea as int) <= (ak as int) && (ak as int) < (ea as int) + w.spec_bytes()));
                    };
                    lemma_unchanged_slot_bytes_eq_word(s_pre.mem, s_post.mem, slot_ea, inv.spec_width());
                };
            };
        }
        return true;
    }

    // Case S2: Exact aligned slot write + valid value!
    if !width_eq_exec(inv.width_exec(), w) {
        return false;
    }
    let aligned_ok = match mc.const_off {
        Some(c_off) =>
            c_off >= inv.start_off && ((c_off - inv.start_off) % inv.stride) == inv.field_off,
        None => match mc.stride_slot {
            Some(ss) =>
                ss.start_off == inv.start_off
                && ss.stride == inv.stride
                && ss.field_off == inv.field_off,
            None => false,
        },
    };
    if !aligned_ok {
        return false;
    }
    if !check_store_val_satisfies_inv(nodes, num_vars, regions, steps, rdata_base, rdata, inv, w, aw, mc.inv_val_cert) {
        return false;
    }

    proof {
        assert forall|env: PubEnv, env_post: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, s_pre: SpecConcreteState, s_post: SpecConcreteState|
            #![trigger spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)]
            spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                && env_post.vars == env.vars
                && env_post.pub_mem == env.pub_mem
                && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                && spec_single_region_inv_holds(nodes@, regions@, inv, env, s_pre)
                && (forall|a: u64|
                    !((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) <= (a as int)
                        && (a as int) < (spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + w.spec_bytes())
                    ==> #[trigger] s_post.mem[a] == s_pre.mem[a])
                && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                    sec_byte_matches(
                        sw_exact.bytes[k],
                        param_env,
                        #[trigger] s_post.mem[(spec_eval_node(nodes@, mc.addr_node as nat, env) + k) as u64],
                    ))
            implies spec_single_region_inv_holds(nodes@, regions@, inv, env_post, s_post)
        by {
            let reg = regions@[r_idx as int];
            assert(spec_region_wf(reg, nodes@.len() as int));
            lemma_eval_node_same_sym(nodes@, reg.base_node as nat, env_post, env);
            lemma_eval_node_same_sym(nodes@, reg.len_node as nat, env_post, env);
            if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                lemma_eval_node_same_sym(nodes@, regions@[target_region as int].base_node as nat, env_post, env);
                lemma_eval_node_same_sym(nodes@, regions@[target_region as int].len_node as nat, env_post, env);
            }
            let rbase = spec_region_base(nodes@, reg, env);
            let rlen = spec_region_len(nodes@, reg, env);
            let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
            let w_off = (ea as int) - (rbase as int);

            match mc.const_off {
                Some(c_off) => {
                    assert(w_off == (c_off as int));
                    assert(((c_off as int) - (inv.start_off as int)) % (inv.stride as int) == (w_off - (inv.start_off as int)) % (inv.stride as int));
                }
                None => {
                    let ss = mc.stride_slot.unwrap();
                    let q_w = choose|q: int| 0 <= q && q < (ss.max_count as int)
                        && (#[trigger] (q * (ss.stride as int)))
                            == w_off - (ss.start_off as int) - (ss.field_off as int);
                    vstd::arithmetic::mul::lemma_mul_inequality(0, q_w, inv.stride as int);
                    lemma_stride_slot_mod(q_w, inv.stride as int, inv.field_off as int);
                }
            }

            assert forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen, off) implies
                spec_inv_value_ok(nodes@, regions@, inv, env_post, spec_post_mem_word_concrete(s_post.mem, (rbase + off) as u64, inv.spec_width()))
            by {
                let slot_ea = (rbase + off) as u64;
                assert((rbase as int) + (rlen as int) <= (u64::MAX as int) + 1);
                assert((slot_ea as int) == (rbase as int) + off);
                if off == w_off {
                    assert(slot_ea == ea);
                    lemma_fire_val_inv_trigger(env, sw_exact, param_env, s_post.mem, ea);
                    let w_val = spec_post_mem_word_concrete(s_post.mem, ea, w);
                    assert(spec_inv_value_ok(nodes@, regions@, inv, env, w_val));
                    if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                        lemma_eval_node_same_sym(nodes@, regions@[target_region as int].base_node as nat, env_post, env);
                        lemma_eval_node_same_sym(nodes@, regions@[target_region as int].len_node as nat, env_post, env);
                    }
                } else {
                    lemma_distinct_aligned_inv_slots_disjoint(inv, off, w_off);
                    assert forall|k: int| 0 <= k < inv.spec_slot_bytes() implies
                        s_post.mem[#[trigger] ((slot_ea + k) as u64)] == s_pre.mem[(slot_ea + k) as u64]
                    by {
                        let ak = (slot_ea + k) as u64;
                        assert((ak as int) == (rbase as int) + off + k);
                        assert(!((ea as int) <= (ak as int) && (ak as int) < (ea as int) + w.spec_bytes()));
                    };
                    lemma_unchanged_slot_bytes_eq_word(s_pre.mem, s_post.mem, slot_ea, inv.spec_width());
                }
            };
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
fn check_store_preserves_region_invs(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    w: Width,
    aw: AbsWord,
    mc: &MemAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        (mc.region_idx as int) < regions@.len(),
        spec_region_is_writable(regions@[mc.region_idx as int].kind),
    ensures
        ok ==> (forall|env: PubEnv, env_post: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, s_pre: SpecConcreteState, s_post: SpecConcreteState|
            #![trigger spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)]
            spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                && env_post.vars == env.vars
                && env_post.pub_mem == env.pub_mem
                && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                && spec_region_invs_hold(nodes@, regions@, region_invs@, env, s_pre)
                && (forall|a: u64|
                    !((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) <= (a as int)
                        && (a as int) < (spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + w.spec_bytes())
                    ==> #[trigger] s_post.mem[a] == s_pre.mem[a])
                && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                    sec_byte_matches(
                        sw_exact.bytes[k],
                        param_env,
                        #[trigger] s_post.mem[(spec_eval_node(nodes@, mc.addr_node as nat, env) + k) as u64],
                    ))
            ==> spec_region_invs_hold(nodes@, regions@, region_invs@, env_post, s_post)),
{
    let mut i: usize = 0;
    while i < region_invs.len()
        invariant
            0 <= i <= region_invs@.len(),
            spec_nodes_wf(nodes@, num_vars as int),
            spec_regions_wf(regions@, nodes@.len() as int),
            spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
            (mc.region_idx as int) < regions@.len(),
            spec_region_is_writable(regions@[mc.region_idx as int].kind),
            forall|j: int, env: PubEnv, env_post: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, s_pre: SpecConcreteState, s_post: SpecConcreteState|
                #![trigger
                    region_invs@[j],
                    spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)
                ]
                0 <= j < i
                    && spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                    && env_post.vars == env.vars
                    && env_post.pub_mem == env.pub_mem
                    && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                    && spec_single_region_inv_holds(nodes@, regions@, region_invs@[j], env, s_pre)
                    && (forall|a: u64|
                        !((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) <= (a as int)
                            && (a as int) < (spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + w.spec_bytes())
                        ==> #[trigger] s_post.mem[a] == s_pre.mem[a])
                    && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                        sec_byte_matches(
                            sw_exact.bytes[k],
                            param_env,
                            #[trigger] s_post.mem[(spec_eval_node(nodes@, mc.addr_node as nat, env) + k) as u64],
                        ))
                ==> spec_single_region_inv_holds(nodes@, regions@, region_invs@[j], env_post, s_post),
        decreases region_invs@.len() - i,
    {
        proof {
            assert(spec_region_inv_basic_wf(region_invs@[i as int], regions@, nodes@));
        }
        if !check_store_preserves_single_inv(
            nodes, num_vars, regions, steps, rdata_base, rdata, region_invs[i], w, aw, mc,
        ) {
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|env: PubEnv, env_post: PubEnv, sw_exact: SecWord, param_env: Seq<u8>, s_pre: SpecConcreteState, s_post: SpecConcreteState|
            #![trigger spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)]
            spec_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                && env_post.vars == env.vars
                && env_post.pub_mem == env.pub_mem
                && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                && spec_region_invs_hold(nodes@, regions@, region_invs@, env, s_pre)
                && (forall|a: u64|
                    !((spec_eval_node(nodes@, mc.addr_node as nat, env) as int) <= (a as int)
                        && (a as int) < (spec_eval_node(nodes@, mc.addr_node as nat, env) as int) + w.spec_bytes())
                    ==> #[trigger] s_post.mem[a] == s_pre.mem[a])
                && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                    sec_byte_matches(
                        sw_exact.bytes[k],
                        param_env,
                        #[trigger] s_post.mem[(spec_eval_node(nodes@, mc.addr_node as nat, env) + k) as u64],
                    ))
            implies spec_region_invs_hold(nodes@, regions@, region_invs@, env_post, s_post)
        by {
            assert forall|j: int| 0 <= j < region_invs@.len() implies
                #[trigger] spec_single_region_inv_holds(nodes@, regions@, region_invs@[j], env_post, s_post)
            by {
                let _ = region_invs@[j];
                assert(spec_single_region_inv_holds(nodes@, regions@, region_invs@[j], env, s_pre));
            };
        };
    }
    true
}

pub open spec fn spec_written_bytes_match(
    m_ex: Map<u64, SecByte>,
    param_env: Seq<u8>,
    mem: Map<u64, u8>,
    ea: u64,
    w: Width,
) -> bool {
    sec_byte_matches(m_ex[ea], param_env, mem[ea])
    && (w.spec_bytes() >= 2 ==> sec_byte_matches(m_ex[(ea + 1) as u64], param_env, mem[(ea + 1) as u64]))
    && (w.spec_bytes() >= 4 ==> (
        sec_byte_matches(m_ex[(ea + 2) as u64], param_env, mem[(ea + 2) as u64])
        && sec_byte_matches(m_ex[(ea + 3) as u64], param_env, mem[(ea + 3) as u64])
    ))
    && (w.spec_bytes() >= 8 ==> (
        sec_byte_matches(m_ex[(ea + 4) as u64], param_env, mem[(ea + 4) as u64])
        && sec_byte_matches(m_ex[(ea + 5) as u64], param_env, mem[(ea + 5) as u64])
        && sec_byte_matches(m_ex[(ea + 6) as u64], param_env, mem[(ea + 6) as u64])
        && sec_byte_matches(m_ex[(ea + 7) as u64], param_env, mem[(ea + 7) as u64])
    ))
}

pub open spec fn spec_mem_write_frame_preserves_invs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env: PubEnv,
    env_post: PubEnv,
    ea: u64,
    w: Width,
    m_ex: Map<u64, SecByte>,
) -> bool {
    forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>|
        #![trigger spec_mem_frame_inv_trigger(s_pre, s_post, param_env)]
        spec_mem_frame_inv_trigger(s_pre, s_post, param_env)
        && spec_region_invs_hold(nodes, regions, region_invs, env, s_pre)
        && (forall|a: u64| !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()) ==>
            #[trigger] s_post.mem[a] == s_pre.mem[a])
        && spec_written_bytes_match(m_ex, param_env, s_post.mem, ea, w)
    ==> spec_region_invs_hold(nodes, regions, region_invs, env_post, s_post)
}

proof fn lemma_region_one_byte_unchanged_after_sync(
    nodes: Seq<SymNode>,
    reg: MemRegionSpec,
    r_idx: u8,
    old_ovs: Seq<TrackedMemByte>,
    new_ovs: Seq<TrackedMemByte>,
    env: PubEnv,
    m_ex: Map<u64, SecByte>,
    a: u64,
)
    requires
        ({
            let rbase = spec_region_base(nodes, reg, env);
            let qo = (a as int) - (rbase as int);
            spec_lookup_override_opt(new_ovs, r_idx, qo) == spec_lookup_override_opt(old_ovs, r_idx, qo)
        }),
        m_ex[a] == spec_region_one_byte(nodes, reg, r_idx, old_ovs, env, a),
    ensures
        spec_region_one_byte(nodes, reg, r_idx, new_ovs, spec_sync_rw_pub_mem(env, m_ex), a)
            == m_ex[a],
{
    let env_post = spec_sync_rw_pub_mem(env, m_ex);
    lemma_eval_node_same_sym(nodes, reg.base_node as nat, env_post, env);
    lemma_all_u64_contains(a);
    match reg.kind {
        RegionKind::StackRetAddr { ret_node } => {
            lemma_eval_node_same_sym(nodes, ret_node as nat, env_post, env);
        }
        RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
            let rbase = spec_region_base(nodes, reg, env);
            let qo = (a as int) - (rbase as int);
            if let Some(ab) = spec_lookup_override_opt(old_ovs, r_idx, qo) {
                if let AbsByte::PubExpr { node, .. } = ab {
                    lemma_eval_node_same_sym(nodes, node as nat, env_post, env);
                }
            } else if spec_region_default_is_pub(reg.default_class, qo) {
                assert(m_ex[a] == SecByte::Public(env.rw_pub_mem[a]));
                assert(env_post.rw_pub_mem[a] == env.rw_pub_mem[a]);
            }
        }
        _ => {}
    }
}

/// Verified symbolic memory write updating `overrides[0 .. *ov_len]` so the post-state
/// instantiation (at `spec_sync_rw_pub_mem(env, m_ex)`) subsumes `spec_write_mem_rel`
/// across all readable addresses AND preserves all `region_invs` and sink secrecy.
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
pub fn write_mem_abs_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    w: Width,
    aw: AbsWord,
    mc: &MemAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        spec_abs_word_wf(aw, nodes@.len() as int),
        (mc.addr_node as usize) < nodes.len(),
        (mc.region_idx as usize) < regions.len(),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && (forall|env: PubEnv, pre_regs: Seq<AbsByte>, pre_sf: SymFlags, pre_rip: u64, sw_exact: SecWord|
                #![trigger
                    sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w),
                    spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)
                ]
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                    && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                ==> ({
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rel_pre = spec_instantiate_rel(
                        nodes@, regions@, pre_regs, pre_sf, pre_rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_write_mem_rel(rel_pre, ea, w, sw_exact).is_some()
                        && ({
                            let m_ex = spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap();
                            let env_post = spec_sync_rw_pub_mem(env, m_ex);
                            let rel_post_mem = spec_instantiate_rel(
                                nodes@, regions@, pre_regs, pre_sf, pre_rip,
                                final(overrides)@.subrange(0, *final(ov_len) as int), env_post,
                            ).mem;
                            (forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] rel_pre.mem_readable[(ea + k) as u64])
                                && (forall|a: u64| #[trigger] rel_pre.mem_readable[a] ==>
                                    sec_byte_subsumes(rel_post_mem[a], m_ex[a]))
                                && spec_mem_write_frame_preserves_invs(
                                    nodes@, regions@, region_invs@, env, env_post, ea, w, m_ex,
                                )
                        })
                }))
        ),
{
    let r_idx = mc.region_idx;
    let reg = regions[r_idx as usize];
    if !region_is_writable_exec(reg.kind) {
        return false;
    }
    let wb = w.byte_len();
    let all_bytes_pub = check_abs_word_is_pub(aw, w);
    if reg.is_sink && !all_bytes_pub {
        return false;
    }
    if !check_store_preserves_region_invs(
        nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, w, aw, mc,
    ) {
        return false;
    }

    let ghost nn = nodes@.len() as int;
    let ghost old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);

    // Store Case A: `reg.is_dma == true` -> requires `all_bytes_pub`, leaves `overrides` untouched!
    if reg.is_dma {
        if !all_bytes_pub {
            return false;
        }
        proof {
            assert(spec_region_wf(reg, nn));
            lemma_overrides_default_compat_implies_no_dma(regions@, old_ovs);
            assert forall|env: PubEnv, pre_regs: Seq<AbsByte>, pre_sf: SymFlags, pre_rip: u64, sw_exact: SecWord|
                #![trigger
                    sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w),
                    spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env)
                ]
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                    && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                implies ({
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env);
                    spec_write_mem_rel(rel_pre, ea, w, sw_exact).is_some()
                        && ({
                            let m_ex = spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap();
                            let env_post = spec_sync_rw_pub_mem(env, m_ex);
                            let rel_post_mem = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env_post).mem;
                            (forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] rel_pre.mem_readable[(ea + k) as u64])
                                && (forall|a: u64| #[trigger] rel_pre.mem_readable[a] ==>
                                    sec_byte_subsumes(rel_post_mem[a], m_ex[a]))
                                && spec_mem_write_frame_preserves_invs(
                                    nodes@, regions@, region_invs@, env, env_post, ea, w, m_ex,
                                )
                        })
                })
            by {
                assert(regions@[r_idx as int] == reg);
                let rbase = spec_region_base(nodes@, reg, env);
                let rlen = spec_region_len(nodes@, reg, env);
                let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                let rel_pre = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env);
                lemma_write_mem_rel_writable_and_sink(nodes@, regions@, r_idx, w, aw, all_bytes_pub, env, rel_pre, ea, sw_exact);
                let m_ex = spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap();
                let env_post = spec_sync_rw_pub_mem(env, m_ex);
                lemma_regions_env_valid_same_sym(nodes@, regions@, rdata_base, rdata@, env, env_post);
                let rel_post = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env_post);
                reveal(spec_write_mem_rel);

                assert forall|a: u64| #[trigger] rel_pre.mem_readable[a] implies
                    sec_byte_subsumes(rel_post.mem[a], m_ex[a])
                by {
                    lemma_all_u64_contains(a);
                    let ra = choose|ra: int| 0 <= ra < regions@.len() && spec_region_contains(
                        spec_region_base(nodes@, #[trigger] regions@[ra], env),
                        spec_region_len(nodes@, regions@[ra], env),
                        a,
                    );
                    lemma_eval_node_same_sym(nodes@, regions@[ra].base_node as nat, env_post, env);
                    lemma_eval_node_same_sym(nodes@, regions@[ra].len_node as nat, env_post, env);
                    lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, old_ovs, env, ra, a, 0);
                    lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, old_ovs, env_post, ra, a, 0);
                    if ra == r_idx as int {
                        let qo = (a as int) - (rbase as int);
                        lemma_lookup_override_none_on_dma(regions@, old_ovs, r_idx, qo);
                        if (ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes() {
                            let ki = (a as int) - (ea as int);
                            assert(a == ((ea + ki) as u64));
                            assert((ea + 0) as u64 == ea);
                            assert(spec_abs_byte_is_pub(aw.bytes[ki]));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[ki], sw_exact.bytes[ki]));
                            assert(m_ex[a] == sw_exact.bytes[ki]);
                        } else {
                            lemma_addr_outside_write_range(ea, w, a);
                            assert(m_ex[a] == rel_pre.mem[a]);
                        }
                        assert(rel_post.mem[a] == m_ex[a]);
                    } else {
                        assert(!spec_regions_may_overlap(reg.kind, regions@[ra].kind));
                        assert(spec_ranges_disjoint(rbase, rlen as nat, spec_region_base(nodes@, regions@[ra], env), spec_region_len(nodes@, regions@[ra], env) as nat));
                        if (ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes() {
                            let ki = (a as int) - (ea as int);
                            assert(a == ((ea + ki) as u64));
                            assert(spec_region_contains(rbase, rlen, a));
                            assert(false);
                        }
                        lemma_addr_outside_write_range(ea, w, a);
                        assert(m_ex[a] == rel_pre.mem[a]);
                        lemma_region_one_byte_unchanged_after_sync(nodes@, regions@[ra], ra as u8, old_ovs, old_ovs, env, m_ex, a);
                    }
                };
                lemma_m_ex_written_bytes_eq_sw(rel_pre, ea, w, sw_exact);
                assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>|
                    #![trigger spec_mem_frame_inv_trigger(s_pre, s_post, param_env)]
                    spec_mem_frame_inv_trigger(s_pre, s_post, param_env)
                        && spec_region_invs_hold(nodes@, regions@, region_invs@, env, s_pre)
                        && (forall|a: u64| !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()) ==>
                            #[trigger] s_post.mem[a] == s_pre.mem[a])
                        && spec_written_bytes_match(m_ex, param_env, s_post.mem, ea, w)
                    implies spec_region_invs_hold(nodes@, regions@, region_invs@, env_post, s_post)
                by {
                    assert forall|k: int| 0 <= k < w.spec_bytes() implies
                        sec_byte_matches(sw_exact.bytes[k], param_env, #[trigger] s_post.mem[(ea + k) as u64])
                    by {
                        assert((ea + 0) as u64 == ea);
                        assert(m_ex[(ea + k) as u64] == sw_exact.bytes[k]);
                        if k == 0 {
                        } else if k == 1 {
                        } else if k == 2 {
                        } else if k == 3 {
                        } else if k == 4 {
                        } else if k == 5 {
                        } else if k == 6 {
                        } else {
                            assert(k == 7);
                        }
                    };
                    lemma_fire_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post);
                };
            };
        }
        return true;
    }

    match mc.const_off {
        Some(c_off) => {
            if c_off > u32::MAX - 8 {
                return false;
            }
            let mut k: usize = 0;
            while k < wb
                invariant
                    0 <= k <= wb,
                    wb == w.spec_bytes(),
                    c_off <= u32::MAX - 8,
                    (r_idx as int) < regions@.len(),
                    regions@[r_idx as int] == reg,
                    !reg.is_dma,
                    nn == nodes@.len() as int,
                    overrides@.len() == old(overrides)@.len(),
                    *ov_len <= overrides@.len(),
                    spec_abs_word_wf(aw, nn),
                    spec_overrides_wf(overrides@.subrange(0, *ov_len as int), regions@.len() as int, nn),
                    spec_overrides_default_compat(regions@, overrides@.subrange(0, *ov_len as int)),
                    forall|j: int| 0 <= j < k ==>
                        #[trigger] spec_lookup_override_opt(
                            overrides@.subrange(0, *ov_len as int), r_idx, (c_off as int) + j,
                        ) == Some(aw.bytes[j]),
                    forall|qr: u8, qo: int|
                        !(qr == r_idx && (c_off as int) <= qo && qo < (c_off as int) + k) ==>
                            #[trigger] spec_lookup_override_opt(overrides@.subrange(0, *ov_len as int), qr, qo)
                                == spec_lookup_override_opt(old_ovs, qr, qo),
                decreases wb - k,
            {
                let target_off = c_off + (k as u32);
                if check_region_default_is_pub(reg.default_class, target_off) && !check_abs_byte_is_pub(aw.bytes[k]) {
                    return false;
                }
                let ghost pre_k = overrides@.subrange(0, *ov_len as int);
                proof {
                    assert(spec_abs_byte_wf(aw.bytes[k as int], nn));
                }
                if !set_override_byte_exec(
                    overrides, ov_len, r_idx, target_off, aw.bytes[k], Ghost(regions@), Ghost(nn),
                ) {
                    return false;
                }
                proof {
                    let post_k = overrides@.subrange(0, *ov_len as int);
                    assert forall|j: int| 0 <= j < (k + 1) as int implies
                        #[trigger] spec_lookup_override_opt(post_k, r_idx, (c_off as int) + j) == Some(aw.bytes[j])
                    by {
                        if j < k as int {
                            assert(spec_lookup_override_opt(pre_k, r_idx, (c_off as int) + j) == Some(aw.bytes[j]));
                        }
                    };
                    assert forall|qr: u8, qo: int|
                        !(qr == r_idx && (c_off as int) <= qo && qo < (c_off as int) + (k + 1))
                        implies #[trigger] spec_lookup_override_opt(post_k, qr, qo)
                            == spec_lookup_override_opt(old_ovs, qr, qo)
                    by {
                        assert(!(qr == r_idx && qo == (c_off as int) + (k as int)));
                        assert(spec_lookup_override_opt(post_k, qr, qo) == spec_lookup_override_opt(pre_k, qr, qo));
                    };
                }
                k += 1;
            }

            proof {
                let new_ovs = overrides@.subrange(0, *ov_len as int);
                assert forall|env: PubEnv, pre_regs: Seq<AbsByte>, pre_sf: SymFlags, pre_rip: u64, sw_exact: SecWord|
                    #![trigger
                        sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w),
                        spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env)
                    ]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                        && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                    implies ({
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let rel_pre = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env);
                        spec_write_mem_rel(rel_pre, ea, w, sw_exact).is_some()
                            && ({
                                let m_ex = spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap();
                                let env_post = spec_sync_rw_pub_mem(env, m_ex);
                                let rel_post_mem = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, new_ovs, env_post).mem;
                                (forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] rel_pre.mem_readable[(ea + k) as u64])
                                    && (forall|a: u64| #[trigger] rel_pre.mem_readable[a] ==>
                                        sec_byte_subsumes(rel_post_mem[a], m_ex[a]))
                                    && spec_mem_write_frame_preserves_invs(
                                        nodes@, regions@, region_invs@, env, env_post, ea, w, m_ex,
                                    )
                            })
                    })
                by {
                    assert(regions@[r_idx as int] == reg);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env);
                    lemma_write_mem_rel_writable_and_sink(nodes@, regions@, r_idx, w, aw, all_bytes_pub, env, rel_pre, ea, sw_exact);
                    let m_ex = spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap();
                    let env_post = spec_sync_rw_pub_mem(env, m_ex);
                    lemma_regions_env_valid_same_sym(nodes@, regions@, rdata_base, rdata@, env, env_post);
                    let rel_post = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, new_ovs, env_post);
                    reveal(spec_write_mem_rel);

                    assert forall|a: u64| #[trigger] rel_pre.mem_readable[a] implies
                        sec_byte_subsumes(rel_post.mem[a], m_ex[a])
                    by {
                        lemma_all_u64_contains(a);
                        let ra = choose|ra: int| 0 <= ra < regions@.len() && spec_region_contains(
                            spec_region_base(nodes@, #[trigger] regions@[ra], env),
                            spec_region_len(nodes@, regions@[ra], env),
                            a,
                        );
                        lemma_eval_node_same_sym(nodes@, regions@[ra].base_node as nat, env_post, env);
                        lemma_eval_node_same_sym(nodes@, regions@[ra].len_node as nat, env_post, env);
                        lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, old_ovs, env, ra, a, 0);
                        lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, new_ovs, env_post, ra, a, 0);
                        if (ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes() {
                            let ki = (a as int) - (ea as int);
                            assert(a == ((ea + ki) as u64));
                            assert((ea + 0) as u64 == ea);
                            if ra != r_idx as int {
                                assert(!spec_regions_may_overlap(reg.kind, regions@[ra].kind));
                                assert(spec_ranges_disjoint(rbase, rlen as nat, spec_region_base(nodes@, regions@[ra], env), spec_region_len(nodes@, regions@[ra], env) as nat));
                                assert(false);
                            }
                            assert((a as int) - (rbase as int) == (c_off as int) + ki);
                            assert(spec_lookup_override_opt(new_ovs, r_idx, (c_off as int) + ki) == Some(aw.bytes[ki]));
                            if let AbsByte::PubExpr { node, .. } = aw.bytes[ki] {
                                lemma_eval_node_same_sym(nodes@, node as nat, env_post, env);
                            }
                            assert(spec_instantiate_byte(nodes@, aw.bytes[ki], env_post) == spec_instantiate_byte(nodes@, aw.bytes[ki], env));
                            assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[ki], sw_exact.bytes[ki]));
                        } else {
                            lemma_addr_outside_write_range(ea, w, a);
                            assert(m_ex[a] == rel_pre.mem[a]);
                            if ra == r_idx as int {
                                let qo = (a as int) - (rbase as int);
                                assert(!(c_off as int <= qo && qo < (c_off as int) + w.spec_bytes()));
                                assert(spec_lookup_override_opt(new_ovs, r_idx, qo) == spec_lookup_override_opt(old_ovs, r_idx, qo));
                                lemma_region_one_byte_unchanged_after_sync(nodes@, reg, r_idx, old_ovs, new_ovs, env, m_ex, a);
                            } else {
                                let qo = (a as int) - (spec_region_base(nodes@, regions@[ra], env) as int);
                                assert(spec_lookup_override_opt(new_ovs, ra as u8, qo) == spec_lookup_override_opt(old_ovs, ra as u8, qo));
                                lemma_region_one_byte_unchanged_after_sync(nodes@, regions@[ra], ra as u8, old_ovs, new_ovs, env, m_ex, a);
                            }
                        }
                    };
                    lemma_m_ex_written_bytes_eq_sw(rel_pre, ea, w, sw_exact);
                    assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>|
                        #![trigger spec_mem_frame_inv_trigger(s_pre, s_post, param_env)]
                        spec_mem_frame_inv_trigger(s_pre, s_post, param_env)
                            && spec_region_invs_hold(nodes@, regions@, region_invs@, env, s_pre)
                            && (forall|a: u64| !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()) ==>
                                #[trigger] s_post.mem[a] == s_pre.mem[a])
                            && spec_written_bytes_match(m_ex, param_env, s_post.mem, ea, w)
                        implies spec_region_invs_hold(nodes@, regions@, region_invs@, env_post, s_post)
                    by {
                        assert forall|k: int| 0 <= k < w.spec_bytes() implies
                            sec_byte_matches(sw_exact.bytes[k], param_env, #[trigger] s_post.mem[(ea + k) as u64])
                        by {
                            assert((ea + 0) as u64 == ea);
                            assert(m_ex[(ea + k) as u64] == sw_exact.bytes[k]);
                            if k == 0 {
                            } else if k == 1 {
                            } else if k == 2 {
                            } else if k == 3 {
                            } else if k == 4 {
                            } else if k == 5 {
                            } else if k == 6 {
                            } else {
                                assert(k == 7);
                            }
                        };
                        lemma_fire_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post);
                    };
                };
            }
            true
        }
        None => {
            // Store Case C: Dynamic offset `None`.
            if !all_bytes_pub {
                let sec_target_ok = match reg.default_class {
                    RegionDefault::Secret => true,
                    RegionDefault::PubUnknown => false,
                    RegionDefault::StridedPubPrefix { stride, pub_prefix_len } => match mc.stride_slot {
                        Some(ss) =>
                            ss.stride == stride
                            && stride > 0
                            && (ss.start_off % stride) == 0
                            && ss.field_off >= pub_prefix_len,
                        None => false,
                    },
                    RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } => match mc.stride_slot {
                        Some(ss) =>
                            ss.stride == stride
                            && stride > 0
                            && (ss.start_off % stride) == 0
                            && (ss.field_off as u64) + (wb as u64) <= (stride as u64)
                            && check_range_inside_one_secret_range(
                                num_ranges,
                                ranges,
                                ss.field_off as u64,
                                (ss.field_off as u64) + (wb as u64),
                            ),
                        None => match mc.sub_range {
                            Some(sr) =>
                                stride > 0
                                && sr.lo < sr.hi
                                && ((sr.lo as u64) / (stride as u64)) == (((sr.hi - 1) as u64) / (stride as u64))
                                && check_range_inside_one_secret_range(
                                    num_ranges,
                                    ranges,
                                    (sr.lo as u64) % (stride as u64),
                                    (((sr.hi - 1) as u64) % (stride as u64)) + 1,
                                ),
                            None => false,
                        },
                    },
                };
                if !sec_target_ok {
                    return false;
                }
            }

            let (wipe_lo, wipe_hi): (u64, u64) = if let Some(sr) = mc.sub_range {
                (sr.lo as u64, sr.hi as u64)
            } else if let Some(ss) = mc.stride_slot {
                proof {
                    assert((ss.max_count as u128) * (ss.stride as u128) <= 0xffff_ffffu128 * 0xffff_ffffu128)
                        by (nonlinear_arith)
                        requires ss.max_count <= 0xffff_ffffu32, ss.stride <= 0xffff_ffffu32;
                }
                let span128 = (ss.max_count as u128) * (ss.stride as u128);
                if (ss.start_off as u128) + span128 > ((u32::MAX as u128) + 1) {
                    (0u64, (u32::MAX as u64) + 1)
                } else {
                    (ss.start_off as u64, ((ss.start_off as u128) + span128) as u64)
                }
            } else {
                (0u64, (u32::MAX as u64) + 1)
            };

            wipe_region_subrange_exec(
                overrides, ov_len, r_idx, wipe_lo, wipe_hi, Ghost(regions@), Ghost(nn),
            );

            proof {
                let new_ovs = overrides@.subrange(0, *ov_len as int);
                assert forall|env: PubEnv, pre_regs: Seq<AbsByte>, pre_sf: SymFlags, pre_rip: u64, sw_exact: SecWord|
                    #![trigger
                        sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w),
                        spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env)
                    ]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_mem_access_valid(nodes@, regions@, w, *mc, env)
                        && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                    implies ({
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        let rel_pre = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env);
                        spec_write_mem_rel(rel_pre, ea, w, sw_exact).is_some()
                            && ({
                                let m_ex = spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap();
                                let env_post = spec_sync_rw_pub_mem(env, m_ex);
                                let rel_post_mem = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, new_ovs, env_post).mem;
                                (forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] rel_pre.mem_readable[(ea + k) as u64])
                                    && (forall|a: u64| #[trigger] rel_pre.mem_readable[a] ==>
                                        sec_byte_subsumes(rel_post_mem[a], m_ex[a]))
                                    && spec_mem_write_frame_preserves_invs(
                                        nodes@, regions@, region_invs@, env, env_post, ea, w, m_ex,
                                    )
                            })
                    })
                by {
                    assert(regions@[r_idx as int] == reg);
                    assert(spec_region_wf(reg, nn));
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let w_off = (ea as int) - (rbase as int);
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env);
                    lemma_write_mem_rel_writable_and_sink(nodes@, regions@, r_idx, w, aw, all_bytes_pub, env, rel_pre, ea, sw_exact);
                    let m_ex = spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap();
                    let env_post = spec_sync_rw_pub_mem(env, m_ex);
                    lemma_regions_env_valid_same_sym(nodes@, regions@, rdata_base, rdata@, env, env_post);
                    let rel_post = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, new_ovs, env_post);
                    reveal(spec_write_mem_rel);

                    assert(spec_region_contains(rbase, rlen, (ea + 0) as u64));
                    assert((ea + 0) as u64 == ea);
                    assert(w_off >= 0);

                    assert forall|a: u64| #[trigger] rel_pre.mem_readable[a] implies
                        sec_byte_subsumes(rel_post.mem[a], m_ex[a])
                    by {
                        lemma_all_u64_contains(a);
                        let ra = choose|ra: int| 0 <= ra < regions@.len() && spec_region_contains(
                            spec_region_base(nodes@, #[trigger] regions@[ra], env),
                            spec_region_len(nodes@, regions@[ra], env),
                            a,
                        );
                        lemma_eval_node_same_sym(nodes@, regions@[ra].base_node as nat, env_post, env);
                        lemma_eval_node_same_sym(nodes@, regions@[ra].len_node as nat, env_post, env);
                        lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, old_ovs, env, ra, a, 0);
                        lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, new_ovs, env_post, ra, a, 0);
                        if ra == r_idx as int {
                            let qo = (a as int) - (rbase as int);
                            let in_wipe_spec = (wipe_lo as int) <= qo && qo < (wipe_hi as int);
                            if (ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes() {
                                let ki = (a as int) - (ea as int);
                                assert(a == ((ea + ki) as u64));
                                assert(qo == w_off + ki);
                                if mc.sub_range.is_none() && mc.stride_slot.is_some() {
                                    let ss = mc.stride_slot.unwrap();
                                    let q_w = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                        && (#[trigger] (q * (ss.stride as int)))
                                            == w_off - (ss.start_off as int) - (ss.field_off as int);
                                    vstd::arithmetic::mul::lemma_mul_inequality(0, q_w, ss.stride as int);
                                    assert(q_w + 1 <= (ss.max_count as int));
                                    vstd::arithmetic::mul::lemma_mul_inequality(q_w + 1, ss.max_count as int, ss.stride as int);
                                    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(ss.stride as int, q_w, 1);
                                }
                                if (wipe_lo == 0 && wipe_hi == (u32::MAX as u64) + 1) && qo > (u32::MAX as int) {
                                    lemma_lookup_override_opt_out_of_u32(new_ovs, r_idx, qo);
                                } else {
                                    assert(in_wipe_spec);
                                }
                                assert(spec_lookup_override_opt(new_ovs, r_idx, qo).is_none());
                                if spec_region_default_is_pub(reg.default_class, qo) {
                                    if !all_bytes_pub {
                                        if let RegionDefault::StridedPubPrefix { stride, pub_prefix_len } = reg.default_class {
                                            let ss = mc.stride_slot.unwrap();
                                            let q_w = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                                && (#[trigger] (q * (ss.stride as int)))
                                                    == w_off - (ss.start_off as int) - (ss.field_off as int);
                                            assert(qo == (ss.start_off as int) + q_w * (stride as int) + ((ss.field_off as int) + ki));
                                            assert((ss.field_off as int) + ki < (stride as int));
                                            lemma_aligned_start_stride_mod(ss.start_off, q_w, stride, (ss.field_off as int) + ki);
                                            assert(qo % (stride as int) == (ss.field_off as int) + ki);
                                            assert(false);
                                        }
                                        if let RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } = reg.default_class {
                                            if let Some(ss) = mc.stride_slot {
                                                let q_w = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                                    && (#[trigger] (q * (ss.stride as int)))
                                                        == w_off - (ss.start_off as int) - (ss.field_off as int);
                                                assert(qo == (ss.start_off as int) + q_w * (stride as int) + ((ss.field_off as int) + ki));
                                                assert(0 <= (ss.field_off as int) + ki && (ss.field_off as int) + ki < (stride as int));
                                                lemma_aligned_start_stride_mod(ss.start_off, q_w, stride, (ss.field_off as int) + ki);
                                                assert(qo % (stride as int) == (ss.field_off as int) + ki);
                                                lemma_range_inside_implies_in_secret_ranges(
                                                    num_ranges,
                                                    ranges,
                                                    ss.field_off as int,
                                                    (ss.field_off as int) + (wb as int),
                                                    (ss.field_off as int) + ki,
                                                );
                                                assert(spec_in_secret_ranges(num_ranges, ranges, qo % (stride as int)));
                                                assert(false);
                                            } else {
                                                let sr = mc.sub_range.unwrap();
                                                lemma_same_stride_slot_mod(sr.lo as int, sr.hi as int, stride as int, qo);
                                                lemma_range_inside_implies_in_secret_ranges(
                                                    num_ranges,
                                                    ranges,
                                                    (sr.lo as int) % (stride as int),
                                                    (((sr.hi as int) - 1) % (stride as int)) + 1,
                                                    qo % (stride as int),
                                                );
                                                assert(spec_in_secret_ranges(num_ranges, ranges, qo % (stride as int)));
                                                assert(false);
                                            }
                                        }
                                        assert(false);
                                    }
                                    assert(spec_abs_byte_is_pub(aw.bytes[ki]));
                                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[ki], sw_exact.bytes[ki]));
                                    assert(m_ex[a] == sw_exact.bytes[ki]);
                                    assert(rel_post.mem[a] == m_ex[a]);
                                } else {
                                    assert(rel_post.mem[a] == SecByte::Secret);
                                }
                            } else {
                                lemma_addr_outside_write_range(ea, w, a);
                                assert(m_ex[a] == rel_pre.mem[a]);
                                if in_wipe_spec {
                                    assert(spec_lookup_override_opt(new_ovs, r_idx, qo).is_none());
                                    if spec_region_default_is_pub(reg.default_class, qo) {
                                        lemma_region_one_byte_default_pub_is_public(nodes@, regions@, r_idx, old_ovs, env, a);
                                        assert(rel_post.mem[a] == m_ex[a]);
                                    } else {
                                        assert(rel_post.mem[a] == SecByte::Secret);
                                    }
                                } else {
                                    assert(spec_lookup_override_opt(new_ovs, r_idx, qo) == spec_lookup_override_opt(old_ovs, r_idx, qo));
                                    lemma_region_one_byte_unchanged_after_sync(nodes@, reg, r_idx, old_ovs, new_ovs, env, m_ex, a);
                                }
                            }
                        } else {
                            assert(!spec_regions_may_overlap(reg.kind, regions@[ra].kind));
                            assert(spec_ranges_disjoint(rbase, rlen as nat, spec_region_base(nodes@, regions@[ra], env), spec_region_len(nodes@, regions@[ra], env) as nat));
                            if (ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes() {
                                let ki = (a as int) - (ea as int);
                                assert(a == ((ea + ki) as u64));
                                assert(spec_region_contains(rbase, rlen, a));
                                assert(false);
                            }
                            lemma_addr_outside_write_range(ea, w, a);
                            assert(m_ex[a] == rel_pre.mem[a]);
                            let qo = (a as int) - (spec_region_base(nodes@, regions@[ra], env) as int);
                            assert(spec_lookup_override_opt(new_ovs, ra as u8, qo) == spec_lookup_override_opt(old_ovs, ra as u8, qo));
                            lemma_region_one_byte_unchanged_after_sync(nodes@, regions@[ra], ra as u8, old_ovs, new_ovs, env, m_ex, a);
                        }
                    };
                    lemma_m_ex_written_bytes_eq_sw(rel_pre, ea, w, sw_exact);
                    assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>|
                        #![trigger spec_mem_frame_inv_trigger(s_pre, s_post, param_env)]
                        spec_mem_frame_inv_trigger(s_pre, s_post, param_env)
                            && spec_region_invs_hold(nodes@, regions@, region_invs@, env, s_pre)
                            && (forall|a: u64| !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()) ==>
                                #[trigger] s_post.mem[a] == s_pre.mem[a])
                            && spec_written_bytes_match(m_ex, param_env, s_post.mem, ea, w)
                        implies spec_region_invs_hold(nodes@, regions@, region_invs@, env_post, s_post)
                    by {
                        assert forall|k: int| 0 <= k < w.spec_bytes() implies
                            sec_byte_matches(sw_exact.bytes[k], param_env, #[trigger] s_post.mem[(ea + k) as u64])
                        by {
                            assert((ea + 0) as u64 == ea);
                            assert(m_ex[(ea + k) as u64] == sw_exact.bytes[k]);
                            if k == 0 {
                            } else if k == 1 {
                            } else if k == 2 {
                            } else if k == 3 {
                            } else if k == 4 {
                            } else if k == 5 {
                            } else if k == 6 {
                            } else {
                                assert(k == 7);
                            }
                        };
                        lemma_fire_store_inv_trigger(env, env_post, sw_exact, param_env, s_pre, s_post);
                    };
                };
            }
            true
        }
    }
}

proof fn lemma_lookup_override_opt_out_of_u32(ovs: Seq<TrackedMemByte>, r_idx: u8, qo: int)
    requires
        qo < 0 || qo > (u32::MAX as int),
    ensures
        spec_lookup_override_opt(ovs, r_idx, qo).is_none(),
    decreases ovs.len(),
{
    if ovs.len() > 0 {
        let last = ovs[ovs.len() - 1];
        assert(0 <= (last.off as int) && (last.off as int) <= (u32::MAX as int));
        lemma_lookup_override_opt_out_of_u32(ovs.drop_last(), r_idx, qo);
    }
}

proof fn lemma_addr_outside_write_range(ea: u64, w: Width, a: u64)
    requires
        (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1,
        !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()),
    ensures
        a != ea,
        w.spec_bytes() >= 2 ==> a != ((ea + 1) as u64),
        w.spec_bytes() >= 4 ==> (a != ((ea + 2) as u64) && a != ((ea + 3) as u64)),
        w.spec_bytes() >= 8 ==> (a != ((ea + 4) as u64) && a != ((ea + 5) as u64) && a != ((ea + 6) as u64) && a != ((ea + 7) as u64)),
{
    assert(a != ea);
    if w.spec_bytes() >= 2 { assert(a != ((ea + 1) as u64)); }
    if w.spec_bytes() >= 4 {
        assert(a != ((ea + 2) as u64));
        assert(a != ((ea + 3) as u64));
    }
    if w.spec_bytes() >= 8 {
        assert(a != ((ea + 4) as u64));
        assert(a != ((ea + 5) as u64));
        assert(a != ((ea + 6) as u64));
        assert(a != ((ea + 7) as u64));
    }
}

proof fn lemma_m_ex_written_bytes_eq_sw(
    rel_pre: SpecRelState,
    ea: u64,
    w: Width,
    sw_exact: SecWord,
)
    requires
        (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1,
        spec_write_mem_rel(rel_pre, ea, w, sw_exact).is_some(),
    ensures
        forall|k: int| 0 <= k < w.spec_bytes() ==>
            spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap()[#[trigger] ((ea + k) as u64)]
                == sw_exact.bytes[k],
{
    reveal(spec_write_mem_rel);
    let m_ex = spec_write_mem_rel(rel_pre, ea, w, sw_exact).unwrap();
    assert((ea + 0) as u64 == ea);
    assert(m_ex[(ea + 0) as u64] == sw_exact.bytes[0]);
    if w.spec_bytes() >= 2 {
        assert(m_ex[(ea + 1) as u64] == sw_exact.bytes[1]);
    }
    if w.spec_bytes() >= 4 {
        assert(m_ex[(ea + 2) as u64] == sw_exact.bytes[2]);
        assert(m_ex[(ea + 3) as u64] == sw_exact.bytes[3]);
    }
    if w.spec_bytes() >= 8 {
        assert(m_ex[(ea + 4) as u64] == sw_exact.bytes[4]);
        assert(m_ex[(ea + 5) as u64] == sw_exact.bytes[5]);
        assert(m_ex[(ea + 6) as u64] == sw_exact.bytes[6]);
        assert(m_ex[(ea + 7) as u64] == sw_exact.bytes[7]);
    }
}

proof fn lemma_regions_env_valid_same_sym(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env1),
        env2.vars == env1.vars,
        env2.pub_mem == env1.pub_mem,
    ensures
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env2),
{
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env2) == spec_region_base(nodes, regions[r], env1)
        && spec_region_len(nodes, regions[r], env2) == spec_region_len(nodes, regions[r], env1)
    ) by {
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env2, env1);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env2, env1);
    };
}

proof fn lemma_write_mem_rel_writable_and_sink(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    r_idx: u8,
    w: Width,
    aw: AbsWord,
    all_bytes_pub: bool,
    env: PubEnv,
    rel_pre: SpecRelState,
    ea: u64,
    sw_exact: SecWord,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        (r_idx as int) < regions.len(),
        spec_region_is_writable(regions[r_idx as int].kind),
        regions[r_idx as int].is_sink ==> all_bytes_pub,
        all_bytes_pub == spec_abs_word_is_pub(aw, w),
        (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < w.spec_bytes() ==>
            spec_region_contains(
                spec_region_base(nodes, regions[r_idx as int], env),
                spec_region_len(nodes, regions[r_idx as int], env),
                #[trigger] ((ea + k) as u64),
            ),
        forall|r1: int, r2: int|
            0 <= r1 < regions.len() && 0 <= r2 < regions.len() && r1 != r2
                && !spec_regions_may_overlap((#[trigger] regions[r1]).kind, (#[trigger] regions[r2]).kind)
            ==> spec_ranges_disjoint(
                spec_region_base(nodes, regions[r1], env),
                spec_region_len(nodes, regions[r1], env) as nat,
                spec_region_base(nodes, regions[r2], env),
                spec_region_len(nodes, regions[r2], env) as nat,
            ),
        rel_pre.mem_readable == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes, regions, env, a)),
        rel_pre.mem_writable == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_writable(nodes, regions, env, a)),
        rel_pre.mem_sink == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_sink(nodes, regions, env, a)),
        sec_word_subsumes(spec_instantiate_word(nodes, aw, env), sw_exact, w),
    ensures
        forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] rel_pre.mem_readable[(ea + k) as u64],
        spec_write_mem_rel(rel_pre, ea, w, sw_exact).is_some(),
{
    reveal(spec_write_mem_rel);
    let reg = regions[r_idx as int];
    let rbase = spec_region_base(nodes, reg, env);
    let rlen = spec_region_len(nodes, reg, env);
    assert((ea + 0) as u64 == ea);
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] rel_pre.mem_readable[(ea + k) as u64]
    by {
        let ak = (ea + k) as u64;
        lemma_all_u64_contains(ak);
        assert(spec_region_contains(rbase, rlen, ak));
        assert(spec_region_addr_readable(nodes, regions, env, ak));
    };
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] rel_pre.mem_writable[(ea + k) as u64]
    by {
        let ak = (ea + k) as u64;
        lemma_all_u64_contains(ak);
        assert(spec_region_contains(rbase, rlen, ak));
        assert(spec_region_addr_writable(nodes, regions, env, ak));
    };
    assert forall|k: int| 0 <= k < w.spec_bytes() && #[trigger] rel_pre.mem_sink[(ea + k) as u64] implies
        match sw_exact.bytes[k] { SecByte::Public(_) => true, _ => false }
    by {
        let ak = (ea + k) as u64;
        lemma_all_u64_contains(ak);
        assert(spec_region_contains(rbase, rlen, ak));
        let rs = choose|rs: int| 0 <= rs < regions.len()
            && (#[trigger] regions[rs]).is_sink
            && spec_region_contains(spec_region_base(nodes, regions[rs], env), spec_region_len(nodes, regions[rs], env), ak);
        assert(spec_region_wf(regions[rs], nodes.len() as int));
        assert(regions[rs].kind == RegionKind::BufferRw);
        if rs != r_idx as int {
            assert(!spec_regions_may_overlap(reg.kind, regions[rs].kind));
            assert(spec_ranges_disjoint(rbase, rlen as nat, spec_region_base(nodes, regions[rs], env), spec_region_len(nodes, regions[rs], env) as nat));
            assert(false);
        }
        assert(reg.is_sink);
        assert(spec_abs_byte_is_pub(aw.bytes[k]));
        assert(sec_byte_subsumes(spec_instantiate_word(nodes, aw, env).bytes[k], sw_exact.bytes[k]));
    };
}

pub proof fn lemma_no_mem_write_preserves_invs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env_pre: PubEnv,
    env_post: PubEnv,
    rel_pre: SpecRelState,
    rel_step: SpecRelState,
    inst: X86Inst,
    inst_len: u64,
)
    requires
        spec_region_invs_basic_wf(region_invs, regions, nodes),
        env_post.vars == env_pre.vars,
        env_post.pub_mem == env_pre.pub_mem,
        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write.is_none(),
    ensures
        spec_rel_step_preserves_invs(
            nodes, regions, region_invs, env_pre, env_post, rel_pre, rel_step, inst, inst_len,
        ),
{
    reveal(spec_step_obs_ct);
    assert(spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none());
    assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
        #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
        spec_region_invs_hold(nodes, regions, region_invs, env_pre, s_pre)
            && rel_matches(rel_pre, param_env, s_pre)
            && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
            && rel_matches(rel_step, param_env, s_post)
        implies spec_region_invs_hold(nodes, regions, region_invs, env_post, s_post)
    by {
        lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s_pre);
        assert(s_post.mem == s_pre.mem);
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env_post, s_post)
        by {
            let inv = region_invs[i];
            assert(spec_region_inv_basic_wf(inv, regions, nodes));
            lemma_eval_node_same_sym(nodes, regions[inv.region_idx as int].base_node as nat, env_post, env_pre);
            lemma_eval_node_same_sym(nodes, regions[inv.region_idx as int].len_node as nat, env_post, env_pre);
            if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                lemma_eval_node_same_sym(nodes, regions[target_region as int].base_node as nat, env_post, env_pre);
                lemma_eval_node_same_sym(nodes, regions[target_region as int].len_node as nat, env_post, env_pre);
            }
            assert(spec_single_region_inv_holds(nodes, regions, inv, env_pre, s_pre));
            let rbase_pre = spec_region_base(nodes, regions[inv.region_idx as int], env_pre);
            let rlen_pre = spec_region_len(nodes, regions[inv.region_idx as int], env_pre);
            let rbase_post = spec_region_base(nodes, regions[inv.region_idx as int], env_post);
            let rlen_post = spec_region_len(nodes, regions[inv.region_idx as int], env_post);
            assert forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen_post, off) implies
                spec_inv_value_ok(nodes, regions, inv, env_post, spec_post_mem_word_concrete(s_post.mem, (rbase_post + off) as u64, inv.spec_width()))
            by {
                assert(spec_inv_slot_active(inv, rlen_pre, off));
                assert(spec_inv_value_ok(nodes, regions, inv, env_pre, spec_post_mem_word_concrete(s_pre.mem, (rbase_pre + off) as u64, inv.spec_width())));
            };
        };
    };
}

pub proof fn lemma_mem_write_preserves_invs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env_pre: PubEnv,
    env_post: PubEnv,
    rel_pre: SpecRelState,
    rel_step: SpecRelState,
    inst: X86Inst,
    inst_len: u64,
    ea: u64,
    w: Width,
)
    requires
        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write == Some((ea, spec_width_u8(w))),
        forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] rel_step.mem_readable[(ea + k) as u64],
        spec_mem_write_frame_preserves_invs(nodes, regions, region_invs, env_pre, env_post, ea, w, rel_step.mem),
    ensures
        spec_rel_step_preserves_invs(
            nodes, regions, region_invs, env_pre, env_post, rel_pre, rel_step, inst, inst_len,
        ),
{
    reveal(spec_step_obs_ct);
    assert(spec_step_obs_ct(inst, inst_len, rel_pre).mem_write == Some((ea, spec_width_u8(w))));
    assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
        #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
        spec_region_invs_hold(nodes, regions, region_invs, env_pre, s_pre)
            && rel_matches(rel_pre, param_env, s_pre)
            && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
            && rel_matches(rel_step, param_env, s_post)
        implies spec_region_invs_hold(nodes, regions, region_invs, env_post, s_post)
    by {
        lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s_pre);
        let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_pre).unwrap();
        assert(s_next == s_post);
        assert(obs == spec_step_obs_ct(inst, inst_len, rel_pre));
        assert(obs.mem_write == Some((ea, spec_width_u8(w))));
        assert((spec_width_u8(w) as int) == w.spec_bytes());
        assert((ea + 0) as u64 == ea);
        assert(rel_step.mem_readable[(ea + 0) as u64]);
        if w.spec_bytes() >= 2 {
            assert(rel_step.mem_readable[(ea + 1) as u64]);
        }
        if w.spec_bytes() >= 4 {
            assert(rel_step.mem_readable[(ea + 2) as u64]);
            assert(rel_step.mem_readable[(ea + 3) as u64]);
        }
        if w.spec_bytes() >= 8 {
            assert(rel_step.mem_readable[(ea + 4) as u64]);
            assert(rel_step.mem_readable[(ea + 5) as u64]);
            assert(rel_step.mem_readable[(ea + 6) as u64]);
            assert(rel_step.mem_readable[(ea + 7) as u64]);
        }
        assert(spec_written_bytes_match(rel_step.mem, param_env, s_post.mem, ea, w));
        assert forall|a: u64| !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()) implies
            #[trigger] s_post.mem[a] == s_pre.mem[a]
        by {};
        lemma_fire_mem_frame_inv_trigger(s_pre, s_post, param_env);
    };
}

} // verus!
