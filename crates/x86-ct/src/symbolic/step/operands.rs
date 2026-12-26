//! Subsumption and eval-node bridge lemmas, symbolic locations/operands, and fresh-load memoization.

use super::mem::*;
use super::state::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use crate::symbolic::domain::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Part 2: Symbolic Locations, Operands, & Per-Instruction Abstract Transformers
// ============================================================================

pub(crate) proof fn lemma_subsumes_word_to_public(sw_gen: SecWord, sw_exact: SecWord, w: Width)
    requires
        sec_word_subsumes(sw_gen, sw_exact, w),
        spec_word_to_public(sw_gen, w).is_some(),
    ensures
        spec_word_to_public(sw_exact, w) == spec_word_to_public(sw_gen, w),
{
    reveal(spec_word_to_public);
    assert(sec_byte_subsumes(sw_gen.bytes[0], sw_exact.bytes[0]));
    if w.spec_bytes() >= 2 {
        assert(sec_byte_subsumes(sw_gen.bytes[1], sw_exact.bytes[1]));
    }
    if w.spec_bytes() >= 4 {
        assert(sec_byte_subsumes(sw_gen.bytes[2], sw_exact.bytes[2]));
        assert(sec_byte_subsumes(sw_gen.bytes[3], sw_exact.bytes[3]));
    }
    if w.spec_bytes() >= 8 {
        assert(sec_byte_subsumes(sw_gen.bytes[4], sw_exact.bytes[4]));
        assert(sec_byte_subsumes(sw_gen.bytes[5], sw_exact.bytes[5]));
        assert(sec_byte_subsumes(sw_gen.bytes[6], sw_exact.bytes[6]));
        assert(sec_byte_subsumes(sw_gen.bytes[7], sw_exact.bytes[7]));
    }
}

pub(crate) proof fn lemma_public_masked_eq_word_subsumes(sw_exact: SecWord, va: u64, vn: u64, w: Width)
    requires
        spec_word_to_public(sw_exact, w) == Some(va),
        (va & spec_width_mask(w)) == (vn & spec_width_mask(w)),
    ensures
        sec_word_subsumes(spec_word_from_public(vn), sw_exact, w),
{
    reveal(spec_word_to_public);
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] sec_byte_subsumes(spec_word_from_public(vn).bytes[k], sw_exact.bytes[k])
    by {
        lemma_extract_byte_width_mask(va, w, k);
        lemma_extract_byte_width_mask(vn, w, k);
        match w {
            Width::W8 => {
                if let SecByte::Public(b0) = sw_exact.bytes[0] {
                    lemma_pack_extract_roundtrip(b0, 0, 0, 0, 0, 0, 0, 0);
                }
            }
            Width::W16 => {
                if let (SecByte::Public(b0), SecByte::Public(b1)) = (sw_exact.bytes[0], sw_exact.bytes[1]) {
                    lemma_pack_extract_roundtrip(b0, b1, 0, 0, 0, 0, 0, 0);
                }
            }
            Width::W32 => {
                if let (SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3)) =
                    (sw_exact.bytes[0], sw_exact.bytes[1], sw_exact.bytes[2], sw_exact.bytes[3])
                {
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, 0, 0, 0, 0);
                }
            }
            Width::W64 => {
                if let (
                    SecByte::Public(b0), SecByte::Public(b1), SecByte::Public(b2), SecByte::Public(b3),
                    SecByte::Public(b4), SecByte::Public(b5), SecByte::Public(b6), SecByte::Public(b7),
                ) = (
                    sw_exact.bytes[0], sw_exact.bytes[1], sw_exact.bytes[2], sw_exact.bytes[3],
                    sw_exact.bytes[4], sw_exact.bytes[5], sw_exact.bytes[6], sw_exact.bytes[7],
                ) {
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
                }
            }
        }
    };
}

pub(crate) proof fn lemma_and_or_cmov_word_monotone(
    g1: SecWord,
    s1: SecWord,
    g2: SecWord,
    s2: SecWord,
    w: Width,
)
    requires
        sec_word_subsumes(g1, s1, w),
        sec_word_subsumes(g2, s2, w),
    ensures
        sec_word_subsumes(spec_and_sec_word(g1, g2), spec_and_sec_word(s1, s2), w),
        sec_word_subsumes(spec_or_sec_word(g1, g2), spec_or_sec_word(s1, s2), w),
        sec_word_subsumes(spec_cmov_merge_word(g1, g2), spec_cmov_merge_word(s1, s2), w),
{
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] sec_byte_subsumes(spec_and_sec_word(g1, g2).bytes[k], spec_and_sec_word(s1, s2).bytes[k])
    by {
        assert(sec_byte_subsumes(g1.bytes[k], s1.bytes[k]));
        assert(sec_byte_subsumes(g2.bytes[k], s2.bytes[k]));
        if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {}
        else if k == 4 {} else if k == 5 {} else if k == 6 {} else {}
    };
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] sec_byte_subsumes(spec_or_sec_word(g1, g2).bytes[k], spec_or_sec_word(s1, s2).bytes[k])
    by {
        assert(sec_byte_subsumes(g1.bytes[k], s1.bytes[k]));
        assert(sec_byte_subsumes(g2.bytes[k], s2.bytes[k]));
        if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {}
        else if k == 4 {} else if k == 5 {} else if k == 6 {} else {}
    };
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] sec_byte_subsumes(spec_cmov_merge_word(g1, g2).bytes[k], spec_cmov_merge_word(s1, s2).bytes[k])
    by {
        assert(sec_byte_subsumes(g1.bytes[k], s1.bytes[k]));
        assert(sec_byte_subsumes(g2.bytes[k], s2.bytes[k]));
        if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {}
        else if k == 4 {} else if k == 5 {} else if k == 6 {} else {}
    };
}

pub(crate) proof fn lemma_sec_word_subsumes_trans(w1: SecWord, w2: SecWord, w3: SecWord, w: Width)
    requires
        sec_word_subsumes(w1, w2, w),
        sec_word_subsumes(w2, w3, w),
    ensures
        sec_word_subsumes(w1, w3, w),
{
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        #[trigger] sec_byte_subsumes(w1.bytes[k], w3.bytes[k])
    by {
        assert(sec_byte_subsumes(w1.bytes[k], w2.bytes[k]));
        assert(sec_byte_subsumes(w2.bytes[k], w3.bytes[k]));
    };
}

pub(crate) proof fn lemma_zero_extend_subsumes(g: SecWord, s: SecWord, src_w: Width, dst_w: Width)
    requires
        sec_word_subsumes(g, s, src_w),
    ensures
        sec_word_subsumes(spec_zero_extend_rel(g, src_w), spec_zero_extend_rel(s, src_w), dst_w),
{
    assert forall|k: int| 0 <= k < dst_w.spec_bytes() implies
        #[trigger] sec_byte_subsumes(spec_zero_extend_rel(g, src_w).bytes[k], spec_zero_extend_rel(s, src_w).bytes[k])
    by {
        if k < src_w.spec_bytes() {
            assert(sec_byte_subsumes(g.bytes[k], s.bytes[k]));
        }
        if k == 0 {
        } else if k == 1 {
        } else if k == 2 {
        } else if k == 3 {
        } else if k == 4 {
        } else if k == 5 {
        } else if k == 6 {
        } else {
        }
    };
}

proof fn lemma_rel_core_update_subsumes(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    old_regs: Seq<AbsByte>,
    new_regs: Seq<AbsByte>,
    old_sf: SymFlags,
    new_sf: SymFlags,
    old_rip: u64,
    new_rip: u64,
    ovs: Seq<TrackedMemByte>,
    env: PubEnv,
    exact_regs: Seq<SecByte>,
    exact_sf: RelFlags,
)
    requires
        old_regs.len() == 128,
        new_regs.len() == 128,
        exact_regs.len() == 128,
        new_sf.if_flag == old_sf.if_flag,
        forall|i: int| 0 <= i < 128 ==>
            #[trigger] sec_byte_subsumes(spec_instantiate_regs(nodes, new_regs, env)[i], exact_regs[i]),
        rel_flags_subsumes(spec_instantiate_flags(nodes, new_sf, env), exact_sf),
    ensures
        ({
            let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_sf, old_rip, ovs, env);
            let rel_post = spec_instantiate_rel(nodes, regions, new_regs, new_sf, new_rip, ovs, env);
            rel_subsumes(rel_post, SpecRelState { regs: exact_regs, flags: exact_sf, rip: new_rip, ..rel_pre })
        }),
{
}

pub(crate) proof fn lemma_alu_logic_cf_af_of_false(bin_op: AluOp, w: Width, va: u64, vb: u64, cf_b: bool)
    requires
        bin_op == AluOp::And || bin_op == AluOp::Or || bin_op == AluOp::Xor || bin_op == AluOp::Test,
    ensures
        ({
            let f = spec_compute_alu(bin_op, w, va, vb, cf_b, false).1;
            !f.cf && !f.af && !f.of
        }),
{
    reveal(spec_compute_alu);
}

pub(crate) proof fn lemma_div_width_mask_invariance(
    signed: bool,
    w: Width,
    lo1: u64,
    lo2: u64,
    hi1: u64,
    hi2: u64,
    d1: u64,
    d2: u64,
)
    requires
        if w == Width::W8 {
            (lo1 & 0xffffu64) == (lo2 & 0xffffu64) && hi1 == 0u64 && hi2 == 0u64
        } else {
            (lo1 & spec_width_mask(w)) == (lo2 & spec_width_mask(w))
                && (hi1 & spec_width_mask(w)) == (hi2 & spec_width_mask(w))
        },
        (d1 & spec_width_mask(w)) == (d2 & spec_width_mask(w)),
    ensures
        spec_compute_div(signed, w, lo1, hi1, d1) == spec_compute_div(signed, w, lo2, hi2, d2),
{
    reveal(spec_compute_div);
    if w == Width::W64 {
        assert(
            (lo1 & 0xffff_ffff_ffff_ffffu64) == lo1
            && (lo2 & 0xffff_ffff_ffff_ffffu64) == lo2
            && (hi1 & 0xffff_ffff_ffff_ffffu64) == hi1
            && (hi2 & 0xffff_ffff_ffff_ffffu64) == hi2
        ) by (bit_vector);
    }
}

pub(crate) proof fn lemma_eval_alu_val_any_cf_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    bin_op: AluOp,
    w: Width,
    a: u16,
    b: u16,
    cf_in: AbsFlagPub,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::AluVal { bin_op, w, a, b, cf_in }),
    ensures
        spec_eval_node(nodes, idx, env)
            == spec_compute_alu(
                bin_op,
                w,
                spec_eval_node(nodes, a as nat, env),
                spec_eval_node(nodes, b as nat, env),
                spec_eval_abs_flag_pub(nodes, cf_in, env),
                false,
            ).0,
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_alu_val);
}

pub(crate) proof fn lemma_eval_unary_val_direct(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    un_op: UnaryOp,
    w: Width,
    a: u16,
    f_dummy: ArchFlags,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::UnaryVal { un_op, w, a }),
        f_dummy == (ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false }),
    ensures
        spec_eval_node(nodes, idx, env)
            == spec_compute_unary(un_op, w, spec_eval_node(nodes, a as nat, env), f_dummy).0,
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_unary_val);
}

pub(crate) proof fn lemma_eval_shift_flag_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    sh_op: ShiftOp,
    w: Width,
    a: u16,
    cnt: u16,
    which: FlagId,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::ShiftFlag { sh_op, w, a, cnt, which }),
    ensures
        (spec_eval_node(nodes, idx, env) != 0u64)
            == spec_pick_arch_flag(
                spec_compute_shift(
                    sh_op,
                    w,
                    spec_eval_node(nodes, a as nat, env),
                    spec_extract_byte(spec_eval_node(nodes, cnt as nat, env), 0),
                    spec_dummy_arch_flags(),
                ).1,
                which,
            ),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_shift_flag);
}

pub(crate) proof fn lemma_eval_dshift_val_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    left: bool,
    w: Width,
    dst: u16,
    src: u16,
    cnt: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::DoubleShiftVal { left, w, dst, src, cnt }),
    ensures
        spec_eval_node(nodes, idx, env)
            == spec_compute_double_shift(
                left,
                w,
                spec_eval_node(nodes, dst as nat, env),
                spec_eval_node(nodes, src as nat, env),
                spec_extract_byte(spec_eval_node(nodes, cnt as nat, env), 0),
                spec_dummy_arch_flags(),
            ).0,
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_dshift_val);
}

pub(crate) proof fn lemma_eval_dshift_flag_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    left: bool,
    w: Width,
    dst: u16,
    src: u16,
    cnt: u16,
    which: FlagId,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::DoubleShiftFlag { left, w, dst, src, cnt, which }),
    ensures
        (spec_eval_node(nodes, idx, env) != 0u64)
            == spec_pick_arch_flag(
                spec_compute_double_shift(
                    left,
                    w,
                    spec_eval_node(nodes, dst as nat, env),
                    spec_eval_node(nodes, src as nat, env),
                    spec_extract_byte(spec_eval_node(nodes, cnt as nat, env), 0),
                    spec_dummy_arch_flags(),
                ).1,
                which,
            ),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_dshift_flag);
}

pub(crate) proof fn lemma_eval_cqo_val_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    w: Width,
    a: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::CqoVal { w, a }),
    ensures
        spec_eval_node(nodes, idx, env)
            == (if (spec_eval_node(nodes, a as nat, env) & spec_width_sign_bit(w)) != 0u64 {
                spec_width_mask(w)
            } else {
                0u64
            }),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub(crate) proof fn lemma_eval_mul_hi_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    signed: bool,
    w: Width,
    a: u16,
    b: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::MulHi { signed, w, a, b }),
    ensures
        spec_eval_node(nodes, idx, env)
            == spec_compute_mul128(
                signed,
                w,
                spec_eval_node(nodes, a as nat, env),
                spec_eval_node(nodes, b as nat, env),
            ).1,
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_mul_hi);
}

pub(crate) proof fn lemma_eval_mul_ovf_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    signed: bool,
    w: Width,
    a: u16,
    b: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::MulOvf { signed, w, a, b }),
    ensures
        (spec_eval_node(nodes, idx, env) != 0u64)
            == spec_compute_mul128(
                signed,
                w,
                spec_eval_node(nodes, a as nat, env),
                spec_eval_node(nodes, b as nat, env),
            ).2,
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_mul_ovf);
}

pub(crate) proof fn lemma_eval_div_quot_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    signed: bool,
    w: Width,
    lo: u16,
    hi: u16,
    div: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::DivQuot { signed, w, lo, hi, div }),
    ensures
        spec_eval_node(nodes, idx, env)
            == match spec_compute_div(
                signed,
                w,
                spec_eval_node(nodes, lo as nat, env),
                spec_eval_node(nodes, hi as nat, env),
                spec_eval_node(nodes, div as nat, env),
            ) {
                Some((q, _r)) => q,
                None => 0u64,
            },
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub(crate) proof fn lemma_eval_div_rem_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    signed: bool,
    w: Width,
    lo: u16,
    hi: u16,
    div: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::DivRem { signed, w, lo, hi, div }),
    ensures
        spec_eval_node(nodes, idx, env)
            == match spec_compute_div(
                signed,
                w,
                spec_eval_node(nodes, lo as nat, env),
                spec_eval_node(nodes, hi as nat, env),
                spec_eval_node(nodes, div as nat, env),
            ) {
                Some((_q, r)) => r,
                None => 0u64,
            },
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub(crate) proof fn lemma_eval_bt_cf_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    w: Width,
    a: u16,
    bit_off: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::BtCf { w, a, bit_off }),
    ensures
        (spec_eval_node(nodes, idx, env) != 0u64) == ({
            let va = spec_eval_node(nodes, a as nat, env);
            let vb = spec_eval_node(nodes, bit_off as nat, env);
            let bidx = vb & spec_width_bits(w).wrapping_sub(1u64);
            ((va >> bidx) & 1u64) != 0u64
        }),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub(crate) proof fn lemma_eval_bit_set_val_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    w: Width,
    a: u16,
    bit_off: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::BitSetVal { w, a, bit_off }),
    ensures
        spec_eval_node(nodes, idx, env) == ({
            let va = spec_eval_node(nodes, a as nat, env);
            let vb = spec_eval_node(nodes, bit_off as nat, env);
            let bidx = vb & spec_width_bits(w).wrapping_sub(1u64);
            (va | (1u64 << bidx)) & spec_width_mask(w)
        }),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub(crate) proof fn lemma_eval_ite_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    cond: AbsFlagPub,
    t_val: u16,
    f_val: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::Ite { cond, t_val, f_val }),
    ensures
        spec_eval_node(nodes, idx, env)
            == (if spec_eval_abs_flag_pub(nodes, cond, env) {
                spec_eval_node(nodes, t_val as nat, env)
            } else {
                spec_eval_node(nodes, f_val as nat, env)
            }),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

pub(crate) proof fn lemma_eval_setcc_val_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    cond: AbsFlagPub,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::SetccVal { cond }),
    ensures
        spec_eval_node(nodes, idx, env)
            == (if spec_eval_abs_flag_pub(nodes, cond, env) { 1u64 } else { 0u64 }),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

// ============================================================================
// Symbolic Locations (`SymDstLoc`) & Operand Helpers
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SymDstLoc {
    Reg(u8),
    Mem(MemAccessCert),
}

pub open spec fn spec_sym_loc_wf(
    loc: SymDstLoc,
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    w: Width,
) -> bool {
    match loc {
        SymDstLoc::Reg(r) => r < 16u8,
        SymDstLoc::Mem(mc) =>
            (mc.addr_node as nat) < nodes.len()
            && (mc.region_idx as nat) < regions.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                    && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
                ==> #[trigger] spec_mem_access_valid(nodes, regions, w, mc, env)),
    }
}

pub open spec fn spec_eval_sym_loc(nodes: Seq<SymNode>, loc: SymDstLoc, env: PubEnv) -> DstLoc {
    match loc {
        SymDstLoc::Reg(r) => DstLoc::RegLoc(r),
        SymDstLoc::Mem(mc) => DstLoc::MemLoc(spec_eval_node(nodes, mc.addr_node as nat, env)),
    }
}

pub open spec fn spec_dst_loc_mem_write(dloc: DstLoc, w: Width) -> Option<(u64, u8)> {
    match dloc {
        DstLoc::RegLoc(_) => None,
        DstLoc::MemLoc(ea) => Some((ea, spec_width_u8(w))),
    }
}

pub fn resolve_rm_sym(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    regs: &[AbsByte; 128],
    rm: RegOrMem,
    w: Width,
    fallthrough: u64,
    mc_opt: Option<MemAccessCert>,
) -> (out: Option<SymDstLoc>)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(regs@, nodes@.len() as int),
    ensures
        match out {
            None => true,
            Some(loc) => (
                spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, w)
                && matches!(loc, SymDstLoc::Mem(_)) == matches!(rm, RegOrMem::Mem(_))
                && (forall|env: PubEnv, rel: SpecRelState|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && rel.regs == #[trigger] spec_instantiate_regs(nodes@, regs@, env)
                    ==> ({
                        let r = #[trigger] spec_resolve_rm_ct(rel, rm, w, fallthrough);
                        r.is_some()
                            && r.unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && r.unwrap().1 == spec_dst_loc_mem_write(spec_eval_sym_loc(nodes@, loc, env), w)
                    }))
            ),
        },
{
    match rm {
        RegOrMem::Reg(r) => {
            if r < 16 {
                Some(SymDstLoc::Reg(r))
            } else {
                None
            }
        }
        RegOrMem::Mem(addr) => {
            let Some(mc) = mc_opt else { return None; };
            if !check_mem_addr_is_node(nodes, num_vars, steps, regs, addr, fallthrough, &mc) {
                return None;
            }
            if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, w, &mc) {
                return None;
            }
            Some(SymDstLoc::Mem(mc))
        }
    }
}

pub fn read_loc_sym(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    regs: &[AbsByte; 128],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    loc: SymDstLoc,
    w: Width,
    has_rex: bool,
) -> (out: Option<AbsWord>)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        spec_abs_regs_wf(regs@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
        spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, w),
    ensures
        match out {
            None => true,
            Some(aw) => (
                spec_abs_word_wf(aw, nodes@.len() as int)
                && (!matches!(loc, SymDstLoc::Mem(_)) ==> (*final(bound_load) == *old(bound_load) && *final(cur_var) == *old(cur_var)))
                && spec_load_bind_step_ok(
                    nodes@, regions@, rdata_base, rdata@, steps@,
                    overrides@.subrange(0, ov_len as int),
                    bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
                )
                && (forall|env: PubEnv, sf: SymFlags, rip: u64|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        overrides@.subrange(0, ov_len as int), *final(bound_load), env,
                    )
                    ==> ({
                        let rel = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, regs@, sf, rip, overrides@.subrange(0, ov_len as int), env,
                        );
                        let dloc = spec_eval_sym_loc(nodes@, loc, env);
                        spec_read_loc_ct(rel, dloc, w, has_rex).is_some()
                            && sec_word_subsumes(
                                spec_instantiate_word(nodes@, aw, env),
                                spec_read_loc_ct(rel, dloc, w, has_rex).unwrap(),
                                w,
                            )
                    }))
            ),
        },
{
    match loc {
        SymDstLoc::Reg(r) => {
            let aw = read_reg_abs_exec(regs, r, w, has_rex, Ghost(nodes@.len() as int));
            Some(aw)
        }
        SymDstLoc::Mem(mc) => {
            let Some(aw) = read_mem_abs_exec(
                nodes, num_vars, regions, steps, rdata_base, rdata,
                overrides, ov_len, bctx, cur_var, bound_load, w, &mc,
            ) else {
                return None;
            };
            proof {
                let ovs = overrides@.subrange(0, ov_len as int);
                assert forall|env: PubEnv, sf: SymFlags, rip: u64|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, regs@, sf, rip, ovs, env,
                        );
                        let dloc = spec_eval_sym_loc(nodes@, loc, env);
                        spec_read_loc_ct(rel, dloc, w, has_rex).is_some()
                            && sec_word_subsumes(
                                spec_instantiate_word(nodes@, aw, env),
                                spec_read_loc_ct(rel, dloc, w, has_rex).unwrap(),
                                w,
                            )
                    })
                by {
                    let _ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rel = spec_instantiate_rel(
                        nodes@, regions@, regs@, sf, rip, ovs, env,
                    );
                    assert forall|k: int| 0 <= k < w.spec_bytes() implies
                        sec_byte_subsumes(
                            #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                            spec_read_loc_ct(rel, spec_eval_sym_loc(nodes@, loc, env), w, has_rex).unwrap().bytes[k],
                        )
                    by {};
                };
            }
            Some(aw)
        }
    }
}

pub fn read_operand_sym(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    regs: &[AbsByte; 128],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    op: Operand,
    w: Width,
    has_rex: bool,
    fallthrough: u64,
    mc_opt: Option<MemAccessCert>,
) -> (out: Option<AbsWord>)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(regs@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
    ensures
        match out {
            None => true,
            Some(aw) => (
                spec_abs_word_wf(aw, nodes@.len() as int)
                && (!matches!(op, Operand::Mem(_)) ==> (*final(bound_load) == *old(bound_load) && *final(cur_var) == *old(cur_var)))
                && spec_load_bind_step_ok(
                    nodes@, regions@, rdata_base, rdata@, steps@,
                    overrides@.subrange(0, ov_len as int),
                    bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
                )
                && (forall|env: PubEnv, sf: SymFlags, rip: u64|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        overrides@.subrange(0, ov_len as int), *final(bound_load), env,
                    )
                    ==> ({
                        let rel = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, regs@, sf, rip, overrides@.subrange(0, ov_len as int), env,
                        );
                        let rop = spec_read_operand_ct(rel, op, w, has_rex, fallthrough);
                        rop.is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), rop.unwrap().0, w)
                            && (!matches!(op, Operand::Mem(_)) ==> rop.unwrap().1.is_none())
                    }))
            ),
        },
{
    match op {
        Operand::Imm(imm) => {
            let aw = word_from_const_u64(imm & width_mask(w));
            Some(aw)
        }
        Operand::Reg(r) => {
            if r >= 16 {
                return None;
            }
            let aw = read_reg_abs_exec(regs, r, w, has_rex, Ghost(nodes@.len() as int));
            Some(aw)
        }
        Operand::Mem(addr) => {
            let Some(mc) = mc_opt else { return None; };
            if !check_mem_addr_is_node(nodes, num_vars, steps, regs, addr, fallthrough, &mc) {
                return None;
            }
            if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, w, &mc) {
                return None;
            }
            let Some(aw) = read_mem_abs_exec(
                nodes, num_vars, regions, steps, rdata_base, rdata,
                overrides, ov_len, bctx, cur_var, bound_load, w, &mc,
            ) else {
                return None;
            };
            proof {
                let ovs = overrides@.subrange(0, ov_len as int);
                assert forall|env: PubEnv, sf: SymFlags, rip: u64|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, regs@, sf, rip, ovs, env,
                        );
                        let rop = spec_read_operand_ct(rel, op, w, has_rex, fallthrough);
                        rop.is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), rop.unwrap().0, w)
                            && (!matches!(op, Operand::Mem(_)) ==> rop.unwrap().1.is_none())
                    })
                by {
                    let _ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rel = spec_instantiate_rel(
                        nodes@, regions@, regs@, sf, rip, ovs, env,
                    );
                    assert(spec_eval_addr_ct(rel, addr, fallthrough) == Some(_ea));
                    assert forall|k: int| 0 <= k < w.spec_bytes() implies
                        sec_byte_subsumes(
                            #[trigger] spec_instantiate_word(nodes@, aw, env).bytes[k],
                            spec_read_operand_ct(rel, op, w, has_rex, fallthrough).unwrap().0.bytes[k],
                        )
                    by {};
                };
            }
            Some(aw)
        }
    }
}

#[verifier::rlimit(40)]
pub fn write_loc_sym(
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
    loc: SymDstLoc,
    w: Width,
    has_rex: bool,
    aw: AbsWord,
    new_sf: SymFlags,
    fallthrough: u64,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, w),
        spec_abs_word_wf(aw, nodes@.len() as int),
        spec_sym_flags_wf(new_sf, nodes@.len() as int),
        new_sf.if_flag == old(core).flags.if_flag,
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == fallthrough
            && (forall|env: PubEnv, sw_exact: SecWord, rf_exact: RelFlags|
                #![trigger
                    sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w),
                    rel_flags_subsumes(spec_instantiate_flags(nodes@, new_sf, env), rf_exact)
                ]
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                    && rel_flags_subsumes(spec_instantiate_flags(nodes@, new_sf, env), rf_exact)
                ==> ({
                    let rel_pre = spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    let dloc = spec_eval_sym_loc(nodes@, loc, env);
                    spec_write_loc_ct(rel_pre, dloc, w, has_rex, sw_exact, rf_exact, fallthrough).is_some()
                        && ({
                            let rel_step = spec_write_loc_ct(rel_pre, dloc, w, has_rex, sw_exact, rf_exact, fallthrough).unwrap();
                            let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
                            let rel_post = spec_instantiate_rel(
                                nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip,
                                final(overrides)@.subrange(0, *final(ov_len) as int), env_post,
                            );
                            rel_subsumes(rel_post, rel_step)
                                && (forall|inst: X86Inst, inst_len: u64|
                                    spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write
                                        == spec_dst_loc_mem_write(dloc, w)
                                    ==> #[trigger] spec_rel_step_preserves_invs(
                                        nodes@, regions@, region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len,
                                    ))
                        })
                }))
        ),
{
    match loc {
        SymDstLoc::Reg(r) => {
            write_reg_abs_exec(&mut core.regs, r, w, has_rex, aw, Ghost(nodes@.len() as int));
            core.flags = new_sf;
            core.rip = fallthrough;
            proof {
                reveal(spec_write_loc_ct);
                assert forall|env: PubEnv, sw_exact: SecWord, rf_exact: RelFlags|
                    #![trigger
                        sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w),
                        rel_flags_subsumes(spec_instantiate_flags(nodes@, new_sf, env), rf_exact)
                    ]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                        && rel_flags_subsumes(spec_instantiate_flags(nodes@, new_sf, env), rf_exact)
                    implies ({
                        let rel_pre = spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let dloc = spec_eval_sym_loc(nodes@, loc, env);
                        spec_write_loc_ct(rel_pre, dloc, w, has_rex, sw_exact, rf_exact, fallthrough).is_some()
                            && ({
                                let rel_step = spec_write_loc_ct(rel_pre, dloc, w, has_rex, sw_exact, rf_exact, fallthrough).unwrap();
                                let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
                                let rel_post = spec_instantiate_rel(
                                    nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip,
                                    final(overrides)@.subrange(0, *final(ov_len) as int), env_post,
                                );
                                rel_subsumes(rel_post, rel_step)
                                    && (forall|inst: X86Inst, inst_len: u64|
                                        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write
                                            == spec_dst_loc_mem_write(dloc, w)
                                        ==> #[trigger] spec_rel_step_preserves_invs(
                                            nodes@, regions@, region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len,
                                        ))
                            })
                    })
                by {
                    let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    assert(final(overrides)@.subrange(0, *final(ov_len) as int) == ovs);
                    let dloc = spec_eval_sym_loc(nodes@, loc, env);
                    let rel_step = spec_write_loc_ct(rel_pre, dloc, w, has_rex, sw_exact, rf_exact, fallthrough).unwrap();
                    assert(rel_step.mem == rel_pre.mem);
                    lemma_sync_rw_pub_mem_unchanged(
                        nodes@, regions@,
                        final(core).regs@, final(core).flags, final(core).rip,
                        old(core).regs@, old(core).flags, old(core).rip,
                        ovs, env,
                    );
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs,
                        rel_pre.regs,
                        r,
                        w,
                        has_rex,
                        spec_instantiate_word(nodes@, aw, env),
                        sw_exact,
                    );
                    let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
                    assert forall|inst: X86Inst, inst_len: u64|
                        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write == spec_dst_loc_mem_write(dloc, w)
                        implies #[trigger] spec_rel_step_preserves_invs(
                            nodes@, regions@, region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len,
                        )
                    by {
                        lemma_no_mem_write_preserves_invs(
                            nodes@, regions@, region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len,
                        );
                    };
                };
            }
            true
        }
        SymDstLoc::Mem(mc) => {
            if !write_mem_abs_exec(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, overrides, ov_len, w, aw, &mc) {
                return false;
            }
            core.flags = new_sf;
            core.rip = fallthrough;
            proof {
                reveal(spec_write_loc_ct);
                assert forall|env: PubEnv, sw_exact: SecWord, rf_exact: RelFlags|
                    #![trigger
                        sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w),
                        rel_flags_subsumes(spec_instantiate_flags(nodes@, new_sf, env), rf_exact)
                    ]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, w)
                        && rel_flags_subsumes(spec_instantiate_flags(nodes@, new_sf, env), rf_exact)
                    implies ({
                        let rel_pre = spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let dloc = spec_eval_sym_loc(nodes@, loc, env);
                        spec_write_loc_ct(rel_pre, dloc, w, has_rex, sw_exact, rf_exact, fallthrough).is_some()
                            && ({
                                let rel_step = spec_write_loc_ct(rel_pre, dloc, w, has_rex, sw_exact, rf_exact, fallthrough).unwrap();
                                let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
                                let rel_post = spec_instantiate_rel(
                                    nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip,
                                    final(overrides)@.subrange(0, *final(ov_len) as int), env_post,
                                );
                                rel_subsumes(rel_post, rel_step)
                                    && (forall|inst: X86Inst, inst_len: u64|
                                        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write
                                            == spec_dst_loc_mem_write(dloc, w)
                                        ==> #[trigger] spec_rel_step_preserves_invs(
                                            nodes@, regions@, region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len,
                                        ))
                            })
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, w, mc, env));
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let new_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                    let dloc = spec_eval_sym_loc(nodes@, loc, env);
                    let rel_step = spec_write_loc_ct(rel_pre, dloc, w, has_rex, sw_exact, rf_exact, fallthrough).unwrap();
                    let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
                    let rel_mem_only = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, new_ovs, env_post);
                    let rel_post = spec_instantiate_rel(nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, new_ovs, env_post);

                    assert forall|i: int| 0 <= i < 128 implies #[trigger] rel_post.regs[i] == rel_pre.regs[i] by {
                        if let AbsByte::PubExpr { node, .. } = final(core).regs@[i] {
                            lemma_eval_node_same_sym(nodes@, node as nat, env_post, env);
                        }
                    };
                    if let AbsFlag::Sym(n) = new_sf.cf { lemma_eval_node_same_sym(nodes@, n as nat, env_post, env); }
                    if let AbsFlag::Sym(n) = new_sf.pf { lemma_eval_node_same_sym(nodes@, n as nat, env_post, env); }
                    if let AbsFlag::Sym(n) = new_sf.af { lemma_eval_node_same_sym(nodes@, n as nat, env_post, env); }
                    if let AbsFlag::Sym(n) = new_sf.zf { lemma_eval_node_same_sym(nodes@, n as nat, env_post, env); }
                    if let AbsFlag::Sym(n) = new_sf.sf { lemma_eval_node_same_sym(nodes@, n as nat, env_post, env); }
                    if let AbsFlag::Sym(n) = new_sf.of { lemma_eval_node_same_sym(nodes@, n as nat, env_post, env); }
                    if let AbsFlag::Sym(n) = new_sf.df { lemma_eval_node_same_sym(nodes@, n as nat, env_post, env); }
                    if let AbsFlag::Sym(n) = new_sf.if_flag { lemma_eval_node_same_sym(nodes@, n as nat, env_post, env); }

                    assert forall|r: int| 0 <= r < regions@.len() implies (
                        spec_region_base(nodes@, #[trigger] regions@[r], env_post) == spec_region_base(nodes@, regions@[r], env)
                        && spec_region_len(nodes@, regions@[r], env_post) == spec_region_len(nodes@, regions@[r], env)
                    ) by {
                        lemma_eval_node_same_sym(nodes@, regions@[r].base_node as nat, env_post, env);
                        lemma_eval_node_same_sym(nodes@, regions@[r].len_node as nat, env_post, env);
                    };
                    assert forall|a: u64|
                        spec_region_addr_readable(nodes@, regions@, env_post, a) == spec_region_addr_readable(nodes@, regions@, env, a)
                        && spec_region_addr_writable(nodes@, regions@, env_post, a) == spec_region_addr_writable(nodes@, regions@, env, a)
                        && spec_region_addr_sink(nodes@, regions@, env_post, a) == spec_region_addr_sink(nodes@, regions@, env, a)
                        && spec_region_addr_dma(nodes@, regions@, env_post, a) == spec_region_addr_dma(nodes@, regions@, env, a)
                    by {
                        if spec_region_addr_readable(nodes@, regions@, env_post, a) {
                            let r = choose|r: int| 0 <= r < regions@.len() && spec_region_contains(spec_region_base(nodes@, #[trigger] regions@[r], env_post), spec_region_len(nodes@, regions@[r], env_post), a);
                            assert(spec_region_contains(spec_region_base(nodes@, regions@[r], env), spec_region_len(nodes@, regions@[r], env), a));
                        }
                        if spec_region_addr_readable(nodes@, regions@, env, a) {
                            let r = choose|r: int| 0 <= r < regions@.len() && spec_region_contains(spec_region_base(nodes@, #[trigger] regions@[r], env), spec_region_len(nodes@, regions@[r], env), a);
                            assert(spec_region_contains(spec_region_base(nodes@, regions@[r], env_post), spec_region_len(nodes@, regions@[r], env_post), a));
                        }
                        if spec_region_addr_writable(nodes@, regions@, env_post, a) {
                            let r = choose|r: int| 0 <= r < regions@.len() && spec_region_is_writable((#[trigger] regions@[r]).kind) && spec_region_contains(spec_region_base(nodes@, regions@[r], env_post), spec_region_len(nodes@, regions@[r], env_post), a);
                            assert(spec_region_contains(spec_region_base(nodes@, regions@[r], env), spec_region_len(nodes@, regions@[r], env), a));
                        }
                        if spec_region_addr_writable(nodes@, regions@, env, a) {
                            let r = choose|r: int| 0 <= r < regions@.len() && spec_region_is_writable((#[trigger] regions@[r]).kind) && spec_region_contains(spec_region_base(nodes@, regions@[r], env), spec_region_len(nodes@, regions@[r], env), a);
                            assert(spec_region_contains(spec_region_base(nodes@, regions@[r], env_post), spec_region_len(nodes@, regions@[r], env_post), a));
                        }
                        if spec_region_addr_sink(nodes@, regions@, env_post, a) {
                            let r = choose|r: int| 0 <= r < regions@.len() && (#[trigger] regions@[r]).is_sink && spec_region_contains(spec_region_base(nodes@, regions@[r], env_post), spec_region_len(nodes@, regions@[r], env_post), a);
                            assert(spec_region_contains(spec_region_base(nodes@, regions@[r], env), spec_region_len(nodes@, regions@[r], env), a));
                        }
                        if spec_region_addr_sink(nodes@, regions@, env, a) {
                            let r = choose|r: int| 0 <= r < regions@.len() && (#[trigger] regions@[r]).is_sink && spec_region_contains(spec_region_base(nodes@, regions@[r], env), spec_region_len(nodes@, regions@[r], env), a);
                            assert(spec_region_contains(spec_region_base(nodes@, regions@[r], env_post), spec_region_len(nodes@, regions@[r], env_post), a));
                        }
                        if spec_region_addr_dma(nodes@, regions@, env_post, a) {
                            let r = choose|r: int| 0 <= r < regions@.len() && (#[trigger] regions@[r]).is_dma && spec_region_contains(spec_region_base(nodes@, regions@[r], env_post), spec_region_len(nodes@, regions@[r], env_post), a);
                            assert(spec_region_contains(spec_region_base(nodes@, regions@[r], env), spec_region_len(nodes@, regions@[r], env), a));
                        }
                        if spec_region_addr_dma(nodes@, regions@, env, a) {
                            let r = choose|r: int| 0 <= r < regions@.len() && (#[trigger] regions@[r]).is_dma && spec_region_contains(spec_region_base(nodes@, regions@[r], env), spec_region_len(nodes@, regions@[r], env), a);
                            assert(spec_region_contains(spec_region_base(nodes@, regions@[r], env_post), spec_region_len(nodes@, regions@[r], env_post), a));
                        }
                    };
                    assert(rel_post.regs =~= rel_pre.regs);
                    assert(rel_post.mem_readable =~= rel_pre.mem_readable);
                    assert(rel_post.mem_writable =~= rel_pre.mem_writable);
                    assert(rel_post.mem_sink =~= rel_pre.mem_sink);
                    assert(rel_post.mem_dma =~= rel_pre.mem_dma);
                    assert(rel_post.mem == rel_mem_only.mem);

                    assert forall|inst: X86Inst, inst_len: u64|
                        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write == spec_dst_loc_mem_write(dloc, w)
                        implies #[trigger] spec_rel_step_preserves_invs(
                            nodes@, regions@, region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len,
                        )
                    by {
                        lemma_mem_write_preserves_invs(
                            nodes@, regions@, region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len, ea, w,
                        );
                    };
                };
            }
            true
        }
    }
}

// ============================================================================
// Per-Group Symbolic Instruction Transformers (Groups 1..4)
// ============================================================================

pub open spec fn spec_rel_step_post_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    final_core: SymCoreState,
    final_ovs: Seq<TrackedMemByte>,
    inst: X86Inst,
    inst_len: u64,
    env: PubEnv,
    rel_pre: SpecRelState,
    opt_step: Option<SpecRelState>,
) -> bool {
    opt_step.is_some()
        && ({
            let rel_step = opt_step.unwrap();
            let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
            let rel_post = spec_instantiate_rel(
                nodes, regions, final_core.regs@, final_core.flags, final_core.rip, final_ovs, env_post,
            );
            rel_subsumes(rel_post, rel_step)
                && spec_rel_step_preserves_invs(
                    nodes, regions, region_invs, env, env_post, rel_pre, rel_step, inst, inst_len,
                )
        })
}

pub proof fn lemma_lift_non_mem_write_step(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    old_core: SymCoreState,
    final_core: SymCoreState,
    ovs: Seq<TrackedMemByte>,
    inst: X86Inst,
    inst_len: u64,
    env: PubEnv,
    opt_step: Option<SpecRelState>,
)
    requires
        spec_region_invs_basic_wf(region_invs, regions, nodes),
        opt_step.is_some(),
        ({
            let rel_pre = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env);
            let rel_unsynced = spec_instantiate_rel(nodes, regions, final_core.regs@, final_core.flags, final_core.rip, ovs, env);
            let rel_step = opt_step.unwrap();
            rel_subsumes(rel_unsynced, rel_step)
                && rel_step.mem == rel_pre.mem
                && spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write.is_none()
        }),
    ensures
        ({
            let rel_pre = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env);
            spec_rel_step_post_ok(
                nodes, regions, region_invs, final_core, ovs, inst, inst_len, env, rel_pre, opt_step,
            )
        }),
{
    let rel_pre = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env);
    let rel_step = opt_step.unwrap();
    let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
    lemma_sync_rw_pub_mem_unchanged(
        nodes, regions,
        final_core.regs@, final_core.flags, final_core.rip,
        old_core.regs@, old_core.flags, old_core.rip,
        ovs, env,
    );
    lemma_no_mem_write_preserves_invs(
        nodes, regions, region_invs, env, env_post, rel_pre, rel_step, inst, inst_len,
    );
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub(crate) fn memoize_fresh_load_overrides_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    w: Width,
    aw: AbsWord,
    mc: &MemAccessCert,
    flb: FreshLoadBind,
)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        spec_abs_word_wf(aw, nodes@.len() as int),
        (mc.region_idx as usize) < regions.len(),
        (mc.addr_node as usize) < nodes.len(),
        flb.region_idx == mc.region_idx,
        flb.addr_node == mc.addr_node,
        flb.width == w,
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *mc, env),
        forall|env: PubEnv, pre_regs: Seq<AbsByte>, pre_sf: SymFlags, pre_rip: u64|
            spec_step_env_ok(
                nodes@, regions@, steps@, rdata_base, rdata@,
                old(overrides)@.subrange(0, *old(ov_len) as int), Some(flb), env,
            )
            ==> ({
                let rel = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, pre_regs, pre_sf, pre_rip,
                    old(overrides)@.subrange(0, *old(ov_len) as int), env,
                );
                let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                spec_read_mem_rel(rel, ea, w).is_some()
                    && sec_word_subsumes(
                        spec_instantiate_word(nodes@, aw, env),
                        spec_read_mem_rel(rel, ea, w).unwrap(),
                        w,
                    )
            }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        *final(ov_len) <= final(overrides)@.len(),
        spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int)),
        forall|qr: u8, qo: int|
            #[trigger] spec_lookup_override_opt(final(overrides)@.subrange(0, *final(ov_len) as int), qr, qo)
                != spec_lookup_override_opt(old(overrides)@.subrange(0, *old(ov_len) as int), qr, qo)
            ==> match spec_lookup_override_opt(final(overrides)@.subrange(0, *final(ov_len) as int), qr, qo) {
                Some(ab) => spec_abs_byte_is_pub(ab) && spec_abs_byte_wf(ab, nodes@.len() as int),
                None => false,
            },
        forall|env: PubEnv, pre_regs: Seq<AbsByte>, pre_sf: SymFlags, pre_rip: u64, a: u64|
            #![trigger spec_instantiate_rel(
                nodes@, regions@, pre_regs, pre_sf, pre_rip,
                final(overrides)@.subrange(0, *final(ov_len) as int), env,
            ).mem[a]]
            spec_step_env_ok(
                nodes@, regions@, steps@, rdata_base, rdata@,
                old(overrides)@.subrange(0, *old(ov_len) as int), Some(flb), env,
            )
            ==> ({
                let rel_pre = spec_instantiate_rel(
                    nodes@, regions@, pre_regs, pre_sf, pre_rip,
                    old(overrides)@.subrange(0, *old(ov_len) as int), env,
                );
                let rel_post = spec_instantiate_rel(
                    nodes@, regions@, pre_regs, pre_sf, pre_rip,
                    final(overrides)@.subrange(0, *final(ov_len) as int), env,
                );
                rel_pre.mem_readable[a] ==> sec_byte_subsumes(rel_post.mem[a], rel_pre.mem[a])
            }),
{
    let r_idx = mc.region_idx;
    let reg = regions[r_idx as usize];
    if reg.is_dma || !region_uses_overrides_exec(reg.kind) || flb.inv_idx.is_none() {
        return;
    }
    let Some(c_off) = mc.const_off else {
        return;
    };
    let wb = w.byte_len();
    if c_off > u32::MAX - 8 || !check_abs_word_is_pub(aw, w) || wb > overrides.len() || *ov_len > overrides.len() - wb {
        return;
    }
    let ghost nn = nodes@.len() as int;
    let ghost old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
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
            *ov_len + (wb - k) <= overrides@.len(),
            spec_abs_word_wf(aw, nn),
            forall|j: int| 0 <= j < wb ==> spec_abs_byte_is_pub(aw.bytes[j]),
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
        let ghost pre_k = overrides@.subrange(0, *ov_len as int);
        let ghost pre_len = *ov_len;
        proof {
            assert(spec_abs_byte_wf(aw.bytes[k as int], nn));
            assert(spec_abs_byte_is_pub(aw.bytes[k as int]));
        }
        let ok_set = set_override_byte_exec(
            overrides, ov_len, r_idx, target_off, aw.bytes[k], Ghost(regions@), Ghost(nn),
        );
        proof {
            assert(ok_set);
            assert(*ov_len <= pre_len + 1);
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
        assert forall|qr: u8, qo: int|
            #[trigger] spec_lookup_override_opt(new_ovs, qr, qo)
                != spec_lookup_override_opt(old_ovs, qr, qo)
            implies match spec_lookup_override_opt(new_ovs, qr, qo) {
                Some(ab) => spec_abs_byte_is_pub(ab) && spec_abs_byte_wf(ab, nodes@.len() as int),
                None => false,
            }
        by {
            let ki = qo - (c_off as int);
            assert(qr == r_idx && (c_off as int) <= qo && qo < (c_off as int) + wb);
            assert(spec_lookup_override_opt(new_ovs, r_idx, (c_off as int) + ki) == Some(aw.bytes[ki]));
        };
        assert forall|env: PubEnv, pre_regs: Seq<AbsByte>, pre_sf: SymFlags, pre_rip: u64, a: u64|
            #![trigger spec_instantiate_rel(
                nodes@, regions@, pre_regs, pre_sf, pre_rip, new_ovs, env,
            ).mem[a]]
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, Some(flb), env)
            implies ({
                let rel_pre = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env);
                let rel_post = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, new_ovs, env);
                rel_pre.mem_readable[a] ==> sec_byte_subsumes(rel_post.mem[a], rel_pre.mem[a])
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, old_ovs, env);
            let rel_post = spec_instantiate_rel(nodes@, regions@, pre_regs, pre_sf, pre_rip, new_ovs, env);
            if rel_pre.mem_readable[a] {
                assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                assert(regions@[r_idx as int] == reg);
                let rbase = spec_region_base(nodes@, reg, env);
                let rlen = spec_region_len(nodes@, reg, env);
                let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                assert(ea == ((rbase as int) + (c_off as int)) as u64);
                lemma_all_u64_contains(a);
                let ra = choose|ra: int| 0 <= ra < regions@.len() && spec_region_contains(
                    spec_region_base(nodes@, #[trigger] regions@[ra], env),
                    spec_region_len(nodes@, regions@[ra], env),
                    a,
                );
                lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, old_ovs, env, ra, a, 0);
                lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, new_ovs, env, ra, a, 0);
                if ra == (r_idx as int) {
                    let qo = (a as int) - (rbase as int);
                    if (c_off as int) <= qo && qo < (c_off as int) + w.spec_bytes() {
                        let ki = qo - (c_off as int);
                        assert(a == ((ea + ki) as u64));
                        assert(spec_lookup_override_opt(new_ovs, r_idx, (c_off as int) + ki) == Some(aw.bytes[ki]));
                        assert(spec_lookup_override_opt(new_ovs, r_idx, qo) == Some(aw.bytes[ki]));
                        assert(rel_post.mem[a] == spec_instantiate_byte(nodes@, aw.bytes[ki], env));
                        let sw = spec_read_mem_rel(rel_pre, ea, w).unwrap();
                        reveal(spec_read_mem_rel);
                        assert(sw.bytes[ki] == rel_pre.mem[a]);
                        assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[ki], sw.bytes[ki]));
                        assert(spec_instantiate_word(nodes@, aw, env).bytes[ki] == spec_instantiate_byte(nodes@, aw.bytes[ki], env));
                    } else {
                        assert(spec_lookup_override_opt(new_ovs, r_idx, qo) == spec_lookup_override_opt(old_ovs, r_idx, qo));
                        assert(rel_post.mem[a] == rel_pre.mem[a]);
                    }
                } else {
                    let qo = (a as int) - (spec_region_base(nodes@, regions@[ra], env) as int);
                    assert(spec_lookup_override_opt(new_ovs, ra as u8, qo) == spec_lookup_override_opt(old_ovs, ra as u8, qo));
                    assert(rel_post.mem[a] == rel_pre.mem[a]);
                }
            }
        };
    }
}

} // verus!
