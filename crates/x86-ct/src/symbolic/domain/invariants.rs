//! Per-region value invariants, DMA preservation, variable bounds, and fresh-load declarations.

use super::dag::*;
use super::proof_lemmas::*;
use super::regions::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Per-Region Value Invariants (`P3.2`), Mid-Block Variable Bounds, & DMA Lemmas
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegionValInvKind {
    /// Every `width`-byte little-endian word at active strided offsets lies in `[lo, hi]`.
    WordRange {
        width: Width,
        lo: u64,
        hi: u64,
    },
    /// Every 8-byte pointer at active strided offsets points into `regions[target_region]`
    /// with at least `min_rem_len` bytes remaining.
    PtrInRegion {
        target_region: u8,
        min_rem_len: u64,
        min_rem_const_node: u16,
        target_len_bound_step: u16,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegionValInv {
    pub region_idx: u8,
    pub start_off: u32,
    pub end_off: u32,
    pub stride: u32,
    pub field_off: u32,
    pub kind: RegionValInvKind,
}

impl RegionValInv {
    pub open spec fn spec_width(self) -> Width {
        match self.kind {
            RegionValInvKind::WordRange { width, .. } => width,
            RegionValInvKind::PtrInRegion { .. } => Width::W64,
        }
    }

    pub fn width_exec(&self) -> (w: Width)
        ensures w == self.spec_width(),
    {
        match self.kind {
            RegionValInvKind::WordRange { width, .. } => width,
            RegionValInvKind::PtrInRegion { .. } => Width::W64,
        }
    }

    pub open spec fn spec_slot_bytes(self) -> int {
        self.spec_width().spec_bytes()
    }

    pub fn slot_bytes_exec(&self) -> (n: usize)
        ensures n as int == self.spec_slot_bytes(),
    {
        self.width_exec().byte_len()
    }
}

pub open spec fn spec_region_inv_default_pub_ok(inv: RegionValInv, reg: MemRegionSpec) -> bool {
    match reg.default_class {
        RegionDefault::Secret => false,
        RegionDefault::PubUnknown => true,
        RegionDefault::StridedPubPrefix { stride, pub_prefix_len } =>
            stride == inv.stride
            && stride > 0
            && ((inv.start_off as int) % (stride as int)) == 0
            && (inv.field_off as int) + inv.spec_slot_bytes() <= (pub_prefix_len as int),
        RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } =>
            stride == inv.stride
            && stride > 0
            && ((inv.start_off as int) % (stride as int)) == 0
            && (inv.field_off as int) + inv.spec_slot_bytes() <= (stride as int)
            && spec_range_disjoint_secret_ranges(
                num_ranges, ranges, inv.field_off as int, (inv.field_off as int) + inv.spec_slot_bytes(),
            ),
    }
}

pub fn check_region_inv_default_pub_ok(inv: &RegionValInv, reg: MemRegionSpec) -> (ok: bool)
    ensures ok == spec_region_inv_default_pub_ok(*inv, reg),
{
    let wb = inv.slot_bytes_exec() as u64;
    match reg.default_class {
        RegionDefault::Secret => false,
        RegionDefault::PubUnknown => true,
        RegionDefault::StridedPubPrefix { stride, pub_prefix_len } =>
            stride == inv.stride
            && stride > 0
            && (inv.start_off % stride) == 0
            && (inv.field_off as u64) + wb <= (pub_prefix_len as u64),
        RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } =>
            stride == inv.stride
            && stride > 0
            && (inv.start_off % stride) == 0
            && (inv.field_off as u64) + wb <= (stride as u64)
            && check_range_disjoint_secret_ranges(
                num_ranges, ranges, inv.field_off as u64, (inv.field_off as u64) + wb,
            ),
    }
}

pub open spec fn spec_region_inv_wf(
    inv: RegionValInv,
    regions: Seq<MemRegionSpec>,
    func_nodes: Seq<SymNode>,
    precond_steps: Seq<VerifiedStep>,
) -> bool {
    (inv.region_idx as int) < regions.len()
        && spec_region_uses_overrides(regions[inv.region_idx as int].kind)
        && regions[inv.region_idx as int].kind != RegionKind::StackFrame
        && !regions[inv.region_idx as int].is_dma
        && inv.stride > 0
        && (inv.field_off as int) + inv.spec_slot_bytes() <= (inv.stride as int)
        && inv.start_off <= inv.end_off
        && (inv.end_off as int) <= (u32::MAX as int) - 8
        && spec_region_inv_default_pub_ok(inv, regions[inv.region_idx as int])
        && match inv.kind {
            RegionValInvKind::WordRange { width, lo, hi } =>
                lo <= hi && hi <= spec_width_mask(width),
            RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_len,
                min_rem_const_node,
                target_len_bound_step,
            } =>
                (target_region as int) < regions.len()
                && (min_rem_const_node as int) < func_nodes.len()
                && func_nodes[min_rem_const_node as int] == SymNode::Const(min_rem_len)
                && (target_len_bound_step as int) < precond_steps.len()
                && precond_steps[target_len_bound_step as int].out == Constraint::Ule {
                    a: min_rem_const_node,
                    b: regions[target_region as int].len_node,
                },
        }
}

pub fn check_region_inv_wf(
    inv: &RegionValInv,
    regions: &[MemRegionSpec],
    func_nodes: &[SymNode],
    precond_steps: &[VerifiedStep],
) -> (ok: bool)
    ensures ok == spec_region_inv_wf(*inv, regions@, func_nodes@, precond_steps@),
{
    if (inv.region_idx as usize) >= regions.len() {
        return false;
    }
    let reg = regions[inv.region_idx as usize];
    let wb = inv.slot_bytes_exec() as u64;
    if !region_uses_overrides_exec(reg.kind)
        || region_kind_eq_exec(reg.kind, RegionKind::StackFrame)
        || reg.is_dma
        || inv.stride == 0
        || (inv.field_off as u64) + wb > (inv.stride as u64)
        || inv.start_off > inv.end_off
        || inv.end_off > u32::MAX - 8
        || !check_region_inv_default_pub_ok(inv, reg)
    {
        return false;
    }
    match inv.kind {
        RegionValInvKind::WordRange { width, lo, hi } =>
            lo <= hi && hi <= width_mask(width),
        RegionValInvKind::PtrInRegion {
            target_region,
            min_rem_len,
            min_rem_const_node,
            target_len_bound_step,
        } => {
            if (target_region as usize) >= regions.len()
                || (min_rem_const_node as usize) >= func_nodes.len()
                || (target_len_bound_step as usize) >= precond_steps.len()
            {
                return false;
            }
            sym_node_eq(func_nodes[min_rem_const_node as usize], SymNode::Const(min_rem_len))
                && constraint_eq_exec(
                    precond_steps[target_len_bound_step as usize].out,
                    Constraint::Ule {
                        a: min_rem_const_node,
                        b: regions[target_region as usize].len_node,
                    },
                )
        }
    }
}

pub open spec fn spec_region_invs_wf(
    invs: Seq<RegionValInv>,
    regions: Seq<MemRegionSpec>,
    func_nodes: Seq<SymNode>,
    precond_steps: Seq<VerifiedStep>,
) -> bool {
    invs.len() <= 255
        && (forall|i: int| 0 <= i < invs.len() ==>
            #[trigger] spec_region_inv_wf(invs[i], regions, func_nodes, precond_steps))
}

pub fn check_region_invs_wf(
    invs: &[RegionValInv],
    regions: &[MemRegionSpec],
    func_nodes: &[SymNode],
    precond_steps: &[VerifiedStep],
) -> (ok: bool)
    ensures ok == spec_region_invs_wf(invs@, regions@, func_nodes@, precond_steps@),
{
    if invs.len() > 255 {
        return false;
    }
    let mut i: usize = 0;
    while i < invs.len()
        invariant
            0 <= i <= invs@.len(),
            invs@.len() <= 255,
            forall|j: int| 0 <= j < i ==>
                #[trigger] spec_region_inv_wf(invs@[j], regions@, func_nodes@, precond_steps@),
        decreases invs@.len() - i,
    {
        if !check_region_inv_wf(&invs[i], regions, func_nodes, precond_steps) {
            proof {
                assert(!spec_region_inv_wf(invs@[i as int], regions@, func_nodes@, precond_steps@));
            }
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_inv_slot_active(inv: RegionValInv, rlen: u64, off: int) -> bool {
    (inv.start_off as int) <= off
        && off + inv.spec_slot_bytes() <= (inv.end_off as int)
        && off + inv.spec_slot_bytes() <= (rlen as int)
        && ((off - (inv.start_off as int)) % (inv.stride as int)) == (inv.field_off as int)
}

pub open spec fn spec_inv_value_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    inv: RegionValInv,
    env: PubEnv,
    word: u64,
) -> bool {
    match inv.kind {
        RegionValInvKind::WordRange { lo, hi, .. } =>
            lo <= word && word <= hi,
        RegionValInvKind::PtrInRegion { target_region, min_rem_len, .. } => {
            let treg = regions[target_region as int];
            let tbase = spec_region_base(nodes, treg, env);
            let tlen = spec_region_len(nodes, treg, env);
            (tbase as int) <= (word as int)
                && (word as int) + (min_rem_len as int) <= (tbase as int) + (tlen as int)
        }
    }
}

pub open spec fn spec_single_region_inv_holds(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    inv: RegionValInv,
    env: PubEnv,
    s: SpecConcreteState,
) -> bool {
    let reg = regions[inv.region_idx as int];
    let rbase = spec_region_base(nodes, reg, env);
    let rlen = spec_region_len(nodes, reg, env);
    forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen, off) ==>
        spec_inv_value_ok(
            nodes,
            regions,
            inv,
            env,
            spec_post_mem_word_concrete(s.mem, (rbase + off) as u64, inv.spec_width()),
        )
}

pub open spec fn spec_region_invs_hold(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env: PubEnv,
    s: SpecConcreteState,
) -> bool {
    forall|i: int| 0 <= i < region_invs.len() ==>
        #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s)
}

pub proof fn lemma_region_invs_prefix_env_invariant(
    func_nodes: Seq<SymNode>,
    num_func_vars: nat,
    nodes1: Seq<SymNode>,
    nodes2: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    precond_steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env1: PubEnv,
    env2: PubEnv,
    s: SpecConcreteState,
)
    requires
        spec_nodes_wf(func_nodes, num_func_vars as int),
        spec_regions_wf(regions, func_nodes.len() as int),
        spec_region_invs_wf(region_invs, regions, func_nodes, precond_steps),
        func_nodes.len() <= nodes1.len(),
        func_nodes.len() <= nodes2.len(),
        forall|i: int| 0 <= i < func_nodes.len() ==> #[trigger] nodes1[i] == func_nodes[i],
        forall|i: int| 0 <= i < func_nodes.len() ==> #[trigger] nodes2[i] == func_nodes[i],
        env1.vars.len() >= num_func_vars,
        env2.vars.len() >= num_func_vars,
        forall|v: int| 0 <= v < num_func_vars ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_region_invs_hold(nodes1, regions, region_invs, env1, s)
            == spec_region_invs_hold(nodes2, regions, region_invs, env2, s),
{
    lemma_regions_prefix_env_invariant(func_nodes, num_func_vars, nodes1, nodes2, regions, rdata_base, rdata, env1, env2);
    assert forall|i: int| 0 <= i < region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(nodes1, regions, region_invs[i], env1, s)
            == spec_single_region_inv_holds(nodes2, regions, region_invs[i], env2, s)
    by {
        let inv = region_invs[i];
        assert(spec_region_inv_wf(inv, regions, func_nodes, precond_steps));
        assert(spec_region_base(nodes1, regions[inv.region_idx as int], env1) == spec_region_base(nodes2, regions[inv.region_idx as int], env2));
        assert(spec_region_len(nodes1, regions[inv.region_idx as int], env1) == spec_region_len(nodes2, regions[inv.region_idx as int], env2));
        if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
            assert(spec_region_base(nodes1, regions[target_region as int], env1) == spec_region_base(nodes2, regions[target_region as int], env2));
            assert(spec_region_len(nodes1, regions[target_region as int], env1) == spec_region_len(nodes2, regions[target_region as int], env2));
        }
        let rbase1 = spec_region_base(nodes1, regions[inv.region_idx as int], env1);
        let rlen1 = spec_region_len(nodes1, regions[inv.region_idx as int], env1);
        let rbase2 = spec_region_base(nodes2, regions[inv.region_idx as int], env2);
        let rlen2 = spec_region_len(nodes2, regions[inv.region_idx as int], env2);
        if spec_single_region_inv_holds(nodes1, regions, inv, env1, s) {
            assert forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen2, off) implies
                spec_inv_value_ok(nodes2, regions, inv, env2, spec_post_mem_word_concrete(s.mem, (rbase2 + off) as u64, inv.spec_width()))
            by {
                assert(spec_inv_slot_active(inv, rlen1, off));
                assert(spec_inv_value_ok(nodes1, regions, inv, env1, spec_post_mem_word_concrete(s.mem, (rbase1 + off) as u64, inv.spec_width())));
            };
        }
        if spec_single_region_inv_holds(nodes2, regions, inv, env2, s) {
            assert forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen1, off) implies
                spec_inv_value_ok(nodes1, regions, inv, env1, spec_post_mem_word_concrete(s.mem, (rbase1 + off) as u64, inv.spec_width()))
            by {
                assert(spec_inv_slot_active(inv, rlen2, off));
                assert(spec_inv_value_ok(nodes2, regions, inv, env2, spec_post_mem_word_concrete(s.mem, (rbase2 + off) as u64, inv.spec_width())));
            };
        }
    };
    if spec_region_invs_hold(nodes1, regions, region_invs, env1, s) {
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes2, regions, region_invs[i], env2, s)
        by {
            assert(spec_single_region_inv_holds(nodes1, regions, region_invs[i], env1, s));
        };
    }
    if spec_region_invs_hold(nodes2, regions, region_invs, env2, s) {
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes1, regions, region_invs[i], env1, s)
        by {
            assert(spec_single_region_inv_holds(nodes2, regions, region_invs[i], env2, s));
        };
    }
}

pub open spec fn spec_no_overrides_on_dma(
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
) -> bool {
    forall|i: int| 0 <= i < overrides.len()
        && ((#[trigger] overrides[i]).region_idx as int) < regions.len()
        ==> !regions[overrides[i].region_idx as int].is_dma
}

pub fn check_no_overrides_on_dma(
    regions: &[MemRegionSpec],
    overrides: &[TrackedMemByte],
    ov_len: usize,
) -> (ok: bool)
    requires
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, 65536),
    ensures
        ok == spec_no_overrides_on_dma(regions@, overrides@.subrange(0, ov_len as int)),
{
    let mut i: usize = 0;
    while i < ov_len
        invariant
            0 <= i <= ov_len,
            ov_len <= overrides@.len(),
            spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, 65536),
            forall|j: int| 0 <= j < i ==> !regions@[(#[trigger] overrides@.subrange(0, ov_len as int)[j]).region_idx as int].is_dma,
        decreases ov_len - i,
    {
        let ov = overrides[i];
        proof {
            assert(overrides@.subrange(0, ov_len as int)[i as int] == ov);
            assert(spec_override_wf(ov, regions@.len() as int, 65536));
        }
        if regions[ov.region_idx as usize].is_dma {
            return false;
        }
        i += 1;
    }
    true
}

pub proof fn lemma_lookup_override_none_on_dma(
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
)
    requires
        (r_idx as int) < regions.len(),
        regions[r_idx as int].is_dma,
        spec_no_overrides_on_dma(regions, overrides),
    ensures
        spec_lookup_override_opt(overrides, r_idx, off).is_none(),
    decreases overrides.len(),
{
    if overrides.len() > 0 {
        let last_i = overrides.len() - 1;
        assert(overrides[last_i] == overrides[last_i]);
        assert(overrides[last_i].region_idx != r_idx);
        assert forall|i: int| 0 <= i < overrides.drop_last().len()
            && ((#[trigger] overrides.drop_last()[i]).region_idx as int) < regions.len()
            implies !regions[overrides.drop_last()[i].region_idx as int].is_dma
        by {
            assert(overrides.drop_last()[i] == overrides[i]);
        };
        lemma_lookup_override_none_on_dma(regions, overrides.drop_last(), r_idx, off);
    }
}

pub proof fn lemma_apply_dma_mem_agree_on_readable(
    mem_dma1: Map<u64, bool>,
    mem_dma2: Map<u64, bool>,
    mem1: Map<u64, u8>,
    mem2: Map<u64, u8>,
    dma_writes: Seq<(u64, u8)>,
    a: u64,
)
    requires
        mem_dma1[a] == mem_dma2[a],
        mem1[a] == mem2[a],
    ensures
        spec_apply_dma_mem(mem_dma1, mem1, dma_writes)[a]
            == spec_apply_dma_mem(mem_dma2, mem2, dma_writes)[a],
    decreases dma_writes.len(),
{
    if dma_writes.len() > 0 {
        lemma_apply_dma_mem_agree_on_readable(mem_dma1, mem_dma2, mem1, mem2, dma_writes.drop_last(), a);
    }
}

/// Virtio DMA Frame & Relational Preservation Lemma:
/// Applying public `dma_writes` to `(s1, s2)` while updating `env.rw_pub_mem` via `spec_apply_dma_mem`
/// preserves both `rel_matches` (on `s1_dma` and `s2_dma`) AND `spec_region_invs_hold`!
#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
pub proof fn lemma_apply_dma_preserves_rel_and_invs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    func_nodes: Seq<SymNode>,
    precond_steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    regs: Seq<AbsByte>,
    sf: SymFlags,
    rip: u64,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    dma_writes: Seq<(u64, u8)>,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_no_overrides_on_dma(regions, overrides),
        spec_region_invs_wf(region_invs, regions, func_nodes, precond_steps),
        rel_matches(spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env), param_env1, s1),
        rel_matches(spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env), param_env2, s2),
    ensures
        ({
            let rel = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env);
            let env_dma = PubEnv {
                rw_pub_mem: spec_apply_dma_mem(rel.mem_dma, env.rw_pub_mem, dma_writes),
                ..env
            };
            let rel_dma = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env_dma);
            let s1_dma = spec_apply_dma(s1, dma_writes);
            let s2_dma = spec_apply_dma(s2, dma_writes);
            env_dma.vars == env.vars
                && env_dma.pub_mem == env.pub_mem
                && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_dma)
                && rel_matches(rel_dma, param_env1, s1_dma)
                && rel_matches(rel_dma, param_env2, s2_dma)
                && (spec_region_invs_hold(nodes, regions, region_invs, env, s1)
                    ==> spec_region_invs_hold(nodes, regions, region_invs, env_dma, s1_dma))
                && (spec_region_invs_hold(nodes, regions, region_invs, env, s2)
                    ==> spec_region_invs_hold(nodes, regions, region_invs, env_dma, s2_dma))
        }),
{
    let rel = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env);
    let env_dma = PubEnv {
        rw_pub_mem: spec_apply_dma_mem(rel.mem_dma, env.rw_pub_mem, dma_writes),
        ..env
    };
    let rel_dma = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env_dma);
    let s1_dma = spec_apply_dma(s1, dma_writes);
    let s2_dma = spec_apply_dma(s2, dma_writes);

    assert forall|i: int| 0 <= i < 128 implies #[trigger] rel_dma.regs[i] == rel.regs[i] by {
        if let AbsByte::PubExpr { node, .. } = regs[i] {
            lemma_eval_node_same_sym(nodes, node as nat, env_dma, env);
        }
    };
    if let AbsFlag::Sym(n) = sf.cf { lemma_eval_node_same_sym(nodes, n as nat, env_dma, env); }
    if let AbsFlag::Sym(n) = sf.pf { lemma_eval_node_same_sym(nodes, n as nat, env_dma, env); }
    if let AbsFlag::Sym(n) = sf.af { lemma_eval_node_same_sym(nodes, n as nat, env_dma, env); }
    if let AbsFlag::Sym(n) = sf.zf { lemma_eval_node_same_sym(nodes, n as nat, env_dma, env); }
    if let AbsFlag::Sym(n) = sf.sf { lemma_eval_node_same_sym(nodes, n as nat, env_dma, env); }
    if let AbsFlag::Sym(n) = sf.of { lemma_eval_node_same_sym(nodes, n as nat, env_dma, env); }
    if let AbsFlag::Sym(n) = sf.df { lemma_eval_node_same_sym(nodes, n as nat, env_dma, env); }
    if let AbsFlag::Sym(n) = sf.if_flag { lemma_eval_node_same_sym(nodes, n as nat, env_dma, env); }

    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env_dma) == spec_region_base(nodes, regions[r], env)
        && spec_region_len(nodes, regions[r], env_dma) == spec_region_len(nodes, regions[r], env)
    ) by {
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_dma, env);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_dma, env);
    };

    assert forall|a: u64|
        spec_region_addr_readable(nodes, regions, env_dma, a) == spec_region_addr_readable(nodes, regions, env, a)
        && spec_region_addr_writable(nodes, regions, env_dma, a) == spec_region_addr_writable(nodes, regions, env, a)
        && spec_region_addr_sink(nodes, regions, env_dma, a) == spec_region_addr_sink(nodes, regions, env, a)
        && spec_region_addr_dma(nodes, regions, env_dma, a) == spec_region_addr_dma(nodes, regions, env, a)
    by {
        if spec_region_addr_readable(nodes, regions, env_dma, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env_dma), spec_region_len(nodes, regions[r], env_dma), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_readable(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_dma), spec_region_len(nodes, regions[r], env_dma), a));
        }
        if spec_region_addr_writable(nodes, regions, env_dma, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env_dma), spec_region_len(nodes, regions[r], env_dma), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_writable(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_dma), spec_region_len(nodes, regions[r], env_dma), a));
        }
        if spec_region_addr_sink(nodes, regions, env_dma, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env_dma), spec_region_len(nodes, regions[r], env_dma), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_sink(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_dma), spec_region_len(nodes, regions[r], env_dma), a));
        }
        if spec_region_addr_dma(nodes, regions, env_dma, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env_dma), spec_region_len(nodes, regions[r], env_dma), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_dma(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_dma), spec_region_len(nodes, regions[r], env_dma), a));
        }
    };
    assert(rel_dma.regs =~= rel.regs);
    assert(rel_dma.mem_readable =~= rel.mem_readable);
    assert(rel_dma.mem_writable =~= rel.mem_writable);
    assert(rel_dma.mem_sink =~= rel.mem_sink);
    assert(rel_dma.mem_dma =~= rel.mem_dma);

    assert forall|a: u64| #[trigger] rel_dma.mem_readable[a] implies (
        sec_byte_matches(rel_dma.mem[a], param_env1, s1_dma.mem[a])
        && sec_byte_matches(rel_dma.mem[a], param_env2, s2_dma.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        assert(rel.mem_readable[a]);
        assert(s1.mem_dma[a] == rel.mem_dma[a]);
        assert(s2.mem_dma[a] == rel.mem_dma[a]);
        let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[r], env),
            spec_region_len(nodes, regions[r], env),
            a,
        );
        lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, overrides, env, r, a, 0);
        lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, overrides, env_dma, r, a, 0);
        assert(spec_region_wf(regions[r], nodes.len() as int));
        if rel.mem_dma[a] {
            let rdma = choose|rdma: int| 0 <= rdma < regions.len()
                && (#[trigger] regions[rdma]).is_dma
                && spec_region_contains(spec_region_base(nodes, regions[rdma], env), spec_region_len(nodes, regions[rdma], env), a);
            assert(spec_region_wf(regions[rdma], nodes.len() as int));
            assert(regions[rdma].kind == RegionKind::BufferRw || regions[rdma].kind == RegionKind::StackArgRo);
            if r != rdma {
                assert(!spec_regions_may_overlap(regions[r].kind, regions[rdma].kind));
                assert(spec_ranges_disjoint(
                    spec_region_base(nodes, regions[r], env),
                    spec_region_len(nodes, regions[r], env) as nat,
                    spec_region_base(nodes, regions[rdma], env),
                    spec_region_len(nodes, regions[rdma], env) as nat,
                ));
                assert(false);
            }
            assert(regions[r].is_dma);
            assert(regions[r].default_class == RegionDefault::PubUnknown);
            let off = (a as int) - (spec_region_base(nodes, regions[r], env) as int);
            lemma_lookup_override_none_on_dma(regions, overrides, r as u8, off);
            assert(rel.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
            assert(sec_byte_matches(rel.mem[a], param_env1, s1.mem[a]));
            assert(sec_byte_matches(rel.mem[a], param_env2, s2.mem[a]));
            assert(s1.mem[a] == env.rw_pub_mem[a] && s2.mem[a] == env.rw_pub_mem[a]);
            lemma_apply_dma_mem_agree_on_readable(s1.mem_dma, rel.mem_dma, s1.mem, env.rw_pub_mem, dma_writes, a);
            lemma_apply_dma_mem_agree_on_readable(s2.mem_dma, rel.mem_dma, s2.mem, env.rw_pub_mem, dma_writes, a);
            assert(rel_dma.mem[a] == SecByte::Public(env_dma.rw_pub_mem[a]));
        } else {
            lemma_apply_dma_preserves_non_dma(s1.mem_dma, s1.mem, dma_writes, a);
            lemma_apply_dma_preserves_non_dma(s2.mem_dma, s2.mem, dma_writes, a);
            lemma_apply_dma_preserves_non_dma(rel.mem_dma, env.rw_pub_mem, dma_writes, a);
            match regions[r].kind {
                RegionKind::StackRetAddr { ret_node } => {
                    lemma_eval_node_same_sym(nodes, ret_node as nat, env_dma, env);
                }
                RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                    let off = (a as int) - (spec_region_base(nodes, regions[r], env) as int);
                    if let Some(ab) = spec_lookup_override_opt(overrides, r as u8, off) {
                        if let AbsByte::PubExpr { node, .. } = ab {
                            lemma_eval_node_same_sym(nodes, node as nat, env_dma, env);
                        }
                    }
                }
                _ => {}
            }
            assert(rel_dma.mem[a] == rel.mem[a]);
            assert(sec_byte_matches(rel.mem[a], param_env1, s1.mem[a]));
            assert(sec_byte_matches(rel.mem[a], param_env2, s2.mem[a]));
        }
    };

    if spec_region_invs_hold(nodes, regions, region_invs, env, s1) {
        lemma_apply_dma_preserves_single_state_invs(
            nodes, regions, region_invs, func_nodes, precond_steps, rdata_base, rdata,
            env, env_dma, rel, param_env1, s1, dma_writes,
        );
    }

    if spec_region_invs_hold(nodes, regions, region_invs, env, s2) {
        lemma_apply_dma_preserves_single_state_invs(
            nodes, regions, region_invs, func_nodes, precond_steps, rdata_base, rdata,
            env, env_dma, rel, param_env2, s2, dma_writes,
        );
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_apply_dma_preserves_single_state_invs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    func_nodes: Seq<SymNode>,
    precond_steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    env_dma: PubEnv,
    rel: SpecRelState,
    param_env: Seq<u8>,
    s: SpecConcreteState,
    dma_writes: Seq<(u64, u8)>,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_region_invs_wf(region_invs, regions, func_nodes, precond_steps),
        env_dma.vars == env.vars,
        env_dma.pub_mem == env.pub_mem,
        rel.mem_readable == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes, regions, env, a)),
        rel.mem_dma == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_dma(nodes, regions, env, a)),
        rel_matches(rel, param_env, s),
        spec_region_invs_hold(nodes, regions, region_invs, env, s),
    ensures
        spec_region_invs_hold(nodes, regions, region_invs, env_dma, spec_apply_dma(s, dma_writes)),
{
    let s_dma = spec_apply_dma(s, dma_writes);
    assert forall|i: int| 0 <= i < region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env_dma, s_dma)
    by {
        let inv = region_invs[i];
        assert(spec_region_inv_wf(inv, regions, func_nodes, precond_steps));
        assert(spec_single_region_inv_holds(nodes, regions, inv, env, s));
        let reg = regions[inv.region_idx as int];
        assert(spec_region_wf(reg, nodes.len() as int));
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env_dma, env);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env_dma, env);
        let rbase = spec_region_base(nodes, reg, env);
        let rlen = spec_region_len(nodes, reg, env);
        if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
            assert(spec_region_wf(regions[target_region as int], nodes.len() as int));
            lemma_eval_node_same_sym(nodes, regions[target_region as int].base_node as nat, env_dma, env);
            lemma_eval_node_same_sym(nodes, regions[target_region as int].len_node as nat, env_dma, env);
        }
        assert forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen, off) implies
            spec_inv_value_ok(
                nodes, regions, inv, env_dma,
                spec_post_mem_word_concrete(s_dma.mem, (rbase + off) as u64, inv.spec_width()),
            )
        by {
            let ea = (rbase + off) as u64;
            assert((rbase as int) + (rlen as int) <= (u64::MAX as int) + 1);
            assert((ea as int) == (rbase as int) + off);
            assert forall|k: int| 0 <= k < inv.spec_slot_bytes() implies
                #[trigger] s_dma.mem[(ea + k) as u64] == s.mem[(ea + k) as u64]
            by {
                let ak = (ea + k) as u64;
                assert((ak as int) == (rbase as int) + off + k);
                lemma_all_u64_contains(ak);
                assert(spec_region_contains(rbase, rlen, ak));
                assert(spec_region_addr_readable(nodes, regions, env, ak));
                assert(rel.mem_readable[ak]);
                if rel.mem_dma[ak] {
                    let rdma = choose|rdma: int| 0 <= rdma < regions.len()
                        && (#[trigger] regions[rdma]).is_dma
                        && spec_region_contains(spec_region_base(nodes, regions[rdma], env), spec_region_len(nodes, regions[rdma], env), ak);
                    assert(spec_region_wf(regions[rdma], nodes.len() as int));
                    assert(regions[rdma].kind == RegionKind::BufferRw || regions[rdma].kind == RegionKind::StackArgRo);
                    assert(rdma != inv.region_idx as int);
                    assert(!spec_regions_may_overlap(reg.kind, regions[rdma].kind));
                    assert(spec_ranges_disjoint(rbase, rlen as nat, spec_region_base(nodes, regions[rdma], env), spec_region_len(nodes, regions[rdma], env) as nat));
                    assert(false);
                }
                assert(!s.mem_dma[ak]);
                lemma_apply_dma_preserves_non_dma(s.mem_dma, s.mem, dma_writes, ak);
            };
            assert(s_dma.mem[(ea + 0) as u64] == s.mem[(ea + 0) as u64]);
            assert((ea + 0) as u64 == ea);
            if inv.spec_slot_bytes() >= 2 { assert(s_dma.mem[(ea + 1) as u64] == s.mem[(ea + 1) as u64]); }
            if inv.spec_slot_bytes() >= 4 {
                assert(s_dma.mem[(ea + 2) as u64] == s.mem[(ea + 2) as u64]);
                assert(s_dma.mem[(ea + 3) as u64] == s.mem[(ea + 3) as u64]);
            }
            if inv.spec_slot_bytes() >= 8 {
                assert(s_dma.mem[(ea + 4) as u64] == s.mem[(ea + 4) as u64]);
                assert(s_dma.mem[(ea + 5) as u64] == s.mem[(ea + 5) as u64]);
                assert(s_dma.mem[(ea + 6) as u64] == s.mem[(ea + 6) as u64]);
                assert(s_dma.mem[(ea + 7) as u64] == s.mem[(ea + 7) as u64]);
            }
        };
    };
}

pub open spec fn spec_max_u16(a: u16, b: u16) -> u16 {
    if a >= b { a } else { b }
}

pub fn max_u16_exec(a: u16, b: u16) -> (m: u16)
    ensures m == spec_max_u16(a, b),
{
    if a >= b { a } else { b }
}

pub open spec fn spec_flag_pub_var_bound(nodes: Seq<SymNode>, id: nat, f: AbsFlagPub) -> u16
    decreases id, 0nat,
{
    match f {
        AbsFlagPub::Const(_) => 0u16,
        AbsFlagPub::Sym(n) => if (n as nat) < id { spec_node_var_bound(nodes, n as nat) } else { 65535u16 },
    }
}

pub open spec fn spec_flag_var_bound(nodes: Seq<SymNode>, id: nat, f: AbsFlag) -> u16
    decreases id, 0nat,
{
    match f {
        AbsFlag::Secret | AbsFlag::Const(_) => 0u16,
        AbsFlag::Sym(n) => if (n as nat) < id { spec_node_var_bound(nodes, n as nat) } else { 65535u16 },
    }
}

pub open spec fn spec_byte_pub_var_bound(nodes: Seq<SymNode>, id: nat, b: AbsBytePub) -> u16
    decreases id, 0nat,
{
    match b {
        AbsBytePub::Const(_) => 0u16,
        AbsBytePub::SymByte { node, .. } => if (node as nat) < id { spec_node_var_bound(nodes, node as nat) } else { 65535u16 },
    }
}

/// Minimum variable-prefix length `k` such that `nodes[id]` depends only on `env.vars[0..k]`.
pub open spec fn spec_node_var_bound(nodes: Seq<SymNode>, id: nat) -> u16
    decreases id, 1nat,
{
    if id >= nodes.len() {
        0u16
    } else {
        match nodes[id as int] {
            SymNode::Const(_) => 0u16,
            SymNode::Var(v) => if v < 65535u16 { (v + 1) as u16 } else { 65535u16 },
            SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
                let va = if (a as nat) < id { spec_node_var_bound(nodes, a as nat) } else { 65535u16 };
                let vb = if (b as nat) < id { spec_node_var_bound(nodes, b as nat) } else { 65535u16 };
                let vc = spec_flag_pub_var_bound(nodes, id, cf_in);
                spec_max_u16(spec_max_u16(va, vb), vc)
            }
            SymNode::UnaryVal { a, .. }
            | SymNode::UnaryFlag { a, .. }
            | SymNode::SignExt { a, .. }
            | SymNode::CqoVal { a, .. }
            | SymNode::LoadPub { addr: a, .. } =>
                if (a as nat) < id { spec_node_var_bound(nodes, a as nat) } else { 65535u16 },
            SymNode::ShiftVal { a, cnt, .. }
            | SymNode::ShiftFlag { a, cnt, .. }
            | SymNode::MulLo { a, b: cnt, .. }
            | SymNode::MulHi { a, b: cnt, .. }
            | SymNode::MulOvf { a, b: cnt, .. }
            | SymNode::BitSetVal { a, bit_off: cnt, .. }
            | SymNode::BtCf { a, bit_off: cnt, .. } => {
                let va = if (a as nat) < id { spec_node_var_bound(nodes, a as nat) } else { 65535u16 };
                let vc = if (cnt as nat) < id { spec_node_var_bound(nodes, cnt as nat) } else { 65535u16 };
                spec_max_u16(va, vc)
            }
            SymNode::DoubleShiftVal { dst, src, cnt, .. }
            | SymNode::DoubleShiftFlag { dst, src, cnt, .. }
            | SymNode::DivQuot { lo: dst, hi: src, div: cnt, .. }
            | SymNode::DivRem { lo: dst, hi: src, div: cnt, .. } => {
                let v1 = if (dst as nat) < id { spec_node_var_bound(nodes, dst as nat) } else { 65535u16 };
                let v2 = if (src as nat) < id { spec_node_var_bound(nodes, src as nat) } else { 65535u16 };
                let v3 = if (cnt as nat) < id { spec_node_var_bound(nodes, cnt as nat) } else { 65535u16 };
                spec_max_u16(spec_max_u16(v1, v2), v3)
            }
            SymNode::AddrVal { base, index, .. } => {
                let vb = match base {
                    None => 0u16,
                    Some(b) => if (b as nat) < id { spec_node_var_bound(nodes, b as nat) } else { 65535u16 },
                };
                let vi = match index {
                    None => 0u16,
                    Some(ix) => if (ix as nat) < id { spec_node_var_bound(nodes, ix as nat) } else { 65535u16 },
                };
                spec_max_u16(vb, vi)
            }
            SymNode::Ite { cond, t_val, f_val } => {
                let vc = spec_flag_pub_var_bound(nodes, id, cond);
                let vt = if (t_val as nat) < id { spec_node_var_bound(nodes, t_val as nat) } else { 65535u16 };
                let vf = if (f_val as nat) < id { spec_node_var_bound(nodes, f_val as nat) } else { 65535u16 };
                spec_max_u16(spec_max_u16(vc, vt), vf)
            }
            SymNode::SetccVal { cond } => spec_flag_pub_var_bound(nodes, id, cond),
            SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
                let m01 = spec_max_u16(spec_byte_pub_var_bound(nodes, id, b0), spec_byte_pub_var_bound(nodes, id, b1));
                let m23 = spec_max_u16(spec_byte_pub_var_bound(nodes, id, b2), spec_byte_pub_var_bound(nodes, id, b3));
                let m45 = spec_max_u16(spec_byte_pub_var_bound(nodes, id, b4), spec_byte_pub_var_bound(nodes, id, b5));
                let m67 = spec_max_u16(spec_byte_pub_var_bound(nodes, id, b6), spec_byte_pub_var_bound(nodes, id, b7));
                spec_max_u16(spec_max_u16(m01, m23), spec_max_u16(m45, m67))
            }
            SymNode::CondCode { cf, pf, zf, sf, of, .. } => {
                let m1 = spec_max_u16(spec_flag_var_bound(nodes, id, cf), spec_flag_var_bound(nodes, id, pf));
                let m2 = spec_max_u16(spec_flag_var_bound(nodes, id, zf), spec_flag_var_bound(nodes, id, sf));
                spec_max_u16(spec_max_u16(m1, m2), spec_flag_var_bound(nodes, id, of))
            }
        }
    }
}

pub fn compute_node_var_bounds_exec(
    nodes: &[SymNode],
    num_vars: u16,
    out: &mut [u16; MAX_BLOCK_NODES],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        num_vars < 65535,
    ensures
        ok == (nodes@.len() <= MAX_BLOCK_NODES),
        ok ==> forall|i: int| 0 <= i < nodes@.len() ==>
            #[trigger] (*final(out))@[i] == spec_node_var_bound(nodes@, i as nat),
{
    if nodes.len() > MAX_BLOCK_NODES {
        return false;
    }
    let mut i: usize = 0;
    while i < nodes.len()
        invariant
            0 <= i <= nodes@.len(),
            nodes@.len() <= MAX_BLOCK_NODES,
            num_vars < 65535,
            spec_nodes_wf(nodes@, num_vars as int),
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == spec_node_var_bound(nodes@, j as nat),
        decreases nodes@.len() - i,
    {
        proof { assert(spec_node_wf(nodes@[i as int], i as int, num_vars as int)); }
        let fb = |f: AbsFlagPub| -> (r: u16)
            requires
                spec_abs_flag_pub_wf(f, i as int),
                i <= MAX_BLOCK_NODES,
                forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == spec_node_var_bound(nodes@, j as nat),
            ensures r == spec_flag_pub_var_bound(nodes@, i as nat, f),
        {
            match f {
                AbsFlagPub::Const(_) => 0,
                AbsFlagPub::Sym(n) => out[n as usize],
            }
        };
        let flb = |f: AbsFlag| -> (r: u16)
            requires
                spec_abs_flag_wf(f, i as int),
                i <= MAX_BLOCK_NODES,
                forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == spec_node_var_bound(nodes@, j as nat),
            ensures r == spec_flag_var_bound(nodes@, i as nat, f),
        {
            match f {
                AbsFlag::Secret | AbsFlag::Const(_) => 0,
                AbsFlag::Sym(n) => out[n as usize],
            }
        };
        let bpb = |b: AbsBytePub| -> (r: u16)
            requires
                spec_abs_byte_pub_wf(b, i as int),
                i <= MAX_BLOCK_NODES,
                forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == spec_node_var_bound(nodes@, j as nat),
            ensures r == spec_byte_pub_var_bound(nodes@, i as nat, b),
        {
            match b {
                AbsBytePub::Const(_) => 0,
                AbsBytePub::SymByte { node, .. } => out[node as usize],
            }
        };
        let val: u16 = match nodes[i] {
            SymNode::Const(_) => 0,
            SymNode::Var(v) => v + 1,
            SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } =>
                max_u16_exec(max_u16_exec(out[a as usize], out[b as usize]), fb(cf_in)),
            SymNode::UnaryVal { a, .. }
            | SymNode::UnaryFlag { a, .. }
            | SymNode::SignExt { a, .. }
            | SymNode::CqoVal { a, .. }
            | SymNode::LoadPub { addr: a, .. } => out[a as usize],
            SymNode::ShiftVal { a, cnt, .. }
            | SymNode::ShiftFlag { a, cnt, .. }
            | SymNode::MulLo { a, b: cnt, .. }
            | SymNode::MulHi { a, b: cnt, .. }
            | SymNode::MulOvf { a, b: cnt, .. }
            | SymNode::BitSetVal { a, bit_off: cnt, .. }
            | SymNode::BtCf { a, bit_off: cnt, .. } =>
                max_u16_exec(out[a as usize], out[cnt as usize]),
            SymNode::DoubleShiftVal { dst, src, cnt, .. }
            | SymNode::DoubleShiftFlag { dst, src, cnt, .. }
            | SymNode::DivQuot { lo: dst, hi: src, div: cnt, .. }
            | SymNode::DivRem { lo: dst, hi: src, div: cnt, .. } =>
                max_u16_exec(max_u16_exec(out[dst as usize], out[src as usize]), out[cnt as usize]),
            SymNode::AddrVal { base, index, .. } => {
                let vb = match base { None => 0, Some(b) => out[b as usize] };
                let vi = match index { None => 0, Some(ix) => out[ix as usize] };
                max_u16_exec(vb, vi)
            }
            SymNode::Ite { cond, t_val, f_val } =>
                max_u16_exec(max_u16_exec(fb(cond), out[t_val as usize]), out[f_val as usize]),
            SymNode::SetccVal { cond } => fb(cond),
            SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
                let m01 = max_u16_exec(bpb(b0), bpb(b1));
                let m23 = max_u16_exec(bpb(b2), bpb(b3));
                let m45 = max_u16_exec(bpb(b4), bpb(b5));
                let m67 = max_u16_exec(bpb(b6), bpb(b7));
                max_u16_exec(max_u16_exec(m01, m23), max_u16_exec(m45, m67))
            }
            SymNode::CondCode { cf, pf, zf, sf, of, .. } => {
                let m1 = max_u16_exec(flb(cf), flb(pf));
                let m2 = max_u16_exec(flb(zf), flb(sf));
                max_u16_exec(max_u16_exec(m1, m2), flb(of))
            }
        };
        out[i] = val;
        i += 1;
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub proof fn lemma_eval_node_var_bound(
    nodes: Seq<SymNode>,
    num_vars: int,
    id: nat,
    bound: nat,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        id < nodes.len(),
        (spec_node_var_bound(nodes, id) as nat) <= bound,
        env1.vars.len() >= bound,
        env2.vars.len() >= bound,
        forall|v: int| 0 <= v < bound ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_eval_node(nodes, id, env1) == spec_eval_node(nodes, id, env2),
    decreases id,
{
    reveal(spec_eval_node);
    reveal_with_fuel(spec_node_var_bound, 2);
    assert(spec_node_wf(nodes[id as int], id as int, num_vars));
    match nodes[id as int] {
        SymNode::Const(_) => {}
        SymNode::Var(v) => {
            assert((v as nat) < bound);
            assert(env1.vars[v as int] == env2.vars[v as int]);
        }
        SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
            lemma_eval_node_var_bound(nodes, num_vars, a as nat, bound, env1, env2);
            lemma_eval_node_var_bound(nodes, num_vars, b as nat, bound, env1, env2);
            if let AbsFlagPub::Sym(n) = cf_in {
                lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound, env1, env2);
            }
        }
        SymNode::UnaryVal { a, .. }
        | SymNode::UnaryFlag { a, .. }
        | SymNode::SignExt { a, .. }
        | SymNode::CqoVal { a, .. }
        | SymNode::LoadPub { addr: a, .. } => {
            lemma_eval_node_var_bound(nodes, num_vars, a as nat, bound, env1, env2);
        }
        SymNode::ShiftVal { a, cnt, .. }
        | SymNode::ShiftFlag { a, cnt, .. }
        | SymNode::MulLo { a, b: cnt, .. }
        | SymNode::MulHi { a, b: cnt, .. }
        | SymNode::MulOvf { a, b: cnt, .. }
        | SymNode::BitSetVal { a, bit_off: cnt, .. }
        | SymNode::BtCf { a, bit_off: cnt, .. } => {
            lemma_eval_node_var_bound(nodes, num_vars, a as nat, bound, env1, env2);
            lemma_eval_node_var_bound(nodes, num_vars, cnt as nat, bound, env1, env2);
        }
        SymNode::DoubleShiftVal { dst, src, cnt, .. }
        | SymNode::DoubleShiftFlag { dst, src, cnt, .. }
        | SymNode::DivQuot { lo: dst, hi: src, div: cnt, .. }
        | SymNode::DivRem { lo: dst, hi: src, div: cnt, .. } => {
            lemma_eval_node_var_bound(nodes, num_vars, dst as nat, bound, env1, env2);
            lemma_eval_node_var_bound(nodes, num_vars, src as nat, bound, env1, env2);
            lemma_eval_node_var_bound(nodes, num_vars, cnt as nat, bound, env1, env2);
        }
        SymNode::AddrVal { base, index, .. } => {
            if let Some(b) = base { lemma_eval_node_var_bound(nodes, num_vars, b as nat, bound, env1, env2); }
            if let Some(ix) = index { lemma_eval_node_var_bound(nodes, num_vars, ix as nat, bound, env1, env2); }
        }
        SymNode::Ite { cond, t_val, f_val } => {
            if let AbsFlagPub::Sym(n) = cond { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound, env1, env2); }
            lemma_eval_node_var_bound(nodes, num_vars, t_val as nat, bound, env1, env2);
            lemma_eval_node_var_bound(nodes, num_vars, f_val as nat, bound, env1, env2);
        }
        SymNode::SetccVal { cond } => {
            if let AbsFlagPub::Sym(n) = cond { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound, env1, env2); }
        }
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
            if let AbsBytePub::SymByte { node, .. } = b0 { lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b1 { lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b2 { lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b3 { lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b4 { lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b5 { lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b6 { lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b7 { lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound, env1, env2); }
        }
        SymNode::CondCode { cf, pf, zf, sf, of, .. } => {
            if let AbsFlag::Sym(n) = cf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound, env1, env2); }
            if let AbsFlag::Sym(n) = pf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound, env1, env2); }
            if let AbsFlag::Sym(n) = zf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound, env1, env2); }
            if let AbsFlag::Sym(n) = sf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound, env1, env2); }
            if let AbsFlag::Sym(n) = of { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound, env1, env2); }
        }
    }
}

// ============================================================================
// Override Default-Compatibility & Mid-Block Fresh Load Declarations (`P3.1`–`P3.2`)
// ============================================================================

pub open spec fn spec_abs_byte_is_pub(b: AbsByte) -> bool {
    matches!(b, AbsByte::Const(_) | AbsByte::PubExpr { .. })
}

pub fn check_abs_byte_is_pub(b: AbsByte) -> (ok: bool)
    ensures ok == spec_abs_byte_is_pub(b),
{
    matches!(b, AbsByte::Const(_) | AbsByte::PubExpr { .. })
}

pub fn check_region_default_is_pub(dc: RegionDefault, off: u32) -> (ok: bool)
    ensures ok == spec_region_default_is_pub(dc, off as int),
{
    match dc {
        RegionDefault::Secret => false,
        RegionDefault::PubUnknown => true,
        RegionDefault::StridedPubPrefix { stride, pub_prefix_len } =>
            stride > 0 && (off % stride) < pub_prefix_len,
        RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } =>
            stride > 0 && !check_in_secret_ranges(num_ranges, ranges, off % stride),
    }
}

/// Every tracked override lies on a non-DMA region and, whenever the target offset's
/// default class is public (`PubUnknown` or inside `StridedPubPrefix`), stores a public `AbsByte`.
pub open spec fn spec_overrides_default_compat(
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
) -> bool {
    forall|i: int| 0 <= i < overrides.len()
        && ((#[trigger] overrides[i]).region_idx as int) < regions.len()
        ==> (
            !regions[overrides[i].region_idx as int].is_dma
            && (spec_region_default_is_pub(regions[overrides[i].region_idx as int].default_class, overrides[i].off as int)
                ==> spec_abs_byte_is_pub(overrides[i].val))
        )
}

pub fn check_overrides_default_compat(
    regions: &[MemRegionSpec],
    overrides: &[TrackedMemByte],
    ov_len: usize,
) -> (ok: bool)
    requires
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, 65536),
    ensures
        ok == spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
{
    let mut i: usize = 0;
    while i < ov_len
        invariant
            0 <= i <= ov_len,
            ov_len <= overrides@.len(),
            spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, 65536),
            forall|j: int| 0 <= j < i ==> ({
                let ov = #[trigger] overrides@.subrange(0, ov_len as int)[j];
                !regions@[ov.region_idx as int].is_dma
                && (spec_region_default_is_pub(regions@[ov.region_idx as int].default_class, ov.off as int)
                    ==> spec_abs_byte_is_pub(ov.val))
            }),
        decreases ov_len - i,
    {
        let ov = overrides[i];
        proof {
            assert(overrides@.subrange(0, ov_len as int)[i as int] == ov);
            assert(spec_override_wf(ov, regions@.len() as int, 65536));
        }
        let reg = regions[ov.region_idx as usize];
        if reg.is_dma {
            return false;
        }
        if check_region_default_is_pub(reg.default_class, ov.off) && !check_abs_byte_is_pub(ov.val) {
            return false;
        }
        i += 1;
    }
    true
}

pub proof fn lemma_overrides_default_compat_implies_no_dma(
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
)
    requires
        spec_overrides_default_compat(regions, overrides),
    ensures
        spec_no_overrides_on_dma(regions, overrides),
{
}

pub proof fn lemma_lookup_override_some_in_seq(
    overrides: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
    ab: AbsByte,
)
    requires
        spec_lookup_override_opt(overrides, r_idx, off) == Some(ab),
    ensures
        exists|i: int| 0 <= i < overrides.len()
            && (#[trigger] overrides[i]).region_idx == r_idx
            && (overrides[i].off as int) == off
            && overrides[i].val == ab,
    decreases overrides.len(),
{
    let last_i = overrides.len() - 1;
    let last = overrides[last_i];
    if last.region_idx == r_idx && (last.off as int) == off {
        assert(overrides[last_i].region_idx == r_idx && (overrides[last_i].off as int) == off && overrides[last_i].val == ab);
    } else {
        lemma_lookup_override_some_in_seq(overrides.drop_last(), r_idx, off, ab);
        let j = choose|j: int| 0 <= j < overrides.drop_last().len()
            && (#[trigger] overrides.drop_last()[j]).region_idx == r_idx
            && (overrides.drop_last()[j].off as int) == off
            && overrides.drop_last()[j].val == ab;
        assert(overrides[j] == overrides.drop_last()[j]);
    }
}

pub proof fn lemma_region_one_byte_default_pub_is_public(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    r_idx: u8,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
)
    requires
        (r_idx as int) < regions.len(),
        spec_region_uses_overrides(regions[r_idx as int].kind),
        spec_overrides_default_compat(regions, overrides),
        spec_region_default_is_pub(
            regions[r_idx as int].default_class,
            (a as int) - (spec_region_base(nodes, regions[r_idx as int], env) as int),
        ),
    ensures
        ({
            let sb = spec_region_one_byte(nodes, regions[r_idx as int], r_idx, overrides, env, a);
            sb == SecByte::Public(spec_pub_byte_or_zero(sb))
        }),
{
    let reg = regions[r_idx as int];
    let base = spec_region_base(nodes, reg, env);
    let off = (a as int) - (base as int);
    if let Some(ab) = spec_lookup_override_opt(overrides, r_idx, off) {
        lemma_lookup_override_some_in_seq(overrides, r_idx, off, ab);
        let i = choose|i: int| 0 <= i < overrides.len()
            && (#[trigger] overrides[i]).region_idx == r_idx
            && (overrides[i].off as int) == off
            && overrides[i].val == ab;
        assert((overrides[i].region_idx as int) < regions.len());
        assert(spec_abs_byte_is_pub(ab));
    }
}

/// Lightweight per-invariant WF predicate that does not reference `func_nodes` / `precond_steps`
/// (implied by `spec_region_inv_wf` whenever `func_nodes` is a prefix of `nodes`), convenient inside `cert_step.rs`.
pub open spec fn spec_region_inv_basic_wf(
    inv: RegionValInv,
    regions: Seq<MemRegionSpec>,
    nodes: Seq<SymNode>,
) -> bool {
    (inv.region_idx as int) < regions.len()
        && spec_region_uses_overrides(regions[inv.region_idx as int].kind)
        && !regions[inv.region_idx as int].is_dma
        && inv.stride > 0
        && (inv.field_off as int) + inv.spec_slot_bytes() <= (inv.stride as int)
        && inv.start_off <= inv.end_off
        && (inv.end_off as int) <= (u32::MAX as int) - 8
        && spec_region_inv_default_pub_ok(inv, regions[inv.region_idx as int])
        && match inv.kind {
            RegionValInvKind::WordRange { width, lo, hi } =>
                lo <= hi && hi <= spec_width_mask(width),
            RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_len,
                min_rem_const_node,
                ..
            } =>
                (target_region as int) < regions.len()
                && (min_rem_const_node as int) < nodes.len()
                && nodes[min_rem_const_node as int] == SymNode::Const(min_rem_len),
        }
}

pub open spec fn spec_region_invs_basic_wf(
    invs: Seq<RegionValInv>,
    regions: Seq<MemRegionSpec>,
    nodes: Seq<SymNode>,
) -> bool {
    invs.len() <= 255
        && (forall|i: int| 0 <= i < invs.len() ==>
            #[trigger] spec_region_inv_basic_wf(invs[i], regions, nodes))
}

pub proof fn lemma_region_invs_wf_implies_basic(
    invs: Seq<RegionValInv>,
    regions: Seq<MemRegionSpec>,
    func_nodes: Seq<SymNode>,
    precond_steps: Seq<VerifiedStep>,
    nodes: Seq<SymNode>,
)
    requires
        spec_region_invs_wf(invs, regions, func_nodes, precond_steps),
        func_nodes.len() <= nodes.len(),
        forall|k: int| 0 <= k < func_nodes.len() ==> #[trigger] nodes[k] == func_nodes[k],
    ensures
        spec_region_invs_basic_wf(invs, regions, nodes),
{
    assert forall|i: int| 0 <= i < invs.len() implies
        #[trigger] spec_region_inv_basic_wf(invs[i], regions, nodes)
    by {
        assert(spec_region_inv_wf(invs[i], regions, func_nodes, precond_steps));
        if let RegionValInvKind::PtrInRegion { min_rem_const_node, .. } = invs[i].kind {
            assert(nodes[min_rem_const_node as int] == func_nodes[min_rem_const_node as int]);
        }
    };
}

/// Declaration of a mid-block fresh public variable `v = num_entry_vars + fi` introduced by
/// a public memory load (`PubUnknown` / `StridedPubPrefix` / `RegionValInv` slot).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FreshVarDecl {
    /// Unconstrained public load (`0` assumptions added to `block.assumptions`).
    Unconstrained,
    /// Load from an active slot of `region_invs[inv_idx]`:
    /// - `WordRange`: adds `2` assumptions (`lo <= v`, `v <= hi`);
    /// - `PtrInRegion`: adds `3` assumptions (`tbase <= v`, `NoOverflowAdd(v - tbase, min_rem)`, `(v - tbase) + min_rem <= tlen`).
    RegionInv {
        inv_idx: u8,
        var_node: u16,
        lo_const_node: u16,
        hi_const_node: u16,
        ptr_off_node: u16,
        ptr_end_node: u16,
    },
}

/// Witness emitted by `read_mem_abs_exec` when an instruction binds a fresh public variable `var_idx`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FreshLoadBind {
    pub var_idx: u16,
    pub var_node: u16,
    pub addr_node: u16,
    pub region_idx: u8,
    pub width: Width,
    pub inv_idx: Option<u8>,
}

pub open spec fn spec_mem_pub_word_at(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    ea: u64,
    w: Width,
) -> u64 {
    let nb = w.spec_bytes();
    let b0 = spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, overrides, env, ea, 0));
    let b1 = if nb >= 2 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, overrides, env, (ea + 1) as u64, 0)) } else { 0u8 };
    let b2 = if nb >= 4 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, overrides, env, (ea + 2) as u64, 0)) } else { 0u8 };
    let b3 = if nb >= 4 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, overrides, env, (ea + 3) as u64, 0)) } else { 0u8 };
    let b4 = if nb >= 8 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, overrides, env, (ea + 4) as u64, 0)) } else { 0u8 };
    let b5 = if nb >= 8 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, overrides, env, (ea + 5) as u64, 0)) } else { 0u8 };
    let b6 = if nb >= 8 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, overrides, env, (ea + 6) as u64, 0)) } else { 0u8 };
    let b7 = if nb >= 8 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, overrides, env, (ea + 7) as u64, 0)) } else { 0u8 };
    spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)
}

pub open spec fn spec_fresh_load_env_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    bound: Option<FreshLoadBind>,
    env: PubEnv,
) -> bool {
    match bound {
        None => true,
        Some(flb) =>
            (flb.var_idx as nat) < env.vars.len()
            && env.vars[flb.var_idx as int] == spec_mem_pub_word_at(
                nodes,
                regions,
                overrides,
                env,
                spec_eval_node(nodes, flb.addr_node as nat, env),
                flb.width,
            ),
    }
}


pub(crate) proof fn lemma_region_invs_hold_region_eq(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env1: PubEnv,
    env2: PubEnv,
    s: SpecConcreteState,
)
    requires
        spec_region_invs_basic_wf(region_invs, regions, nodes),
        forall|r: int| 0 <= r < regions.len() ==> (
            spec_region_base(nodes, #[trigger] regions[r], env1) == spec_region_base(nodes, regions[r], env2)
            && spec_region_len(nodes, regions[r], env1) == spec_region_len(nodes, regions[r], env2)
        ),
    ensures
        spec_region_invs_hold(nodes, regions, region_invs, env1, s)
            == spec_region_invs_hold(nodes, regions, region_invs, env2, s),
{
    assert forall|i: int| 0 <= i < region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env1, s)
            == spec_single_region_inv_holds(nodes, regions, region_invs[i], env2, s)
    by {
        let inv = region_invs[i];
        assert(spec_region_inv_basic_wf(inv, regions, nodes));
        let reg = regions[inv.region_idx as int];
        let rbase1 = spec_region_base(nodes, reg, env1);
        let rbase2 = spec_region_base(nodes, reg, env2);
        let rlen1 = spec_region_len(nodes, reg, env1);
        let rlen2 = spec_region_len(nodes, reg, env2);
        assert(rbase1 == rbase2 && rlen1 == rlen2);
        if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
            let treg = regions[target_region as int];
            assert(spec_region_base(nodes, treg, env1) == spec_region_base(nodes, treg, env2));
            assert(spec_region_len(nodes, treg, env1) == spec_region_len(nodes, treg, env2));
        }
        assert forall|off: int|
            #[trigger] spec_inv_slot_active(inv, rlen1, off) implies (
                spec_inv_value_ok(
                    nodes, regions, inv, env1,
                    spec_post_mem_word_concrete(s.mem, (rbase1 + off) as u64, inv.spec_width()),
                )
                == spec_inv_value_ok(
                    nodes, regions, inv, env2,
                    spec_post_mem_word_concrete(s.mem, (rbase2 + off) as u64, inv.spec_width()),
                )
            )
        by {};
    };
    if spec_region_invs_hold(nodes, regions, region_invs, env1, s) {
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env2, s)
        by {
            assert(spec_single_region_inv_holds(nodes, regions, region_invs[i], env1, s));
        };
    }
    if spec_region_invs_hold(nodes, regions, region_invs, env2, s) {
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env1, s)
        by {
            assert(spec_single_region_inv_holds(nodes, regions, region_invs[i], env2, s));
        };
    }
}

} // verus!
