//! Certificate data structures (`FuncCert`, `BlockCert`, `BlockTermCert`, `CertBundle`),
//! optional release overlay (`PubMemRange`, `ReleaseWitness`, `M3FuncCert`),
//! `SymbolicPolicy`, well-formedness checkers, and entry/exit relation specs.

use crate::isa::decoder::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::step::*;
use vstd::prelude::*;

verus! {


/// Maximum number of active dynamically-released `PubMemRange` slices per program point.
pub const MAX_PUB_RANGES: usize = 32;

/// Maximum number of `MemRegionSpec` entries supported by M3 region overrides.
pub const MAX_M3_REGIONS: usize = 64;

/// Dynamic byte subslice `(region_idx, [off_node, off_node + len_node))` whose bytes
/// are promoted to `Public` (`env.rw_pub_mem[a]`) after a `MemSlice` release point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PubMemRange {
    pub region_idx: u8,
    pub off_node: u16,
    pub len_node: u16,
}

/// Proof witness allowing a memory load at `[mc.addr_node, mc.addr_node + w)`
/// inside a non-public default region by proving containment in `pub_ranges[pub_range_idx]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PubRangeAccessCert {
    pub pub_range_idx: u8,
    pub lo_ule_step: Option<u16>,
    pub access_end_node: u16,
    pub access_end_no_ovf_step: Option<u16>,
    pub range_end_node: u16,
    pub range_end_no_ovf_step: Option<u16>,
    pub hi_ule_step: Option<u16>,
}

/// Proof witness allowing a surviving `PubMemRange` to remain public after a store
/// into the same region by proving `[w_off, w_end)` is disjoint from `[pr_off, pr_end)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PubRangeSurviveCert {
    pub pub_range_idx: u8,
    pub write_before_range: bool,
    pub w_end_node: u16,
    pub w_end_no_ovf_step: Option<u16>,
    pub pr_end_node: u16,
    pub pr_end_no_ovf_step: Option<u16>,
    pub disj_ule_step: Option<u16>,
}

/// Explicit certificate witness tying a concrete hardware-contract release point `rps[rp_idx]`
/// (`ReleasePointSpec` at the current `RIP`) to symbolic DAG / `PubMemRange` promotion.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReleaseWitness {
    Reg {
        rp_idx: u16,
        var_node: u16,
    },
    MemSlice {
        rp_idx: u16,
        region_idx: u8,
        rsp_hint: Option<PubOpHint>,
        ptr_node: u16,
        ptr_eq_step: Option<u16>,
        ptr_slot_mem: Option<MemAccessCert>,
        off_node: u16,
        off_add_node: u16,
        off_eq_step: Option<u16>,
        len_node: u16,
        len_eq_step: Option<u16>,
        len_slot_mem: Option<MemAccessCert>,
        len_bound_step: Option<u16>,
        end_add_node: u16,
        end_no_ovf_step: Option<u16>,
        end_bound_step: Option<u16>,
    },
}

/// Whether a public store creates a new `PubMemRange`, extends an existing one at its upper end,
/// or prepends to an existing one at its lower end.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PubRangeWriteMode {
    Create,
    Extend,
    Prepend,
}

/// Witness proving a public store or `rep` step creates or extends a `PubMemRange` soundly.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PubRangeWriteCert {
    pub mode: PubRangeWriteMode,
    pub target_range_idx: u8,
    pub new_off_node: u16,
    pub new_len_node: u16,
    pub write_off_node: u16,
    pub write_len_node: u16,
    pub write_end_node: u16,
    pub write_end_no_ovf_step: Option<u16>,
    pub old_end_node: u16,
    pub old_end_no_ovf_step: Option<u16>,
    pub new_end_node: u16,
    pub new_end_no_ovf_step: Option<u16>,
    pub lo_ule_step: Option<u16>,
    pub mid_ule_step: Option<u16>,
    pub hi_ule_step: Option<u16>,
}

/// Explicit certificate operation transforming live `PubMemRange` entries at a block
/// terminator or call return without weakening soundness (`rel_w_post <= rel_w_pre`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PubRangeOp {
    /// **Rule B4a**: Merge two live contiguous or overlapping `PubMemRange` slices `idx_a` and
    /// `idx_b` on the same non-DMA region into `[new_off_node, new_off_node + new_len_node)`.
    Merge {
        idx_a: u8,
        idx_b: u8,
        new_off_node: u16,
        new_len_node: u16,
        end_a_node: u16,
        end_a_no_ovf_step: Option<u16>,
        end_b_node: u16,
        end_b_no_ovf_step: Option<u16>,
        new_end_node: u16,
        new_end_no_ovf_step: Option<u16>,
        ba_lo_ule_step: Option<u16>,
        ab_overlap_ule_step: Option<u16>,
        new_hi_ule_step: Option<u16>,
    },
    /// **Rule B4b**: Promote a contiguous slice `[const_off, const_off + const_len)` of
    /// `TrackedMemByte` overrides that are all `AbsByte::Const(_)` or `AbsByte::PubExpr { .. }`
    /// on a non-DMA region into a `PubMemRange`.
    PromoteOvs {
        region_idx: u8,
        const_off: u64,
        const_len: u64,
        new_off_node: u16,
        new_len_node: u16,
        const_end_node: u16,
        region_end_bound_step: Option<u16>,
    },
}

/// Per-instruction M3 overlay accompanying a `BlockCert::inst_hints[i]` entry.
#[derive(Clone, Copy, Debug)]
pub struct M3InstCert<'a> {
    pub releases: &'a [ReleaseWitness],
    pub pub_range_load: Option<PubRangeAccessCert>,
    pub pub_range_write: Option<PubRangeWriteCert>,
    pub secret_store_survive: &'a [PubRangeSurviveCert],
}

/// Witness proving a target `PubMemRange` is contained within mapped source `pub_ranges[src_idx]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct M3EdgeRangeMap {
    pub src_idx: u8,
    pub lo_ule_step: Option<u16>,
    pub dst_end_node: u16,
    pub dst_end_no_ovf_step: Option<u16>,
    pub src_end_node: u16,
    pub src_end_no_ovf_step: Option<u16>,
    pub hi_ule_step: Option<u16>,
}

/// Witness binding one callee region or entry `PubMemRange` into caller `pub_ranges[caller_pr_idx]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct M3CallRangeBind {
    pub caller_pr_idx: u8,
    pub shifted_off_node: Option<u16>,
    pub shifted_off_no_ovf_step: Option<u16>,
    pub lo_ule_step: Option<u16>,
    pub callee_end_node: u16,
    pub callee_end_no_ovf_step: Option<u16>,
    pub caller_end_node: u16,
    pub caller_end_no_ovf_step: Option<u16>,
    pub hi_ule_step: Option<u16>,
}

/// Witness promoting a callee exit `PubMemRange` back into caller `PubMemRange` state on return.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct M3ExitRangeTransfer {
    pub callee_pr_idx: u8,
    pub caller_region_idx: u8,
    pub caller_off_node: u16,
    pub caller_off_eq_step: Option<u16>,
    pub caller_len_node: u16,
    pub caller_len_eq_step: Option<u16>,
    pub callee_end_node: Option<u16>,
    pub callee_end_no_ovf_step: Option<u16>,
    pub callee_end_bound_step: Option<u16>,
}

/// Interprocedural M3 call/return `PubMemRange` certificate paired with `CallCert`.
#[derive(Clone, Copy, Debug)]
pub struct M3CallCert<'a> {
    pub pre_releases: &'a [ReleaseWitness],
    pub region_pub_binds: &'a [Option<M3CallRangeBind>],
    pub entry_range_binds: &'a [Option<M3CallRangeBind>],
    pub exit_range_transfers: &'a [M3ExitRangeTransfer],
    pub ret_edge_ranges: &'a [M3EdgeRangeMap],
    pub post_call_pub_range_ops: &'a [PubRangeOp],
    pub alt_exit_range_transfers: &'a [M3ExitRangeTransfer],
    pub alt_ret_edge_ranges: &'a [M3EdgeRangeMap],
    pub alt_post_call_pub_range_ops: &'a [PubRangeOp],
}

/// **Rule B5**: Witness for `RepMovs` copying a contiguous slice `[win_lo, win_hi)` within a
/// single strided slot (`start_off + q * stride`) of a `RegionDefault::StridedSecretRanges`
/// destination from an aligned slice starting at `src_win_lo` on a distinct non-DMA override
/// source region, where every byte in `[win_lo, win_hi)` is either inside one of the slot's
/// `StridedSecretRanges` or covered by a live constant `PubMemRange` on the source region.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct M3RepStridedCopyCert {
    pub start_off: u32,
    pub slot_cert: Option<MemStrideSlotCert>,
    pub slot_base_node: u16,
    pub win_lo: u32,
    pub win_hi: u32,
    pub rel_off_node: u16,
    pub win_lo_const_node: u16,
    pub rel_lo_ule_step: Option<u16>,
    pub rel_end_node: u16,
    pub rel_end_no_ovf_step: Option<u16>,
    pub win_hi_const_node: u16,
    pub rel_hi_ule_step: Option<u16>,
    pub dst_off_add_node: u16,
    pub dst_off_no_ovf_step: Option<u16>,
    pub dst_off_eq_step: Option<u16>,
    pub src_win_lo: u64,
    pub src_delta_const_node: u16,
    pub src_align_add_node: u16,
    pub src_align_no_ovf_step: Option<u16>,
    pub src_align_eq_step: Option<u16>,
}

/// Per-block M3 certificate paired 1-to-1 with a `BlockCert`.
#[derive(Clone, Copy, Debug)]
pub struct M3BlockCert<'a> {
    pub entry_pub_ranges: &'a [PubMemRange],
    pub inst_certs: &'a [M3InstCert<'a>],
    pub term_releases: &'a [ReleaseWitness],
    pub term_pub_range_load: Option<PubRangeAccessCert>,
    pub term_pub_range_write: Option<PubRangeWriteCert>,
    pub term_rep_strided_copy: Option<M3RepStridedCopyCert>,
    pub term_pub_range_ops: &'a [PubRangeOp],
    pub edge_ranges: &'a [M3EdgeRangeMap],
    pub edge2_ranges: &'a [M3EdgeRangeMap],
    pub call_cert: Option<M3CallCert<'a>>,
    pub exit_ranges: &'a [M3EdgeRangeMap],
    pub entry_untouched_regions: u64,
}

/// Per-function M3 certificate paired 1-to-1 with a `FuncCert`.
#[derive(Clone, Copy, Debug)]
pub struct M3FuncCert<'a> {
    pub entry_pub_ranges: &'a [PubMemRange],
    pub exit_pub_ranges: &'a [PubMemRange],
    pub alt_exit_pub_ranges: &'a [PubMemRange],
    pub alt_exit_untouched_regions: u64,
    pub blocks: &'a [M3BlockCert<'a>],
}

// ============================================================================
// Well-Formedness, Var-Bounds, and Opaque `PubMemRange` Domain Semantics
// ============================================================================

pub open spec fn spec_pub_range_wf(
    pr: PubMemRange,
    regions: Seq<MemRegionSpec>,
    num_nodes: int,
) -> bool {
    (pr.region_idx as int) < regions.len()
        && spec_region_uses_overrides(regions[pr.region_idx as int].kind)
        && !regions[pr.region_idx as int].is_dma
        && (pr.off_node as int) < num_nodes
        && (pr.len_node as int) < num_nodes
}

pub open spec fn spec_pub_ranges_wf(
    prs: Seq<PubMemRange>,
    regions: Seq<MemRegionSpec>,
    num_nodes: int,
) -> bool {
    forall|i: int| 0 <= i < prs.len() ==> spec_pub_range_wf(#[trigger] prs[i], regions, num_nodes)
}

pub fn check_pub_ranges_wf(
    prs: &[PubMemRange],
    regions: &[MemRegionSpec],
    num_nodes: usize,
) -> (ok: bool)
    ensures
        ok == spec_pub_ranges_wf(prs@, regions@, num_nodes as int),
{
    let mut i: usize = 0;
    while i < prs.len()
        invariant
            0 <= i <= prs@.len(),
            forall|k: int| 0 <= k < i ==> spec_pub_range_wf(#[trigger] prs@[k], regions@, num_nodes as int),
        decreases prs@.len() - i,
    {
        let pr = prs[i];
        let ridx = pr.region_idx as usize;
        if ridx >= regions.len()
            || !region_uses_overrides_exec(regions[ridx].kind)
            || regions[ridx].is_dma
            || (pr.off_node as usize) >= num_nodes
            || (pr.len_node as usize) >= num_nodes
        {
            return false;
        }
        i += 1;
    }
    true
}

pub proof fn lemma_pub_ranges_wf_monotone(
    prs: Seq<PubMemRange>,
    regions: Seq<MemRegionSpec>,
    n1: int,
    n2: int,
)
    requires
        spec_pub_ranges_wf(prs, regions, n1),
        n1 <= n2,
    ensures
        spec_pub_ranges_wf(prs, regions, n2),
{
}

pub open spec fn spec_pub_ranges_var_bounds_ok(
    nodes: Seq<SymNode>,
    prs: Seq<PubMemRange>,
    bound: u16,
) -> bool {
    forall|i: int| 0 <= i < prs.len() ==> (
        spec_node_var_bound(nodes, (#[trigger] prs[i]).off_node as nat) <= bound
        && spec_node_var_bound(nodes, prs[i].len_node as nat) <= bound
    )
}

pub fn check_pub_ranges_var_bounds_exec(
    prs: &[PubMemRange],
    pr_len: usize,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bound: u16,
    Ghost(nodes): Ghost<Seq<SymNode>>,
) -> (ok: bool)
    requires
        pr_len <= prs@.len(),
        nodes.len() <= MAX_BLOCK_NODES,
        forall|k: int| 0 <= k < pr_len ==> (
            ((#[trigger] prs@[k]).off_node as int) < nodes.len()
            && (prs@[k].len_node as int) < nodes.len()
        ),
        forall|m: int| 0 <= m < nodes.len() ==> #[trigger] var_bounds@[m] == spec_node_var_bound(nodes, m as nat),
    ensures
        ok == spec_pub_ranges_var_bounds_ok(nodes, prs@.subrange(0, pr_len as int), bound),
{
    let sub_ghost = Ghost(prs@.subrange(0, pr_len as int));
    let mut i: usize = 0;
    while i < pr_len
        invariant
            0 <= i <= pr_len,
            pr_len <= prs@.len(),
            nodes.len() <= MAX_BLOCK_NODES,
            sub_ghost@ =~= prs@.subrange(0, pr_len as int),
            forall|k: int| 0 <= k < pr_len ==> (
                ((#[trigger] prs@[k]).off_node as int) < nodes.len()
                && (prs@[k].len_node as int) < nodes.len()
            ),
            forall|m: int| 0 <= m < nodes.len() ==> #[trigger] var_bounds@[m] == spec_node_var_bound(nodes, m as nat),
            forall|k: int| 0 <= k < i ==> (
                spec_node_var_bound(nodes, (#[trigger] sub_ghost@[k]).off_node as nat) <= bound
                && spec_node_var_bound(nodes, sub_ghost@[k].len_node as nat) <= bound
            ),
        decreases pr_len - i,
    {
        let pr = prs[i];
        if var_bounds[pr.off_node as usize] > bound || var_bounds[pr.len_node as usize] > bound {
            proof {
                assert(sub_ghost@[i as int] == pr);
            }
            return false;
        }
        i += 1;
    }
    true
}

pub proof fn lemma_pub_ranges_var_bounds_ok_weaken(
    nodes: Seq<SymNode>,
    prs: Seq<PubMemRange>,
    b1: u16,
    b2: u16,
)
    requires
        spec_pub_ranges_var_bounds_ok(nodes, prs, b1),
        b1 <= b2,
    ensures
        spec_pub_ranges_var_bounds_ok(nodes, prs, b2),
{
}

pub open spec fn spec_addr_in_pub_range(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    pr: PubMemRange,
    env: PubEnv,
    a: u64,
) -> bool {
    (pr.region_idx as int) < regions.len()
        && ({
            let reg = regions[pr.region_idx as int];
            let base = spec_region_base(nodes, reg, env);
            let rlen = spec_region_len(nodes, reg, env);
            let off = spec_eval_node(nodes, pr.off_node as nat, env);
            let len = spec_eval_node(nodes, pr.len_node as nat, env);
            spec_region_contains(base, rlen, a)
                && (off as int) <= (a as int) - (base as int)
                && (a as int) - (base as int) < (off as int) + (len as int)
        })
}

#[verifier::opaque]
pub open spec fn spec_addr_in_pub_ranges(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
    a: u64,
) -> bool {
    exists|i: int| 0 <= i < prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] prs[i], env, a)
}

pub open spec fn spec_with_pub_ranges(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
    rel: SpecRelState,
) -> SpecRelState {
    if prs.len() == 0 {
        rel
    } else {
        SpecRelState {
            mem: Map::new(
                spec_all_u64_set(),
                |a: u64| if rel.mem[a] == SecByte::Secret && spec_addr_in_pub_ranges(nodes, regions, prs, env, a) {
                    SecByte::Public(env.rw_pub_mem[a])
                } else {
                    rel.mem[a]
                },
            ),
            ..rel
        }
    }
}

pub proof fn lemma_addr_in_pub_range_implies_in_ranges(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
    a: u64,
    i: int,
)
    requires
        0 <= i < prs.len(),
        spec_addr_in_pub_range(nodes, regions, prs[i], env, a),
    ensures
        spec_addr_in_pub_ranges(nodes, regions, prs, env, a),
{
    reveal(spec_addr_in_pub_ranges);
}

pub proof fn lemma_in_pub_ranges_empty(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    env: PubEnv,
    a: u64,
)
    ensures
        !spec_addr_in_pub_ranges(nodes, regions, Seq::empty(), env, a),
{
    reveal(spec_addr_in_pub_ranges);
}

pub proof fn lemma_addr_in_pub_ranges_same_sym(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        spec_regions_wf(regions, nodes.len() as int),
    ensures
        spec_addr_in_pub_ranges(nodes, regions, prs, env1, a)
            == spec_addr_in_pub_ranges(nodes, regions, prs, env2, a),
{
    reveal(spec_addr_in_pub_ranges);
    if spec_addr_in_pub_ranges(nodes, regions, prs, env1, a) {
        let i = choose|i: int| 0 <= i < prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] prs[i], env1, a);
        let pr = prs[i];
        let reg = regions[pr.region_idx as int];
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, pr.off_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, pr.len_node as nat, env1, env2);
        assert(spec_addr_in_pub_range(nodes, regions, prs[i], env2, a));
    }
    if spec_addr_in_pub_ranges(nodes, regions, prs, env2, a) {
        let i = choose|i: int| 0 <= i < prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] prs[i], env2, a);
        let pr = prs[i];
        let reg = regions[pr.region_idx as int];
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, pr.off_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, pr.len_node as nat, env1, env2);
        assert(spec_addr_in_pub_range(nodes, regions, prs[i], env1, a));
    }
}

pub proof fn lemma_addr_in_pub_ranges_var_bound(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    bound: u16,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        spec_pub_ranges_var_bounds_ok(nodes, prs, bound),
        forall|r: int| 0 <= r < regions.len() ==> (
            spec_node_var_bound(nodes, (#[trigger] regions[r]).base_node as nat) <= bound
            && spec_node_var_bound(nodes, regions[r].len_node as nat) <= bound
        ),
        (bound as nat) <= env1.vars.len(),
        (bound as nat) <= env2.vars.len(),
        forall|v: int| 0 <= v < (bound as int) ==> env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_addr_in_pub_ranges(nodes, regions, prs, env1, a)
            == spec_addr_in_pub_ranges(nodes, regions, prs, env2, a),
{
    reveal(spec_addr_in_pub_ranges);
    if spec_addr_in_pub_ranges(nodes, regions, prs, env1, a) {
        let i = choose|i: int| 0 <= i < prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] prs[i], env1, a);
        let pr = prs[i];
        let reg = regions[pr.region_idx as int];
        assert(spec_pub_range_wf(pr, regions, nodes.len() as int));
        assert(spec_region_wf(reg, nodes.len() as int));
        lemma_eval_node_var_bound(nodes, num_vars, reg.base_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, reg.len_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, pr.off_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, pr.len_node as nat, bound as nat, env1, env2);
        assert(spec_addr_in_pub_range(nodes, regions, prs[i], env2, a));
    }
    if spec_addr_in_pub_ranges(nodes, regions, prs, env2, a) {
        let i = choose|i: int| 0 <= i < prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] prs[i], env2, a);
        let pr = prs[i];
        let reg = regions[pr.region_idx as int];
        assert(spec_pub_range_wf(pr, regions, nodes.len() as int));
        assert(spec_region_wf(reg, nodes.len() as int));
        lemma_eval_node_var_bound(nodes, num_vars, reg.base_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, reg.len_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, pr.off_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, pr.len_node as nat, bound as nat, env1, env2);
        assert(spec_addr_in_pub_range(nodes, regions, prs[i], env1, a));
    }
}

pub proof fn lemma_with_pub_ranges_subsumes_base(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
    rel: SpecRelState,
)
    requires
        rel.regs.len() == 128,
        match rel.ymm { None => true, Some(ry) => ry.len() == 512 },
    ensures
        rel_subsumes(rel, spec_with_pub_ranges(nodes, regions, prs, env, rel)),
{
    let rel_w = spec_with_pub_ranges(nodes, regions, prs, env, rel);
    assert forall|a: u64| #[trigger] rel_w.mem_readable[a] implies sec_byte_subsumes(rel.mem[a], rel_w.mem[a]) by {
        lemma_all_u64_contains(a);
    };
}

pub proof fn lemma_with_pub_ranges_in_range_is_pub(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
    rel: SpecRelState,
    param_env: Seq<u8>,
    s: SpecConcreteState,
    i: int,
    a: u64,
)
    requires
        rel.regs.len() == 128,
        0 <= i < prs.len(),
        spec_addr_in_pub_range(nodes, regions, prs[i], env, a),
        rel_matches(spec_with_pub_ranges(nodes, regions, prs, env, rel), param_env, s),
        rel.mem_readable[a],
        match rel.mem[a] {
            SecByte::Param(_) | SecByte::CallerXmm(_) => false,
            _ => true,
        },
    ensures
        ({
            let rel_w = spec_with_pub_ranges(nodes, regions, prs, env, rel);
            rel_w.mem[a] == SecByte::Public(spec_pub_byte_or_zero(rel_w.mem[a]))
                && s.mem[a] == spec_pub_byte_or_zero(rel_w.mem[a])
        }),
{
    reveal(spec_addr_in_pub_ranges);
    lemma_all_u64_contains(a);
    let rel_w = spec_with_pub_ranges(nodes, regions, prs, env, rel);
    assert(spec_addr_in_pub_ranges(nodes, regions, prs, env, a));
    assert(rel_w.mem_readable[a]);
    assert(sec_byte_matches(rel_w.mem[a], param_env, s.mem[a]));
    match rel.mem[a] {
        SecByte::Secret => {
            assert(rel_w.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
        }
        SecByte::Public(v) => {
            assert(rel_w.mem[a] == SecByte::Public(v));
        }
        SecByte::Param(_) | SecByte::CallerXmm(_) => {
            assert(false);
        }
    }
}

pub proof fn lemma_in_pub_ranges_implies_not_dma(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
    a: u64,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        spec_addr_in_pub_ranges(nodes, regions, prs, env, a),
    ensures
        !spec_region_addr_dma(nodes, regions, env, a),
{
    reveal(spec_addr_in_pub_ranges);
    let i = choose|i: int| 0 <= i < prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] prs[i], env, a);
    let r = prs[i].region_idx as int;
    assert(spec_pub_range_wf(prs[i], regions, nodes.len() as int));
    assert(!regions[r].is_dma);
    assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
    if spec_region_addr_dma(nodes, regions, env, a) {
        let rd = choose|rd: int| 0 <= rd < regions.len()
            && (#[trigger] regions[rd]).is_dma
            && spec_region_contains(spec_region_base(nodes, regions[rd], env), spec_region_len(nodes, regions[rd], env), a);
        assert(rd != r);
        assert(spec_region_wf(regions[r], nodes.len() as int));
        assert(spec_region_wf(regions[rd], nodes.len() as int));
        assert(regions[rd].kind == RegionKind::BufferRw || regions[rd].kind == RegionKind::StackArgRo);
        assert(!spec_regions_may_overlap(regions[r].kind, regions[rd].kind));
        assert(spec_ranges_disjoint(
            spec_region_base(nodes, regions[r], env),
            spec_region_len(nodes, regions[r], env) as nat,
            spec_region_base(nodes, regions[rd], env),
            spec_region_len(nodes, regions[rd], env) as nat,
        ));
        assert(false);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_apply_dma_preserves_with_pub_ranges(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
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
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        rel_matches(
            spec_with_pub_ranges(
                nodes,
                regions,
                prs,
                env,
                spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env),
            ),
            param_env1,
            s1,
        ),
        rel_matches(
            spec_with_pub_ranges(
                nodes,
                regions,
                prs,
                env,
                spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env),
            ),
            param_env2,
            s2,
        ),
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
                && rel_matches(spec_with_pub_ranges(nodes, regions, prs, env_dma, rel_dma), param_env1, s1_dma)
                && rel_matches(spec_with_pub_ranges(nodes, regions, prs, env_dma, rel_dma), param_env2, s2_dma)
        }),
{
    let rel = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env);
    let rel_w = spec_with_pub_ranges(nodes, regions, prs, env, rel);
    lemma_with_pub_ranges_subsumes_base(nodes, regions, prs, env, rel);
    lemma_rel_subsumes_matches(rel, rel_w, param_env1, s1);
    lemma_rel_subsumes_matches(rel, rel_w, param_env2, s2);
    lemma_apply_dma_preserves_rel_and_invs(
        nodes,
        regions,
        Seq::empty(),
        Seq::empty(),
        Seq::empty(),
        rdata_base,
        rdata,
        regs,
        sf,
        rip,
        overrides,
        env,
        param_env1,
        param_env2,
        s1,
        s2,
        dma_writes,
    );
    let env_dma = PubEnv {
        rw_pub_mem: spec_apply_dma_mem(rel.mem_dma, env.rw_pub_mem, dma_writes),
        ..env
    };
    let rel_dma = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env_dma);
    let rel_dma_w = spec_with_pub_ranges(nodes, regions, prs, env_dma, rel_dma);
    let s1_dma = spec_apply_dma(s1, dma_writes);
    let s2_dma = spec_apply_dma(s2, dma_writes);

    assert forall|a: u64| #[trigger] rel_dma_w.mem_readable[a] implies (
        sec_byte_matches(rel_dma_w.mem[a], param_env1, s1_dma.mem[a])
        && sec_byte_matches(rel_dma_w.mem[a], param_env2, s2_dma.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        assert(rel_dma.mem_readable[a]);
        assert(rel.mem_readable[a]);
        assert(rel_w.mem_readable[a]);
        if prs.len() > 0
            && rel_dma.mem[a] == SecByte::Secret
            && spec_addr_in_pub_ranges(nodes, regions, prs, env_dma, a)
        {
            lemma_addr_in_pub_ranges_same_sym(nodes, regions, prs, env_dma, env, a);
            lemma_in_pub_ranges_implies_not_dma(nodes, regions, rdata_base, rdata, prs, env, a);
            assert(!rel.mem_dma[a]);
            assert(!s1.mem_dma[a]);
            assert(!s2.mem_dma[a]);
            lemma_apply_dma_preserves_non_dma(rel.mem_dma, env.rw_pub_mem, dma_writes, a);
            lemma_apply_dma_preserves_non_dma(s1.mem_dma, s1.mem, dma_writes, a);
            lemma_apply_dma_preserves_non_dma(s2.mem_dma, s2.mem, dma_writes, a);
            reveal(spec_addr_in_pub_ranges);
            let i = choose|i: int| 0 <= i < prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] prs[i], env, a);
            let r = prs[i].region_idx as int;
            assert(spec_pub_range_wf(prs[i], regions, nodes.len() as int));
            lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_dma, env);
            lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_dma, env);
            lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, overrides, env, r, a, 0);
            lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, overrides, env_dma, r, a, 0);
            if let Some(ab) = spec_lookup_override_opt(overrides, r as u8, (a as int) - (spec_region_base(nodes, regions[r], env) as int)) {
                if let AbsByte::PubExpr { node, .. } = ab {
                    lemma_eval_node_same_sym(nodes, node as nat, env_dma, env);
                }
            }
            assert(rel.mem[a] == rel_dma.mem[a]);
            assert(rel_w.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
            assert(sec_byte_matches(rel_w.mem[a], param_env1, s1.mem[a]));
            assert(sec_byte_matches(rel_w.mem[a], param_env2, s2.mem[a]));
            assert(s1_dma.mem[a] == env_dma.rw_pub_mem[a]);
            assert(s2_dma.mem[a] == env_dma.rw_pub_mem[a]);
        } else {
            assert(rel_dma_w.mem[a] == rel_dma.mem[a]);
        }
    };
}

// =========================================================================
// Untouched-region bitmask specs, exec checks, and frame lemmas
// =========================================================================

pub closed spec fn spec_mask_has_region(mask: u64, ridx: int) -> bool {
    0 <= ridx < 64 && ((mask >> (ridx as u64)) & 1u64) != 0u64
}

pub fn mask_has_region_exec(mask: u64, ridx: usize) -> (res: bool)
    ensures
        res <==> spec_mask_has_region(mask, ridx as int),
{
    if ridx < 64 {
        ((mask >> (ridx as u64)) & 1u64) != 0u64
    } else {
        false
    }
}

pub open spec fn spec_mask_subset(sub: u64, sup: u64) -> bool {
    forall|r: int| 0 <= r < 64 && spec_mask_has_region(sub, r) ==> spec_mask_has_region(sup, r)
}

proof fn lemma_bit_subset_pointwise(sub: u64, sup: u64, r: u64)
    requires
        r < 64u64,
        (sub & !sup) == 0u64,
        ((sub >> r) & 1u64) != 0u64,
    ensures
        ((sup >> r) & 1u64) != 0u64,
{
    assert(((sup >> r) & 1u64) != 0u64) by (bit_vector)
        requires
            r < 64u64,
            (sub & !sup) == 0u64,
            ((sub >> r) & 1u64) != 0u64;
}

proof fn lemma_nonzero_u64_has_bit(x: u64) -> (r: u64)
    requires
        x != 0u64,
    ensures
        r < 64u64,
        ((x >> r) & 1u64) != 0u64,
    decreases x,
{
    if (x & 1u64) != 0u64 {
        assert(((x >> 0u64) & 1u64) != 0u64) by (bit_vector)
            requires
                (x & 1u64) != 0u64;
        0u64
    } else {
        let x1 = x >> 1u64;
        assert(x1 != 0u64 && x1 < x) by (bit_vector)
            requires
                x != 0u64,
                (x & 1u64) == 0u64,
                x1 == (x >> 1u64);
        let r0 = lemma_nonzero_u64_has_bit(x1);
        assert(r0 < 63u64) by (bit_vector)
            requires
                r0 < 64u64,
                x1 == (x >> 1u64),
                ((x1 >> r0) & 1u64) != 0u64;
        let r = (r0 + 1u64) as u64;
        assert(((x >> r) & 1u64) != 0u64) by (bit_vector)
            requires
                r0 < 63u64,
                r == add(r0, 1u64),
                x1 == (x >> 1u64),
                ((x1 >> r0) & 1u64) != 0u64;
        r
    }
}

proof fn lemma_bit_diff_witness(sub: u64, sup: u64, r: u64)
    requires
        r < 64u64,
        (((sub & !sup) >> r) & 1u64) != 0u64,
    ensures
        ((sub >> r) & 1u64) != 0u64,
        ((sup >> r) & 1u64) == 0u64,
{
    assert(((sub >> r) & 1u64) != 0u64 && ((sup >> r) & 1u64) == 0u64) by (bit_vector)
        requires
            r < 64u64,
            (((sub & !sup) >> r) & 1u64) != 0u64;
}

pub fn check_mask_subset_exec(sub: u64, sup: u64) -> (ok: bool)
    ensures
        ok <==> spec_mask_subset(sub, sup),
{
    let diff = sub & !sup;
    let ok = diff == 0u64;
    proof {
        if ok {
            assert forall|r: int|
                0 <= r < 64 && spec_mask_has_region(sub, r) implies spec_mask_has_region(sup, r)
            by {
                lemma_bit_subset_pointwise(sub, sup, r as u64);
            };
        } else {
            let r = lemma_nonzero_u64_has_bit(diff);
            lemma_bit_diff_witness(sub, sup, r);
            assert(spec_mask_has_region(sub, r as int));
            assert(!spec_mask_has_region(sup, r as int));
        }
    }
    ok
}

pub closed spec fn spec_clear_region_bit(mask: u64, ridx: int) -> u64 {
    if 0 <= ridx < 64 {
        mask & !(1u64 << (ridx as u64))
    } else {
        mask
    }
}

pub fn clear_region_bit_exec(mask: u64, ridx: usize) -> (out: u64)
    ensures
        out == spec_clear_region_bit(mask, ridx as int),
{
    if ridx < 64 {
        mask & !(1u64 << (ridx as u64))
    } else {
        mask
    }
}

pub proof fn lemma_clear_region_bit_spec(mask: u64, ridx: int, r: int)
    ensures
        spec_mask_has_region(spec_clear_region_bit(mask, ridx), r)
            <==> (spec_mask_has_region(mask, r) && r != ridx),
{
    if 0 <= ridx < 64 && 0 <= r < 64 {
        let ru = r as u64;
        let iu = ridx as u64;
        let cleared = mask & !(1u64 << iu);
        assert(((cleared >> ru) & 1u64) != 0u64 <==> (((mask >> ru) & 1u64) != 0u64 && ru != iu))
            by (bit_vector)
            requires
                ru < 64u64,
                iu < 64u64,
                cleared == (mask & !(1u64 << iu));
    }
}

pub proof fn lemma_mask_has_region_zero(ridx: int)
    ensures
        !spec_mask_has_region(0u64, ridx),
{
    if 0 <= ridx < 64 {
        let ru = ridx as u64;
        assert(((0u64 >> ru) & 1u64) == 0u64) by (bit_vector)
            requires
                ru < 64u64;
    }
}

pub proof fn lemma_mask_subset_zero(sup: u64)
    ensures
        spec_mask_subset(0u64, sup),
{
    assert forall|r: int| 0 <= r < 64 && spec_mask_has_region(0u64, r) implies spec_mask_has_region(sup, r) by {
        lemma_mask_has_region_zero(r);
    };
}

pub proof fn lemma_mask_has_region_bounds(mask: u64, ridx: int)
    ensures
        spec_mask_has_region(mask, ridx) ==> 0 <= ridx < 64,
{
}

pub proof fn lemma_mask_subset_refl(mask: u64)
    ensures
        spec_mask_subset(mask, mask),
{
}

pub proof fn lemma_mask_subset_trans(a: u64, b: u64, c: u64)
    requires
        spec_mask_subset(a, b),
        spec_mask_subset(b, c),
    ensures
        spec_mask_subset(a, c),
{
}

pub proof fn lemma_mask_subset_clear(mask: u64, ridx: int)
    ensures
        spec_mask_subset(spec_clear_region_bit(mask, ridx), mask),
{
    let out = spec_clear_region_bit(mask, ridx);
    assert forall|r: int| 0 <= r < 64 && spec_mask_has_region(out, r) implies spec_mask_has_region(mask, r) by {
        lemma_clear_region_bit_spec(mask, ridx, r);
    };
}

pub open spec fn spec_untouched_mask_wf(mask: u64, regions: Seq<MemRegionSpec>) -> bool {
    forall|r: int| spec_mask_has_region(mask, r) ==> (
        0 <= r < regions.len()
        && regions[r].kind == RegionKind::BufferRw
        && !regions[r].is_dma
    )
}

pub fn check_untouched_mask_wf_exec(mask: u64, regions: &[MemRegionSpec]) -> (ok: bool)
    ensures
        ok <==> spec_untouched_mask_wf(mask, regions@),
{
    let mut r: usize = 0;
    while r < 64
        invariant
            0 <= r <= 64,
            forall|k: int| 0 <= k < r && spec_mask_has_region(mask, k) ==> (
                0 <= k < regions@.len()
                && regions@[k].kind == RegionKind::BufferRw
                && !regions@[k].is_dma
            ),
        decreases 64 - r,
    {
        if mask_has_region_exec(mask, r) {
            if r >= regions.len() {
                return false;
            }
            let reg = &regions[r];
            let kind_ok = match reg.kind {
                RegionKind::BufferRw => true,
                _ => false,
            };
            if !kind_ok || reg.is_dma {
                return false;
            }
        }
        r += 1;
    }
    true
}

pub proof fn lemma_untouched_mask_wf_zero(regions: Seq<MemRegionSpec>)
    ensures
        spec_untouched_mask_wf(0u64, regions),
{
    assert forall|r: int| spec_mask_has_region(0u64, r) implies (
        0 <= r < regions.len()
        && regions[r].kind == RegionKind::BufferRw
        && !regions[r].is_dma
    ) by {
        lemma_mask_has_region_zero(r);
    };
}

pub proof fn lemma_untouched_mask_wf_clear(mask: u64, regions: Seq<MemRegionSpec>, ridx: int)
    requires
        spec_untouched_mask_wf(mask, regions),
    ensures
        spec_untouched_mask_wf(spec_clear_region_bit(mask, ridx), regions),
{
    let out = spec_clear_region_bit(mask, ridx);
    assert forall|r: int| spec_mask_has_region(out, r) implies (
        0 <= r < regions.len()
        && regions[r].kind == RegionKind::BufferRw
        && !regions[r].is_dma
    ) by {
        lemma_clear_region_bit_spec(mask, ridx, r);
    };
}

pub proof fn lemma_untouched_mask_wf_subset(sub: u64, sup: u64, regions: Seq<MemRegionSpec>)
    requires
        spec_untouched_mask_wf(sup, regions),
        spec_mask_subset(sub, sup),
    ensures
        spec_untouched_mask_wf(sub, regions),
{
    assert forall|r: int| spec_mask_has_region(sub, r) implies (
        0 <= r < regions.len()
        && regions[r].kind == RegionKind::BufferRw
        && !regions[r].is_dma
    ) by {
        if spec_mask_has_region(sub, r) {
            assert(0 <= r < 64);
            assert(spec_mask_has_region(sup, r));
        }
    };
}

pub open spec fn spec_addr_in_region_mask(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    mask: u64,
    env: PubEnv,
    a: u64,
) -> bool {
    exists|r: int|
        0 <= r < regions.len()
        && spec_mask_has_region(mask, r)
        && spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[r], env),
            spec_region_len(nodes, regions[r], env),
            a,
        )
}

pub open spec fn spec_untouched_mem_holds(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    mask: u64,
    env: PubEnv,
    s_entry: SpecConcreteState,
    s_cur: SpecConcreteState,
) -> bool {
    forall|a: u64| #[trigger] spec_addr_in_region_mask(nodes, regions, mask, env, a) ==>
        s_cur.mem[a] == s_entry.mem[a]
}

pub proof fn lemma_untouched_mem_holds_zero(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    env: PubEnv,
    s_entry: SpecConcreteState,
    s_cur: SpecConcreteState,
)
    ensures
        spec_untouched_mem_holds(nodes, regions, 0u64, env, s_entry, s_cur),
{
    assert forall|a: u64| #[trigger] spec_addr_in_region_mask(nodes, regions, 0u64, env, a) implies
        s_cur.mem[a] == s_entry.mem[a]
    by {
        let r = choose|r: int|
            0 <= r < regions.len()
            && spec_mask_has_region(0u64, r)
            && spec_region_contains(
                spec_region_base(nodes, #[trigger] regions[r], env),
                spec_region_len(nodes, regions[r], env),
                a,
            );
        lemma_mask_has_region_zero(r);
    };
}

pub proof fn lemma_untouched_mem_holds_subset(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    sub: u64,
    sup: u64,
    env: PubEnv,
    s_entry: SpecConcreteState,
    s_cur: SpecConcreteState,
)
    requires
        spec_mask_subset(sub, sup),
        spec_untouched_mem_holds(nodes, regions, sup, env, s_entry, s_cur),
    ensures
        spec_untouched_mem_holds(nodes, regions, sub, env, s_entry, s_cur),
{
    assert forall|a: u64| #[trigger] spec_addr_in_region_mask(nodes, regions, sub, env, a) implies
        s_cur.mem[a] == s_entry.mem[a]
    by {
        let r = choose|r: int|
            0 <= r < regions.len()
            && spec_mask_has_region(sub, r)
            && spec_region_contains(
                spec_region_base(nodes, #[trigger] regions[r], env),
                spec_region_len(nodes, regions[r], env),
                a,
            );
        assert(0 <= r < 64);
        assert(spec_mask_has_region(sup, r));
        assert(spec_addr_in_region_mask(nodes, regions, sup, env, a));
    };
}

pub proof fn lemma_addr_in_region_mask_same_sym(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    mask: u64,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_addr_in_region_mask(nodes, regions, mask, env1, a)
            <==> spec_addr_in_region_mask(nodes, regions, mask, env2, a),
{
    if spec_addr_in_region_mask(nodes, regions, mask, env1, a) {
        let r = choose|r: int|
            0 <= r < regions.len()
            && spec_mask_has_region(mask, r)
            && spec_region_contains(
                spec_region_base(nodes, #[trigger] regions[r], env1),
                spec_region_len(nodes, regions[r], env1),
                a,
            );
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env1, env2);
    }
    if spec_addr_in_region_mask(nodes, regions, mask, env2, a) {
        let r = choose|r: int|
            0 <= r < regions.len()
            && spec_mask_has_region(mask, r)
            && spec_region_contains(
                spec_region_base(nodes, #[trigger] regions[r], env2),
                spec_region_len(nodes, regions[r], env2),
                a,
            );
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env1, env2);
    }
}

pub proof fn lemma_untouched_mem_holds_same_sym(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    mask: u64,
    env1: PubEnv,
    env2: PubEnv,
    s_entry: SpecConcreteState,
    s_cur: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
        spec_untouched_mem_holds(nodes, regions, mask, env1, s_entry, s_cur),
    ensures
        spec_untouched_mem_holds(nodes, regions, mask, env2, s_entry, s_cur),
{
    assert forall|a: u64| #[trigger] spec_addr_in_region_mask(nodes, regions, mask, env2, a) implies
        s_cur.mem[a] == s_entry.mem[a]
    by {
        lemma_addr_in_region_mask_same_sym(nodes, regions, mask, env1, env2, a);
    };
}

pub proof fn lemma_in_region_mask_implies_not_dma(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    mask: u64,
    env: PubEnv,
    a: u64,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_untouched_mask_wf(mask, regions),
        spec_addr_in_region_mask(nodes, regions, mask, env, a),
    ensures
        !spec_region_addr_dma(nodes, regions, env, a),
{
    let r = choose|r: int|
        0 <= r < regions.len()
        && spec_mask_has_region(mask, r)
        && spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[r], env),
            spec_region_len(nodes, regions[r], env),
            a,
        );
    assert(!regions[r].is_dma);
    assert(regions[r].kind == RegionKind::BufferRw);
    if spec_region_addr_dma(nodes, regions, env, a) {
        let rd = choose|rd: int| 0 <= rd < regions.len()
            && (#[trigger] regions[rd]).is_dma
            && spec_region_contains(
                spec_region_base(nodes, regions[rd], env),
                spec_region_len(nodes, regions[rd], env),
                a,
            );
        assert(rd != r);
        assert(spec_region_wf(regions[r], nodes.len() as int));
        assert(spec_region_wf(regions[rd], nodes.len() as int));
        assert(regions[rd].kind == RegionKind::BufferRw || regions[rd].kind == RegionKind::StackArgRo);
        assert(!spec_regions_may_overlap(regions[r].kind, regions[rd].kind));
        assert(spec_ranges_disjoint(
            spec_region_base(nodes, regions[r], env),
            spec_region_len(nodes, regions[r], env) as nat,
            spec_region_base(nodes, regions[rd], env),
            spec_region_len(nodes, regions[rd], env) as nat,
        ));
        assert(false);
    }
}

pub proof fn lemma_apply_dma_preserves_untouched_mem(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    rdata_base: u64,
    rdata: Seq<u8>,
    regs: Seq<AbsByte>,
    sf: SymFlags,
    rip: u64,
    overrides: Seq<TrackedMemByte>,
    mask: u64,
    env: PubEnv,
    param_env: Seq<u8>,
    s_entry: SpecConcreteState,
    s: SpecConcreteState,
    dma_writes: Seq<(u64, u8)>,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        spec_untouched_mask_wf(mask, regions),
        rel_matches(
            spec_with_pub_ranges(
                nodes,
                regions,
                prs,
                env,
                spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env),
            ),
            param_env,
            s,
        ),
        spec_untouched_mem_holds(nodes, regions, mask, env, s_entry, s),
    ensures
        ({
            let rel = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env);
            let env_dma = PubEnv {
                rw_pub_mem: spec_apply_dma_mem(rel.mem_dma, env.rw_pub_mem, dma_writes),
                ..env
            };
            spec_untouched_mem_holds(nodes, regions, mask, env_dma, s_entry, spec_apply_dma(s, dma_writes))
        }),
{
    let rel = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env);
    let rel_w = spec_with_pub_ranges(nodes, regions, prs, env, rel);
    let env_dma = PubEnv {
        rw_pub_mem: spec_apply_dma_mem(rel.mem_dma, env.rw_pub_mem, dma_writes),
        ..env
    };
    let s_dma = spec_apply_dma(s, dma_writes);
    lemma_with_pub_ranges_subsumes_base(nodes, regions, prs, env, rel);
    lemma_rel_subsumes_matches(rel, rel_w, param_env, s);

    assert forall|a: u64| #[trigger] spec_addr_in_region_mask(nodes, regions, mask, env_dma, a) implies
        s_dma.mem[a] == s_entry.mem[a]
    by {
        lemma_all_u64_contains(a);
        lemma_addr_in_region_mask_same_sym(nodes, regions, mask, env, env_dma, a);
        lemma_in_region_mask_implies_not_dma(nodes, regions, rdata_base, rdata, mask, env, a);
        assert(rel.mem_readable[a]);
        assert(!rel.mem_dma[a]);
        assert(!s.mem_dma[a]);
        lemma_apply_dma_preserves_non_dma(s.mem_dma, s.mem, dma_writes, a);
        assert(s_dma.mem[a] == s.mem[a]);
        assert(s.mem[a] == s_entry.mem[a]);
    };
}


// ============================================================================
// Certificate Data Structures (`#![no_std]`, Zero-Alloc Slice Bundle)
// ============================================================================

/// Intra-procedural CFG edge certificate mapping source block state into `target_block`.
#[derive(Clone, Copy, Debug)]
pub struct EdgeCert<'a> {
    pub target_block: u16,
    pub var_subst: &'a [u16],
    pub node_map: &'a [u16],
    pub edge_hyps: &'a [Constraint],
    pub edge_hyp_sources: &'a [Option<u16>],
    pub edge_steps: &'a [VerifiedStep],
    pub assumption_proofs: &'a [u16],
    pub reg_eq_steps: &'a [Option<u16>; 128],
    pub flag_eq_steps: [Option<u16>; 8],
    pub ov_eq_steps: &'a [Option<u16>],
}

/// Binds a callee `MemRegionSpec` to a containing caller `MemRegionSpec`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CalleeRegionBind {
    pub caller_region_idx: u8,
    pub const_sub_off: Option<u32>,
    pub sub_off_node: Option<u16>,
    pub sub_base_add_node: u16,
    pub base_eq_step: Option<u16>,
    pub sub_end_add_node: u16,
    pub end_no_ovf_step: Option<u16>,
    pub end_bound_step: Option<u16>,
    pub sub_stride_slot: Option<MemStrideSlotCert>,
}

/// Transfers a certified post-state override byte from `callee.exit_overrides` into caller `overrides`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CalleeMemTransfer {
    pub callee_exit_ov_idx: u16,
    pub bound_step: Option<u16>,
}

/// Alternate return-continuation certificate when a callee has `alt_exit: Some(...)`
/// (e.g. `Option<StructWithSlice>` returning `Some` vs `None`).
#[derive(Clone, Copy, Debug)]
pub struct AltCallRet<'a> {
    pub exit_mem_transfers: &'a [CalleeMemTransfer],
    pub callee_exit_var_nodes: &'a [u16],
    pub callee_exit_node_map: &'a [u16],
    pub ret_edge: EdgeCert<'a>,
}

/// Alternate function exit specification (e.g. `None`/`Err` variant of a 2-variant parser).
#[derive(Clone, Copy, Debug)]
pub struct AltExitSpec<'a> {
    pub postconditions: &'a [Constraint],
    pub exit_core: SymCoreState,
    pub exit_overrides: &'a [TrackedMemByte],
}

/// Interprocedural `call rel32` certificate (strictly acyclic: `callee_idx > caller_idx`).
#[derive(Clone, Copy, Debug)]
pub struct CallCert<'a> {
    pub callee_idx: u16,
    pub rsp_hint: PubOpHint,
    pub new_rsp_raw_node: u16,
    pub new_rsp_node: u16,
    pub new_rsp_eq_step: Option<u16>,
    pub push_mem: MemAccessCert,
    pub ret_addr_const_node: u16,
    pub ret_addr_eq_step: Option<u16>,
    pub callee_var_subst: &'a [u16],
    pub callee_node_map: &'a [u16],
    pub callee_precond_proofs: &'a [u16],
    pub entry_reg_eq_steps: &'a [Option<u16>; 128],
    pub entry_flag_eq_steps: [Option<u16>; 8],
    pub entry_ov_eq_steps: &'a [Option<u16>],
    pub region_binds: &'a [CalleeRegionBind],
    pub exit_mem_transfers: &'a [CalleeMemTransfer],
    pub callee_exit_var_nodes: &'a [u16],
    pub callee_exit_node_map: &'a [u16],
    pub ret_edge: EdgeCert<'a>,
    pub alt_ret: Option<AltCallRet<'a>>,
}

/// Certificate for `rep movs*` / `rep stos*` string loop instructions.
#[derive(Clone, Copy, Debug)]
pub struct RepCert<'a> {
    pub rcx_hint: PubOpHint,
    pub zero_node: u16,
    pub done_edge: Option<EdgeCert<'a>>,
    pub body_hyps: &'a [Constraint],
    pub body_hyp_sources: &'a [Option<u16>],
    pub body_steps: &'a [VerifiedStep],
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
    pub loop_edge: Option<EdgeCert<'a>>,
}

/// Certificate for `iretq` returning from a CPL0 interrupt handler (`func.isr_frame_region == Some(fr)`).
#[derive(Clone, Copy, Debug)]
pub struct IretqCert<'a> {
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
    pub exit_postcond_proofs: &'a [u16],
    pub exit_reg_eq_steps: &'a [Option<u16>; 128],
    pub exit_flag_eq_steps: [Option<u16>; 8],
    pub exit_ov_eq_steps: &'a [Option<u16>],
}

/// Interrupt-delivery sub-certificate for `hlt` when `IF == true`.
#[derive(Clone, Copy, Debug)]
pub struct HltIrqCert<'a> {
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
    pub resume_edge: EdgeCert<'a>,
}

/// Certificate for `hlt` (`0xf4`) instruction.
#[derive(Clone, Copy, Debug)]
pub struct HltCert<'a> {
    pub stay_edge: EdgeCert<'a>,
    pub irq: Option<HltIrqCert<'a>>,
}

/// Unreachability certificate for `ud2` (`0x0f 0x0b`) trap terminator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ud2Cert {
    pub false_step: u16,
    pub alt_step: Option<u16>,
}

/// Basic-block terminator certificate.
#[derive(Clone, Copy, Debug)]
pub enum BlockTermCert<'a> {
    Jmp {
        edge: EdgeCert<'a>,
    },
    Jcc {
        cond_node: Option<u16>,
        flag_eq_step: Option<u16>,
        taken_edge: Option<EdgeCert<'a>>,
        not_taken_edge: Option<EdgeCert<'a>>,
    },
    Ret {
        use_alt_exit: bool,
        rsp_hint: PubOpHint,
        ret_mem: MemAccessCert,
        ret_val_eq_step: Option<u16>,
        new_rsp_raw_node: u16,
        new_rsp_node: u16,
        new_rsp_eq_step: Option<u16>,
        exit_extra_var_subst: &'a [u16],
        exit_extra_node_map: &'a [u16],
        exit_postcond_proofs: &'a [u16],
        exit_reg_eq_steps: &'a [Option<u16>; 128],
        exit_flag_eq_steps: [Option<u16>; 8],
        exit_ov_eq_steps: &'a [Option<u16>],
    },
    Rep(RepCert<'a>),
    Call(CallCert<'a>),
    Iretq(IretqCert<'a>),
    Hlt(HltCert<'a>),
    Ud2Unreachable(Ud2Cert),
    Fallthrough {
        last_hint: InstCertHint,
        edge: EdgeCert<'a>,
    },
}

/// Inductive basic-block certificate.
#[derive(Clone, Copy, Debug)]
pub struct BlockCert<'a> {
    pub num_vars: u16,
    pub num_entry_vars: u16,
    pub num_entry_assumptions: u16,
    pub fresh_vars: &'a [FreshVarDecl],
    pub entry_node_len: u16,
    pub nodes: &'a [SymNode],
    pub assumptions: &'a [Constraint],
    pub entry_core: SymCoreState,
    pub entry_overrides: &'a [TrackedMemByte],
    pub steps: &'a [VerifiedStep],
    pub inst_hints: &'a [InstCertHint],
    pub term: BlockTermCert<'a>,
}

/// Whole-function inductive relational constant-time contract & CFG certificate.
#[derive(Clone, Copy, Debug)]
pub struct FuncCert<'a> {
    pub entry_rip: u64,
    pub expected_irq_rip: Option<u64>,
    pub isr_frame_region: Option<u8>,
    pub num_func_vars: u16,
    pub num_exit_vars: u16,
    pub entry_func_node_len: u16,
    pub ret_addr_node: u16,
    pub func_nodes: &'a [SymNode],
    pub preconditions: &'a [Constraint],
    pub precond_steps: &'a [VerifiedStep],
    pub postconditions: &'a [Constraint],
    pub regions: &'a [MemRegionSpec],
    pub region_invs: &'a [RegionValInv],
    pub entry_core: SymCoreState,
    pub entry_overrides: &'a [TrackedMemByte],
    pub exit_core: SymCoreState,
    pub exit_overrides: &'a [TrackedMemByte],
    pub alt_exit: Option<AltExitSpec<'a>>,
    pub blocks: &'a [BlockCert<'a>],
    /// `true` strictly for leaf functions that execute VEX/SSE SIMD instructions.
    /// Scalar functions keep `uses_simd = false`, `block_entry_ymms = &[]`, `exit_ymm = None`
    /// so `SymCoreState` and `BlockCert` incur zero vector-state bloat.
    pub uses_simd: bool,
    pub block_entry_ymms: &'a [crate::symbolic::simd::SymYmmState],
    pub exit_ymm: Option<crate::symbolic::simd::SymYmmState>,
}

/// Interprocedural certificate bundle (`funcs[0]` is the root entry point; callees satisfy `callee_idx > caller_idx`).
#[derive(Clone, Copy, Debug)]
pub struct CertBundle<'a> {
    pub funcs: &'a [FuncCert<'a>],
    pub irq_cert_idx: Option<u16>,
    pub m3_funcs: Option<&'a [M3FuncCert<'a>]>,
}



// ============================================================================
// Unified Symbolic Verification Policy & Zero-Alloc Empty Overlay Helpers
// ============================================================================

/// Policy parameterizing the single unified symbolic verifier across M1, M2, and M3.
/// Enforces `policy.single_trace ==> !policy.allow_releases`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SymbolicPolicy {
    pub single_trace: bool,
    pub check_cfi_and_stack: bool,
    pub diverging_root: bool,
    pub allow_releases: bool,
}

impl SymbolicPolicy {
    pub open spec fn spec_valid(self) -> bool {
        self.single_trace ==> !self.allow_releases
    }

    pub const M1: Self = Self {
        single_trace: false,
        check_cfi_and_stack: false,
        diverging_root: false,
        allow_releases: false,
    };

    pub const M2: Self = Self {
        single_trace: true,
        check_cfi_and_stack: true,
        diverging_root: true,
        allow_releases: false,
    };

    pub const M3: Self = Self {
        single_trace: false,
        check_cfi_and_stack: false,
        diverging_root: true,
        allow_releases: true,
    };
}

pub open spec fn spec_is_empty_m3_block(mb: M3BlockCert<'_>) -> bool {
    mb.entry_pub_ranges@.len() == 0
        && mb.inst_certs@.len() == 0
        && mb.term_releases@.len() == 0
        && mb.term_pub_range_load.is_none()
        && mb.term_pub_range_write.is_none()
        && mb.term_rep_strided_copy.is_none()
        && mb.term_pub_range_ops@.len() == 0
        && mb.edge_ranges@.len() == 0
        && mb.edge2_ranges@.len() == 0
        && mb.call_cert.is_none()
        && mb.exit_ranges@.len() == 0
        && mb.entry_untouched_regions == 0u64
}

pub open spec fn spec_is_empty_m3_func(mf: M3FuncCert<'_>) -> bool {
    mf.entry_pub_ranges@.len() == 0
        && mf.exit_pub_ranges@.len() == 0
        && mf.alt_exit_pub_ranges@.len() == 0
        && mf.alt_exit_untouched_regions == 0u64
        && mf.blocks@.len() == 0
}

pub open spec fn spec_is_empty_m3_call(mc: M3CallCert<'_>) -> bool {
    mc.pre_releases@.len() == 0
        && mc.region_pub_binds@.len() == 0
        && mc.entry_range_binds@.len() == 0
        && mc.exit_range_transfers@.len() == 0
        && mc.ret_edge_ranges@.len() == 0
        && mc.post_call_pub_range_ops@.len() == 0
        && mc.alt_exit_range_transfers@.len() == 0
        && mc.alt_ret_edge_ranges@.len() == 0
        && mc.alt_post_call_pub_range_ops@.len() == 0
}

pub open spec fn spec_eff_m3_untouched(
    m3_func_opt: Option<M3FuncCert<'_>>,
    bi: int,
) -> u64 {
    match m3_func_opt {
        Some(mf) => mf.blocks@[bi].entry_untouched_regions,
        None => 0u64,
    }
}

pub open spec fn spec_eff_m3_entry_prs(
    m3_func_opt: Option<M3FuncCert<'_>>,
    bi: int,
) -> Seq<PubMemRange> {
    match m3_func_opt {
        Some(mf) => mf.blocks@[bi].entry_pub_ranges@,
        None => Seq::empty(),
    }
}

pub open spec fn spec_eff_m3_func_entry_prs(
    m3_func_opt: Option<M3FuncCert<'_>>,
) -> Seq<PubMemRange> {
    match m3_func_opt {
        Some(mf) => mf.entry_pub_ranges@,
        None => Seq::empty(),
    }
}

pub open spec fn spec_eff_m3_func_exit_prs(
    m3_func_opt: Option<M3FuncCert<'_>>,
) -> Seq<PubMemRange> {
    match m3_func_opt {
        Some(mf) => mf.exit_pub_ranges@,
        None => Seq::empty(),
    }
}

pub open spec fn spec_eff_m3_func_alt_exit_prs(
    m3_func_opt: Option<M3FuncCert<'_>>,
) -> Seq<PubMemRange> {
    match m3_func_opt {
        Some(mf) => mf.alt_exit_pub_ranges@,
        None => Seq::empty(),
    }
}

pub open spec fn spec_eff_m3_func_alt_exit_untouched(
    m3_func_opt: Option<M3FuncCert<'_>>,
) -> u64 {
    match m3_func_opt {
        Some(mf) => mf.alt_exit_untouched_regions,
        None => 0u64,
    }
}

pub open spec fn spec_with_func_ymm(func: FuncCert<'_>, nodes: Seq<SymNode>, ymm_opt: Option<crate::symbolic::simd::SymYmmState>, env: PubEnv, rel: SpecRelState) -> SpecRelState {
    if func.uses_simd {
        match ymm_opt {
            Some(y) => SpecRelState {
                ymm: Some(crate::symbolic::simd::spec_instantiate_ymm(nodes, y.bytes@, env)),
                ..rel
            },
            None => rel,
        }
    } else {
        rel
    }
}

pub open spec fn spec_eff_m3_block_entry_rel(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    bi: int,
    env: PubEnv,
) -> SpecRelState {
    let base = match m3_func_opt {
        Some(mf) => spec_m3_block_entry_rel(func, block, mf.blocks@[bi], env),
        None => spec_block_entry_rel(func, block, env),
    };
    if func.uses_simd {
        SpecRelState {
            ymm: Some(crate::symbolic::simd::spec_instantiate_ymm(
                block.nodes@,
                func.block_entry_ymms@[bi].bytes@,
                env,
            )),
            ..base
        }
    } else {
        base
    }
}

pub open spec fn spec_eff_m3_func_entry_rel(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    env: PubEnv,
) -> SpecRelState {
    match m3_func_opt {
        Some(mf) => spec_m3_func_entry_rel(func, mf, env),
        None => spec_func_entry_rel(func, env),
    }
}

pub open spec fn spec_eff_m3_func_exit_rel_k(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    use_alt_exit: bool,
    env: PubEnv,
) -> SpecRelState {
    let base = spec_func_exit_rel_k(func, use_alt_exit, env);
    let prs = if use_alt_exit {
        spec_eff_m3_func_alt_exit_prs(m3_func_opt)
    } else {
        spec_eff_m3_func_exit_prs(m3_func_opt)
    };
    spec_with_pub_ranges(func.func_nodes@, func.regions@, prs, env, base)
}

pub open spec fn spec_eff_m3_block_opt_entry_rel(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_block_opt: Option<M3BlockCert<'_>>,
    env: PubEnv,
) -> SpecRelState {
    match m3_block_opt {
        Some(mb) => spec_m3_block_entry_rel(func, block, mb, env),
        None => spec_block_entry_rel(func, block, env),
    }
}

pub open spec fn spec_eff_m3_block_opt_of<'a>(
    m3_func_opt: Option<M3FuncCert<'a>>,
    bi: int,
) -> Option<M3BlockCert<'a>> {
    match m3_func_opt {
        Some(mf) => Some(mf.blocks@[bi]),
        None => None,
    }
}

pub open spec fn spec_eff_m3_func_wf(
    func: FuncCert<'_>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fi: int,
) -> bool {
    match m3_funcs_opt {
        Some(mfs) => spec_m3_func_wf(func, mfs[fi]),
        None => true,
    }
}

pub open spec fn spec_m3_opt_at<'a>(
    m3_funcs_opt: Option<Seq<M3FuncCert<'a>>>,
    fi: int,
) -> Option<M3FuncCert<'a>> {
    match m3_funcs_opt {
        Some(mfs) => Some(mfs[fi]),
        None => None,
    }
}

pub open spec fn spec_m3_func_opt_block_lt(
    m3_func_opt: Option<M3FuncCert<'_>>,
    bi: int,
) -> bool {
    match m3_func_opt {
        Some(mf) => bi < mf.blocks@.len(),
        None => true,
    }
}

pub open spec fn spec_m3_func_opt_has_b0(
    m3_func_opt: Option<M3FuncCert<'_>>,
) -> bool {
    match m3_func_opt {
        Some(mf) => mf.blocks@.len() >= 1,
        None => true,
    }
}

pub open spec fn spec_m3_func_opt_of_ref<'a>(
    m3_func: Option<&'a M3FuncCert<'a>>,
) -> Option<M3FuncCert<'a>> {
    match m3_func {
        Some(mf) => Some(*mf),
        None => None,
    }
}

pub open spec fn spec_m3_funcs_opt_of_ref<'a>(
    m3_funcs: Option<&'a [M3FuncCert<'a>]>,
) -> Option<Seq<M3FuncCert<'a>>> {
    match m3_funcs {
        Some(mfs) => Some(mfs@),
        None => None,
    }
}

pub open spec fn spec_m3_func_opt_wf(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
) -> bool {
    match m3_func_opt {
        Some(mf) => spec_m3_func_wf(func, mf),
        None => true,
    }
}

#[inline]
pub(crate) fn m3_func_or_empty<'a>(
    m3_func: Option<&'a M3FuncCert<'a>>,
) -> (mf: M3FuncCert<'a>)
    ensures
        m3_func.is_some() ==> mf == *m3_func.unwrap(),
        m3_func.is_none() ==> spec_is_empty_m3_func(mf),
        ({
            let opt = spec_m3_func_opt_of_ref(m3_func);
            mf.entry_pub_ranges@ == spec_eff_m3_func_entry_prs(opt)
                && mf.exit_pub_ranges@ == spec_eff_m3_func_exit_prs(opt)
                && mf.alt_exit_pub_ranges@ == spec_eff_m3_func_alt_exit_prs(opt)
                && mf.alt_exit_untouched_regions == spec_eff_m3_func_alt_exit_untouched(opt)
        }),
{
    match m3_func {
        Some(f) => *f,
        None => {
            let mf = M3FuncCert {
                entry_pub_ranges: &[],
                exit_pub_ranges: &[],
                alt_exit_pub_ranges: &[],
                alt_exit_untouched_regions: 0u64,
                blocks: &[],
            };
            proof {
                assert(spec_is_empty_m3_func(mf));
            }
            mf
        }
    }
}

#[inline]
pub(crate) fn m3_block_or_empty<'a>(
    m3_func: Option<&'a M3FuncCert<'a>>,
    bi: usize,
) -> (mb: M3BlockCert<'a>)
    requires
        spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), bi as int),
    ensures
        m3_func.is_some() ==> mb == m3_func.unwrap().blocks@[bi as int],
        m3_func.is_none() ==> spec_is_empty_m3_block(mb),
        mb.entry_pub_ranges@ == spec_eff_m3_entry_prs(spec_m3_func_opt_of_ref(m3_func), bi as int),
        mb.entry_untouched_regions == spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), bi as int),
{
    match m3_func {
        Some(f) => f.blocks[bi],
        None => {
            let mb = M3BlockCert {
                entry_pub_ranges: &[],
                inst_certs: &[],
                term_releases: &[],
                term_pub_range_load: None,
                term_pub_range_write: None,
                term_rep_strided_copy: None,
                term_pub_range_ops: &[],
                edge_ranges: &[],
                edge2_ranges: &[],
                call_cert: None,
                exit_ranges: &[],
                entry_untouched_regions: 0u64,
            };
            proof {
                assert(spec_is_empty_m3_block(mb));
            }
            mb
        }
    }
}

#[inline]
pub(crate) fn m3_call_or_empty<'a>(
    m3_cc: Option<&'a M3CallCert<'a>>,
) -> (mc: M3CallCert<'a>)
    ensures
        m3_cc.is_some() ==> mc == *m3_cc.unwrap(),
        m3_cc.is_none() ==> spec_is_empty_m3_call(mc),
{
    match m3_cc {
        Some(c) => *c,
        None => {
            let mc = M3CallCert {
                pre_releases: &[],
                region_pub_binds: &[],
                entry_range_binds: &[],
                exit_range_transfers: &[],
                ret_edge_ranges: &[],
                post_call_pub_range_ops: &[],
                alt_exit_range_transfers: &[],
                alt_ret_edge_ranges: &[],
                alt_post_call_pub_range_ops: &[],
            };
            proof {
                assert(spec_is_empty_m3_call(mc));
            }
            mc
        }
    }
}

pub open spec fn spec_m3_funcs_opt_len_eq(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
) -> bool {
    match m3_funcs_opt {
        Some(mfs) => mfs.len() == funcs.len(),
        None => true,
    }
}

pub proof fn lemma_with_pub_ranges_empty(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    env: PubEnv,
    rel: SpecRelState,
)
    ensures
        spec_with_pub_ranges(nodes, regions, Seq::empty(), env, rel) == rel,
{
    reveal(spec_addr_in_pub_ranges);
    let w = spec_with_pub_ranges(nodes, regions, Seq::empty(), env, rel);
    assert(w.mem =~= rel.mem);
    assert(w == rel);
}

pub open spec fn spec_eff_m3_func_wf_block_part(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_block: M3BlockCert<'_>,
    allow_releases: bool,
) -> bool {
    if allow_releases {
        m3_block.inst_certs@.len() == block.inst_hints@.len()
            && spec_pub_ranges_wf(m3_block.entry_pub_ranges@, func.regions@, block.entry_node_len as int)
            && spec_untouched_mask_wf(m3_block.entry_untouched_regions, func.regions@)
    } else {
        spec_is_empty_m3_block(m3_block)
    }
}

#[inline]
pub fn m3_func_opt_at<'a>(
    m3_funcs: Option<&'a [M3FuncCert<'a>]>,
    fi: usize,
) -> (mf: Option<&'a M3FuncCert<'a>>)
    requires
        m3_funcs.is_some() ==> fi < m3_funcs.unwrap()@.len(),
    ensures
        match (m3_funcs, mf) {
            (Some(mfs), Some(f)) => *f == mfs@[fi as int],
            (None, None) => true,
            _ => false,
        },
{
    match m3_funcs {
        Some(mfs) => Some(&mfs[fi]),
        None => None,
    }
}

/// Checks `bundle.irq_cert_idx` consistency across all functions in `bundle.funcs`.
pub open spec fn spec_irq_cert_idx_ok(bundle: CertBundle<'_>) -> bool {
    match bundle.irq_cert_idx {
        None => forall|fi: int| 0 <= fi < bundle.funcs@.len() ==>
            (#[trigger] bundle.funcs@[fi]).expected_irq_rip.is_none(),
        Some(ic_idx) =>
            (ic_idx as int) < bundle.funcs@.len()
            && bundle.funcs@[ic_idx as int].isr_frame_region.is_some()
            && (forall|fi: int| 0 <= fi < bundle.funcs@.len() ==> match (#[trigger] bundle.funcs@[fi]).expected_irq_rip {
                None => true,
                Some(h_rip) => h_rip == bundle.funcs@[ic_idx as int].entry_rip,
            }),
    }
}

pub(crate) fn check_irq_cert_idx_exec(bundle: &CertBundle<'_>) -> (ok: bool)
    ensures
        ok ==> spec_irq_cert_idx_ok(*bundle),
{
    match bundle.irq_cert_idx {
        None => {
            let mut qi: usize = 0;
            while qi < bundle.funcs.len()
                invariant
                    0 <= qi <= bundle.funcs@.len(),
                    forall|k: int| 0 <= k < qi ==> (#[trigger] bundle.funcs@[k]).expected_irq_rip.is_none(),
                decreases bundle.funcs@.len() - qi,
            {
                if bundle.funcs[qi].expected_irq_rip.is_some() {
                    return false;
                }
                qi += 1;
            }
            true
        }
        Some(ic_idx) => {
            let ic_u = ic_idx as usize;
            if ic_u >= bundle.funcs.len() || bundle.funcs[ic_u].isr_frame_region.is_none() {
                return false;
            }
            let isr_entry_rip = bundle.funcs[ic_u].entry_rip;
            let mut qi: usize = 0;
            while qi < bundle.funcs.len()
                invariant
                    0 <= qi <= bundle.funcs@.len(),
                    ic_u < bundle.funcs@.len(),
                    isr_entry_rip == bundle.funcs@[ic_u as int].entry_rip,
                    forall|k: int| 0 <= k < qi ==> match (#[trigger] bundle.funcs@[k]).expected_irq_rip {
                        None => true,
                        Some(h_rip) => h_rip == isr_entry_rip,
                    },
                decreases bundle.funcs@.len() - qi,
            {
                if let Some(h_rip) = bundle.funcs[qi].expected_irq_rip {
                    if h_rip != isr_entry_rip {
                        return false;
                    }
                }
                qi += 1;
            }
            true
        }
    }
}

// ============================================================================
// Relational State Instantiation Helpers for `FuncCert` and `BlockCert`
// ============================================================================

/// States that `pub_mem` matches the concrete `.rdata` section bytes at `[rdata_base, rdata_base + rdata.len())`.
pub open spec fn spec_pub_mem_matches_rdata(
    rdata_base: u64,
    rdata: Seq<u8>,
    pub_mem: Map<u64, u8>,
) -> bool {
    forall|k: int| 0 <= k < rdata.len() ==> pub_mem[(rdata_base + k) as u64] == #[trigger] rdata[k]
}

pub open spec fn spec_with_irq_rip(rel: SpecRelState, irq_rip: Option<u64>) -> SpecRelState {
    SpecRelState {
        irq_handler_rip: irq_rip,
        ..rel
    }
}

pub open spec fn spec_func_entry_rel(func: FuncCert<'_>, env: PubEnv) -> SpecRelState {
    let base = spec_with_irq_rip(
        spec_instantiate_rel(
            func.func_nodes@,
            func.regions@,
            func.entry_core.regs@,
            func.entry_core.flags,
            func.entry_core.rip,
            func.entry_overrides@,
            env,
        ),
        func.expected_irq_rip,
    );
    if func.uses_simd {
        SpecRelState {
            ymm: Some(crate::symbolic::simd::spec_instantiate_ymm(
                func.func_nodes@,
                func.block_entry_ymms@[0].bytes@,
                env,
            )),
            ..base
        }
    } else {
        base
    }
}

pub open spec fn spec_expected_irq_matches(func: FuncCert<'_>, s: SpecConcreteState) -> bool {
    match func.expected_irq_rip {
        None => true,
        Some(h) => s.irq_handler_rip == h,
    }
}

pub open spec fn spec_isr_frame_inv_holds(
    func: FuncCert<'_>,
    env: PubEnv,
    s: SpecConcreteState,
) -> bool {
    match func.isr_frame_region {
        None => true,
        Some(fr) =>
            (fr as int) < func.regions@.len()
            && ({
                let rbase = spec_region_base(func.func_nodes@, func.regions@[fr as int], env);
                (rbase as int) + 40 <= (u64::MAX as int) + 1
                && (spec_post_mem_word_concrete(s.mem, (rbase + 16) as u64, Width::W64) & 0x0600u64) == 0x0200u64
            }),
    }
}

pub open spec fn spec_func_exit_rel(func: FuncCert<'_>, env: PubEnv) -> SpecRelState {
    let base = spec_instantiate_rel(
        func.func_nodes@,
        func.regions@,
        func.exit_core.regs@,
        func.exit_core.flags,
        spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env),
        func.exit_overrides@,
        env,
    );
    spec_with_func_ymm(func, func.func_nodes@, func.exit_ymm, env, base)
}

pub open spec fn spec_func_exit_ok(func: FuncCert<'_>, use_alt: bool) -> bool {
    !use_alt || func.alt_exit.is_some()
}

pub open spec fn spec_func_exit_core(func: FuncCert<'_>, use_alt: bool) -> SymCoreState {
    if use_alt {
        match func.alt_exit {
            Some(alt) => alt.exit_core,
            None => func.exit_core,
        }
    } else {
        func.exit_core
    }
}

pub open spec fn spec_func_exit_overrides(func: FuncCert<'_>, use_alt: bool) -> Seq<TrackedMemByte> {
    if use_alt {
        match func.alt_exit {
            Some(alt) => alt.exit_overrides@,
            None => func.exit_overrides@,
        }
    } else {
        func.exit_overrides@
    }
}

pub open spec fn spec_func_exit_postconditions(func: FuncCert<'_>, use_alt: bool) -> Seq<Constraint> {
    if use_alt {
        match func.alt_exit {
            Some(alt) => alt.postconditions@,
            None => func.postconditions@,
        }
    } else {
        func.postconditions@
    }
}

pub open spec fn spec_func_exit_rel_k(func: FuncCert<'_>, use_alt: bool, env: PubEnv) -> SpecRelState {
    let base = spec_instantiate_rel(
        func.func_nodes@,
        func.regions@,
        spec_func_exit_core(func, use_alt).regs@,
        spec_func_exit_core(func, use_alt).flags,
        spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env),
        spec_func_exit_overrides(func, use_alt),
        env,
    );
    spec_with_func_ymm(func, func.func_nodes@, func.exit_ymm, env, base)
}

pub open spec fn spec_func_region_invs_hold(
    func: FuncCert<'_>,
    env: PubEnv,
    s: SpecConcreteState,
) -> bool {
    spec_region_invs_hold(func.func_nodes@, func.regions@, func.region_invs@, env, s)
}

pub open spec fn spec_block_entry_rel(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    env: PubEnv,
) -> SpecRelState {
    spec_instantiate_rel(
        block.nodes@,
        func.regions@,
        block.entry_core.regs@,
        block.entry_core.flags,
        block.entry_core.rip,
        block.entry_overrides@,
        env,
    )
}

pub open spec fn spec_env_agrees_func_prefix(
    num_func_vars: nat,
    env1: PubEnv,
    env2: PubEnv,
) -> bool {
    env1.vars.len() >= num_func_vars
        && env2.vars.len() >= num_func_vars
        && (forall|v: int| 0 <= v < num_func_vars ==> #[trigger] env1.vars[v] == env2.vars[v])
        && env1.pub_mem == env2.pub_mem
}

pub open spec fn spec_extend_vars_env(
    src_nodes: Seq<SymNode>,
    base_vars: nat,
    extra_var_subst: Seq<u16>,
    env_src: PubEnv,
) -> PubEnv {
    PubEnv {
        vars: env_src.vars.subrange(0, base_vars as int).add(
            Seq::new(extra_var_subst.len(), |k: int| spec_eval_node(src_nodes, extra_var_subst[k] as nat, env_src)),
        ),
        pub_mem: env_src.pub_mem,
        rw_pub_mem: env_src.rw_pub_mem,
    }
}

pub proof fn lemma_constraint_same_sym(
    nodes: Seq<SymNode>,
    c: Constraint,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_eval_constraint(nodes, c, env1) == spec_eval_constraint(nodes, c, env2),
{
    match c {
        Constraint::Eq { a, b }
        | Constraint::Ne { a, b }
        | Constraint::Ule { a, b }
        | Constraint::Ult { a, b }
        | Constraint::NoOverflowAdd { a, b }
        | Constraint::RegionValid { base: a, len: b } => {
            lemma_eval_node_same_sym(nodes, a as nat, env1, env2);
            lemma_eval_node_same_sym(nodes, b as nat, env1, env2);
        }
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            lemma_eval_node_same_sym(nodes, b1 as nat, env1, env2);
            lemma_eval_node_same_sym(nodes, l1 as nat, env1, env2);
            lemma_eval_node_same_sym(nodes, b2 as nat, env1, env2);
            lemma_eval_node_same_sym(nodes, l2 as nat, env1, env2);
        }
        Constraint::FlagEq { flag_node, .. } => {
            lemma_eval_node_same_sym(nodes, flag_node as nat, env1, env2);
        }
        Constraint::DivValid { lo, hi, div, .. } => {
            lemma_eval_node_same_sym(nodes, lo as nat, env1, env2);
            lemma_eval_node_same_sym(nodes, hi as nat, env1, env2);
            lemma_eval_node_same_sym(nodes, div as nat, env1, env2);
        }
    }
}

pub proof fn lemma_constraints_and_steps_same_sym(
    nodes: Seq<SymNode>,
    cs: Seq<Constraint>,
    steps: Seq<VerifiedStep>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_all_constraints_hold(nodes, cs, env1) == spec_all_constraints_hold(nodes, cs, env2),
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env1)
            == spec_steps_hold_prefix(nodes, steps, steps.len() as int, env2),
{
    assert forall|i: int| 0 <= i < cs.len() implies
        #[trigger] spec_eval_constraint(nodes, cs[i], env1) == spec_eval_constraint(nodes, cs[i], env2)
    by {
        lemma_constraint_same_sym(nodes, cs[i], env1, env2);
    };
    assert forall|i: int| 0 <= i < steps.len() implies
        #[trigger] spec_eval_constraint(nodes, steps[i].out, env1) == spec_eval_constraint(nodes, steps[i].out, env2)
    by {
        lemma_constraint_same_sym(nodes, steps[i].out, env1, env2);
    };
    if spec_all_constraints_hold(nodes, cs, env1) {
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] spec_eval_constraint(nodes, cs[i], env2) by {
            assert(spec_eval_constraint(nodes, cs[i], env1));
        };
    }
    if spec_all_constraints_hold(nodes, cs, env2) {
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] spec_eval_constraint(nodes, cs[i], env1) by {
            assert(spec_eval_constraint(nodes, cs[i], env2));
        };
    }
    if spec_steps_hold_prefix(nodes, steps, steps.len() as int, env1) {
        assert forall|i: int| 0 <= i < (steps.len() as int) implies #[trigger] spec_eval_constraint(nodes, steps[i].out, env2) by {
            assert(spec_eval_constraint(nodes, steps[i].out, env1));
        };
    }
    if spec_steps_hold_prefix(nodes, steps, steps.len() as int, env2) {
        assert forall|i: int| 0 <= i < (steps.len() as int) implies #[trigger] spec_eval_constraint(nodes, steps[i].out, env1) by {
            assert(spec_eval_constraint(nodes, steps[i].out, env2));
        };
    }
}

pub proof fn lemma_constraints_prefix_env_invariant(
    prefix: Seq<SymNode>,
    num_vars: nat,
    nodes1: Seq<SymNode>,
    nodes2: Seq<SymNode>,
    cs: Seq<Constraint>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_nodes_wf(prefix, num_vars as int),
        spec_constraints_wf(cs, prefix.len() as int),
        prefix.len() <= nodes1.len(),
        prefix.len() <= nodes2.len(),
        forall|i: int| 0 <= i < prefix.len() ==> #[trigger] nodes1[i] == prefix[i],
        forall|i: int| 0 <= i < prefix.len() ==> #[trigger] nodes2[i] == prefix[i],
        env1.vars.len() >= num_vars,
        env2.vars.len() >= num_vars,
        forall|v: int| 0 <= v < num_vars ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_all_constraints_hold(nodes1, cs, env1) == spec_all_constraints_hold(nodes2, cs, env2),
{
    assert forall|i: int| 0 <= i < cs.len() implies
        #[trigger] spec_eval_constraint(nodes1, cs[i], env1) == spec_eval_constraint(nodes2, cs[i], env2)
    by {
        let c = cs[i];
        assert(spec_constraint_wf(c, prefix.len() as int));
        match c {
            Constraint::Eq { a, b }
            | Constraint::Ne { a, b }
            | Constraint::Ule { a, b }
            | Constraint::Ult { a, b }
            | Constraint::NoOverflowAdd { a, b }
            | Constraint::RegionValid { base: a, len: b } => {
                lemma_eval_node_prefix(prefix, nodes1, a as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, a as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, a as nat, env1, env2);
                lemma_eval_node_prefix(prefix, nodes1, b as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, b as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, b as nat, env1, env2);
            }
            Constraint::Disjoint { b1, l1, b2, l2 } => {
                lemma_eval_node_prefix(prefix, nodes1, b1 as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, b1 as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, b1 as nat, env1, env2);
                lemma_eval_node_prefix(prefix, nodes1, l1 as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, l1 as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, l1 as nat, env1, env2);
                lemma_eval_node_prefix(prefix, nodes1, b2 as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, b2 as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, b2 as nat, env1, env2);
                lemma_eval_node_prefix(prefix, nodes1, l2 as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, l2 as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, l2 as nat, env1, env2);
            }
            Constraint::FlagEq { flag_node, .. } => {
                lemma_eval_node_prefix(prefix, nodes1, flag_node as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, flag_node as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, flag_node as nat, env1, env2);
            }
            Constraint::DivValid { lo, hi, div, .. } => {
                lemma_eval_node_prefix(prefix, nodes1, lo as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, lo as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, lo as nat, env1, env2);
                lemma_eval_node_prefix(prefix, nodes1, hi as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, hi as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, hi as nat, env1, env2);
                lemma_eval_node_prefix(prefix, nodes1, div as nat, env1);
                lemma_eval_node_prefix(prefix, nodes2, div as nat, env2);
                lemma_eval_node_env_prefix(prefix, num_vars, div as nat, env1, env2);
            }
        }
    };
    if spec_all_constraints_hold(nodes1, cs, env1) {
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] spec_eval_constraint(nodes2, cs[i], env2) by {
            assert(spec_eval_constraint(nodes1, cs[i], env1));
        };
    }
    if spec_all_constraints_hold(nodes2, cs, env2) {
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] spec_eval_constraint(nodes1, cs[i], env1) by {
            assert(spec_eval_constraint(nodes2, cs[i], env2));
        };
    }
}


// ============================================================================
// Function-Level Region Partition Validity Checker (`check_func_regions_valid`)
// ============================================================================

pub(crate) fn find_proven_constraint(steps: &[VerifiedStep], target: Constraint) -> (found: bool)
    ensures
        found ==> exists|i: int| 0 <= i < steps@.len() && (#[trigger] steps@[i]).out == target,
{
    let mut i: usize = 0;
    while i < steps.len()
        invariant
            0 <= i <= steps@.len(),
        decreases steps@.len() - i,
    {
        if constraint_eq_exec(steps[i].out, target) {
            proof {
                assert(steps@[i as int].out == target);
            }
            return true;
        }
        i += 1;
    }
    false
}

pub open spec fn spec_single_region_env_ok(
    nodes: Seq<SymNode>,
    reg: MemRegionSpec,
    ret_addr_node: u16,
    rdata_base: u64,
    rdata_len: nat,
    env: PubEnv,
) -> bool {
    let b = spec_region_base(nodes, reg, env);
    let l = spec_region_len(nodes, reg, env);
    (b as int) + (l as int) <= (u64::MAX as int) + 1
        && (match reg.kind {
            RegionKind::StackRetAddr { ret_node } =>
                l == 8u64 && ret_node == ret_addr_node,
            RegionKind::ImageRdata =>
                (rdata_base as int) <= (b as int)
                && ((b as int) - (rdata_base as int)) + (l as int) <= (rdata_len as int),
            _ => true,
        })
}

pub(crate) fn check_single_region_valid_from_preconds(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    reg: MemRegionSpec,
    ret_addr_node: u16,
    rdata_base: u64,
    rdata: &[u8],
    rdata_len: u64,
) -> (ok: bool)
    requires
        spec_region_wf(reg, nodes@.len() as int),
        rdata@.len() <= u64::MAX as int,
        rdata_len == rdata@.len() as u64,
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            ==> #[trigger] spec_single_region_env_ok(nodes@, reg, ret_addr_node, rdata_base, rdata@.len(), env),
{
    // Kind-specific structural checks:
    match reg.kind {
        RegionKind::StackRetAddr { ret_node } => {
            if ret_node != ret_addr_node || !sym_node_eq(nodes[reg.len_node as usize], SymNode::Const(8)) {
                return false;
            }
        }
        RegionKind::ImageRdata => {
            let (SymNode::Const(cb), SymNode::Const(cl)) =
                (nodes[reg.base_node as usize], nodes[reg.len_node as usize])
            else {
                return false;
            };
            if cb < rdata_base || cl > rdata_len || cb - rdata_base > rdata_len - cl {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    #[trigger] spec_single_region_env_ok(nodes@, reg, ret_addr_node, rdata_base, rdata@.len(), env)
                by {
                    lemma_eval_const_node(nodes@, reg.base_node as nat, cb, env);
                    lemma_eval_const_node(nodes@, reg.len_node as nat, cl, env);
                };
            }
            return true;
        }
        _ => {}
    }

    // Check `(b as int) + (l as int) <= u64::MAX + 1`:
    // Fast path 1: `len_node == Const(0)` (when not `StackRetAddr`).
    if let SymNode::Const(0) = nodes[reg.len_node as usize] {
        if !matches!(reg.kind, RegionKind::StackRetAddr { .. }) {
            proof {
                assert forall|env: PubEnv|
                    #[trigger] spec_single_region_env_ok(nodes@, reg, ret_addr_node, rdata_base, rdata@.len(), env)
                by {
                    lemma_eval_const_node(nodes@, reg.len_node as nat, 0u64, env);
                };
            }
            return true;
        }
    }
    if let SymNode::Const(cb) = nodes[reg.base_node as usize] {
        if let SymNode::Const(cl) = nodes[reg.len_node as usize] {
            if cl == 0 || cb <= u64::MAX - (cl - 1) {
                proof {
                    assert forall|env: PubEnv|
                        #[trigger] spec_single_region_env_ok(nodes@, reg, ret_addr_node, rdata_base, rdata@.len(), env)
                    by {
                        lemma_eval_const_node(nodes@, reg.base_node as nat, cb, env);
                        lemma_eval_const_node(nodes@, reg.len_node as nat, cl, env);
                    };
                }
                return true;
            }
        }
    }

    // General path: `Constraint::RegionValid { base: reg.base_node, len: reg.len_node }` proven in `steps`.
    if find_proven_constraint(steps, Constraint::RegionValid { base: reg.base_node, len: reg.len_node }) {
        proof {
            let si = choose|i: int| 0 <= i < steps@.len()
                && (#[trigger] steps@[i]).out == (Constraint::RegionValid { base: reg.base_node, len: reg.len_node });
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies #[trigger] spec_single_region_env_ok(nodes@, reg, ret_addr_node, rdata_base, rdata@.len(), env)
            by {
                assert(spec_eval_constraint(nodes@, steps@[si].out, env));
                if let RegionKind::StackRetAddr { .. } = reg.kind {
                    lemma_eval_const_node(nodes@, reg.len_node as nat, 8u64, env);
                }
            };
        }
        return true;
    }
    false
}

pub(crate) fn check_region_pair_disjoint_from_preconds(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    reg1: MemRegionSpec,
    reg2: MemRegionSpec,
) -> (ok: bool)
    requires
        spec_region_wf(reg1, nodes@.len() as int),
        spec_region_wf(reg2, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && !spec_regions_may_overlap(reg1.kind, reg2.kind)
            ==> #[trigger] spec_ranges_disjoint(
                spec_region_base(nodes@, reg1, env),
                spec_region_len(nodes@, reg1, env) as nat,
                spec_region_base(nodes@, reg2, env),
                spec_region_len(nodes@, reg2, env) as nat,
            ),
{
    if regions_may_overlap_exec(reg1.kind, reg2.kind) {
        return true;
    }
    if let SymNode::Const(0) = nodes[reg1.len_node as usize] {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && !spec_regions_may_overlap(reg1.kind, reg2.kind)
                implies #[trigger] spec_ranges_disjoint(
                    spec_region_base(nodes@, reg1, env),
                    spec_region_len(nodes@, reg1, env) as nat,
                    spec_region_base(nodes@, reg2, env),
                    spec_region_len(nodes@, reg2, env) as nat,
                )
            by {
                lemma_eval_const_node(nodes@, reg1.len_node as nat, 0u64, env);
            };
        }
        return true;
    }
    if let SymNode::Const(0) = nodes[reg2.len_node as usize] {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && !spec_regions_may_overlap(reg1.kind, reg2.kind)
                implies #[trigger] spec_ranges_disjoint(
                    spec_region_base(nodes@, reg1, env),
                    spec_region_len(nodes@, reg1, env) as nat,
                    spec_region_base(nodes@, reg2, env),
                    spec_region_len(nodes@, reg2, env) as nat,
                )
            by {
                lemma_eval_const_node(nodes@, reg2.len_node as nat, 0u64, env);
            };
        }
        return true;
    }
    if let (
        SymNode::Const(cb1),
        SymNode::Const(cl1),
        SymNode::Const(cb2),
        SymNode::Const(cl2),
    ) = (
        nodes[reg1.base_node as usize],
        nodes[reg1.len_node as usize],
        nodes[reg2.base_node as usize],
        nodes[reg2.len_node as usize],
    ) {
        if (cb1 as u128) + (cl1 as u128) <= (cb2 as u128)
            || (cb2 as u128) + (cl2 as u128) <= (cb1 as u128)
        {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && !spec_regions_may_overlap(reg1.kind, reg2.kind)
                    implies #[trigger] spec_ranges_disjoint(
                        spec_region_base(nodes@, reg1, env),
                        spec_region_len(nodes@, reg1, env) as nat,
                        spec_region_base(nodes@, reg2, env),
                        spec_region_len(nodes@, reg2, env) as nat,
                    )
                by {
                    lemma_eval_const_node(nodes@, reg1.base_node as nat, cb1, env);
                    lemma_eval_const_node(nodes@, reg1.len_node as nat, cl1, env);
                    lemma_eval_const_node(nodes@, reg2.base_node as nat, cb2, env);
                    lemma_eval_const_node(nodes@, reg2.len_node as nat, cl2, env);
                };
            }
            return true;
        }
    }

    let c12 = Constraint::Disjoint {
        b1: reg1.base_node,
        l1: reg1.len_node,
        b2: reg2.base_node,
        l2: reg2.len_node,
    };
    if find_proven_constraint(steps, c12) {
        proof {
            let si = choose|i: int| 0 <= i < steps@.len() && (#[trigger] steps@[i]).out == c12;
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && !spec_regions_may_overlap(reg1.kind, reg2.kind)
                implies #[trigger] spec_ranges_disjoint(
                    spec_region_base(nodes@, reg1, env),
                    spec_region_len(nodes@, reg1, env) as nat,
                    spec_region_base(nodes@, reg2, env),
                    spec_region_len(nodes@, reg2, env) as nat,
                )
            by {
                assert(spec_eval_constraint(nodes@, steps@[si].out, env));
            };
        }
        return true;
    }

    let c21 = Constraint::Disjoint {
        b1: reg2.base_node,
        l1: reg2.len_node,
        b2: reg1.base_node,
        l2: reg1.len_node,
    };
    if find_proven_constraint(steps, c21) {
        proof {
            let si = choose|i: int| 0 <= i < steps@.len() && (#[trigger] steps@[i]).out == c21;
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && !spec_regions_may_overlap(reg1.kind, reg2.kind)
                implies #[trigger] spec_ranges_disjoint(
                    spec_region_base(nodes@, reg1, env),
                    spec_region_len(nodes@, reg1, env) as nat,
                    spec_region_base(nodes@, reg2, env),
                    spec_region_len(nodes@, reg2, env) as nat,
                )
            by {
                assert(spec_eval_constraint(nodes@, steps@[si].out, env));
            };
        }
        return true;
    }
    false
}

pub fn check_nodes_prefix_wf(nodes: &[SymNode], prefix_len: usize, num_vars: u16) -> (ok: bool)
    ensures
        ok == (prefix_len <= nodes@.len() && spec_nodes_wf(nodes@.subrange(0, prefix_len as int), num_vars as int)),
{
    if prefix_len > nodes.len() || prefix_len > 65535 {
        return false;
    }
    let mut i: usize = 0;
    while i < prefix_len
        invariant
            0 <= i <= prefix_len,
            prefix_len <= nodes@.len(),
            prefix_len <= 65535,
            forall|j: int| 0 <= j < i ==>
                #[trigger] spec_node_wf(nodes@.subrange(0, prefix_len as int)[j], j, num_vars as int),
        decreases prefix_len - i,
    {
        if !check_node_wf(nodes[i], i, num_vars) {
            proof {
                assert(nodes@.subrange(0, prefix_len as int)[i as int] == nodes@[i as int]);
                assert(!spec_node_wf(nodes@.subrange(0, prefix_len as int)[i as int], i as int, num_vars as int));
            }
            return false;
        }
        proof {
            assert(nodes@.subrange(0, prefix_len as int)[i as int] == nodes@[i as int]);
        }
        i += 1;
    }
    true
}

pub fn check_constraints_prefix_wf(cs: &[Constraint], prefix_len: usize, num_nodes: usize) -> (ok: bool)
    ensures
        ok == (prefix_len <= cs@.len() && spec_constraints_wf(cs@.subrange(0, prefix_len as int), num_nodes as int)),
{
    if prefix_len > cs.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < prefix_len
        invariant
            0 <= i <= prefix_len,
            prefix_len <= cs@.len(),
            forall|j: int| 0 <= j < i ==>
                #[trigger] spec_constraint_wf(cs@.subrange(0, prefix_len as int)[j], num_nodes as int),
        decreases prefix_len - i,
    {
        if !check_constraint_wf(cs[i], num_nodes) {
            proof {
                assert(cs@.subrange(0, prefix_len as int)[i as int] == cs@[i as int]);
                assert(!spec_constraint_wf(cs@.subrange(0, prefix_len as int)[i as int], num_nodes as int));
            }
            return false;
        }
        proof {
            assert(cs@.subrange(0, prefix_len as int)[i as int] == cs@[i as int]);
        }
        i += 1;
    }
    true
}

pub fn check_mapped_constraints_prefix_proven(
    dst_cs: &[Constraint],
    cs_count: usize,
    dst_len: usize,
    node_map: &[u16],
    src_steps: &[VerifiedStep],
    proof_indices: &[u16],
) -> (ok: bool)
    requires
        dst_len <= node_map@.len(),
    ensures
        ok ==> (
            cs_count <= dst_cs@.len()
            && proof_indices@.len() == cs_count
            && spec_constraints_wf(dst_cs@.subrange(0, cs_count as int), dst_len as int)
            && (forall|i: int| 0 <= i < (cs_count as int) ==> {
                let pidx = #[trigger] proof_indices@[i] as int;
                0 <= pidx < src_steps@.len()
                    && src_steps@[pidx].out == spec_map_constraint(dst_cs@[i], node_map@.subrange(0, dst_len as int))
            })
        ),
{
    if cs_count > dst_cs.len() || proof_indices.len() != cs_count {
        return false;
    }
    let mut i: usize = 0;
    while i < cs_count
        invariant
            0 <= i <= cs_count,
            cs_count <= dst_cs@.len(),
            proof_indices@.len() == cs_count,
            dst_len <= node_map@.len(),
            forall|j: int| 0 <= j < i ==>
                #[trigger] spec_constraint_wf(dst_cs@.subrange(0, cs_count as int)[j], dst_len as int),
            forall|j: int| 0 <= j < i ==> {
                let pidx = #[trigger] proof_indices@[j] as int;
                0 <= pidx < src_steps@.len()
                    && src_steps@[pidx].out == spec_map_constraint(dst_cs@[j], node_map@.subrange(0, dst_len as int))
            },
        decreases cs_count - i,
    {
        let c = dst_cs[i];
        if !check_constraint_wf(c, dst_len) {
            return false;
        }
        let pidx = proof_indices[i] as usize;
        if pidx >= src_steps.len() {
            return false;
        }
        let mc = map_constraint_exec(c, node_map);
        if !constraint_eq_exec(src_steps[pidx].out, mc) {
            return false;
        }
        proof {
            assert(dst_cs@.subrange(0, cs_count as int)[i as int] == c);
            assert(spec_map_constraint(c, node_map@) == spec_map_constraint(c, node_map@.subrange(0, dst_len as int)));
        }
        i += 1;
    }
    true
}

pub proof fn lemma_overrides_wf_monotone(ovs: Seq<TrackedMemByte>, nr: int, n1: int, n2: int)
    requires
        spec_overrides_wf(ovs, nr, n1),
        n1 <= n2,
    ensures
        spec_overrides_wf(ovs, nr, n2),
{
    assert forall|i: int| 0 <= i < ovs.len() implies #[trigger] spec_override_wf(ovs[i], nr, n2) by {
        assert(spec_override_wf(ovs[i], nr, n1));
    };
}

/// Checks that `func.regions` and `func.region_invs` are well-formed and proven valid/pairwise-disjoint from `func.preconditions`.
pub fn check_func_regions_valid(
    func: &FuncCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
) -> (ok: bool)
    requires
        (func.entry_func_node_len as usize) <= func.func_nodes.len(),
        spec_nodes_wf(func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.num_func_vars as int),
        spec_nodes_wf(func.func_nodes@, func.num_exit_vars as int),
        (func.ret_addr_node as usize) < (func.entry_func_node_len as usize),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        ok ==> (
            spec_regions_wf(func.regions@, func.entry_func_node_len as int)
            && spec_regions_wf(func.regions@, func.func_nodes@.len() as int)
            && spec_constraints_wf(func.preconditions@, func.entry_func_node_len as int)
            && spec_constraints_wf(func.preconditions@, func.func_nodes@.len() as int)
            && spec_region_invs_wf(func.region_invs@, func.regions@, func.func_nodes@, func.precond_steps@)
            && spec_region_invs_wf(
                func.region_invs@,
                func.regions@,
                func.func_nodes@.subrange(0, func.entry_func_node_len as int),
                func.precond_steps@,
            )
            && (forall|env: PubEnv|
                spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                ==> #[trigger] spec_steps_hold_prefix(
                    func.func_nodes@,
                    func.precond_steps@,
                    func.precond_steps@.len() as int,
                    env,
                ))
            && (forall|r: int| 0 <= r < func.regions@.len() ==> match (#[trigger] func.regions@[r]).kind {
                RegionKind::StackRetAddr { ret_node } => ret_node == func.ret_addr_node,
                _ => true,
            })
            && (forall|env: PubEnv|
                spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                ==> #[trigger] spec_regions_env_valid(
                    func.func_nodes@,
                    func.regions@,
                    rdata_base,
                    rdata@,
                    env,
                ))
        ),
{
    let efn_len = func.entry_func_node_len as usize;
    if rdata.len() > (u32::MAX as usize) {
        return false;
    }
    if !check_regions_wf(func.regions, efn_len) {
        return false;
    }
    if !check_constraints_wf(func.preconditions, efn_len) {
        return false;
    }
    if !check_proof_steps(func.func_nodes, func.num_exit_vars, func.preconditions, func.precond_steps) {
        return false;
    }
    if !check_region_invs_wf(func.region_invs, func.regions, func.func_nodes, func.precond_steps) {
        return false;
    }
    let mut ii: usize = 0;
    while ii < func.region_invs.len()
        invariant
            0 <= ii <= func.region_invs@.len(),
            efn_len == func.entry_func_node_len as usize,
            efn_len <= func.func_nodes@.len(),
            spec_region_invs_wf(func.region_invs@, func.regions@, func.func_nodes@, func.precond_steps@),
            forall|k: int| 0 <= k < ii ==>
                #[trigger] spec_region_inv_wf(
                    func.region_invs@[k],
                    func.regions@,
                    func.func_nodes@.subrange(0, efn_len as int),
                    func.precond_steps@,
                ),
        decreases func.region_invs@.len() - ii,
    {
        let inv = func.region_invs[ii];
        proof {
            assert(spec_region_inv_wf(func.region_invs@[ii as int], func.regions@, func.func_nodes@, func.precond_steps@));
        }
        if let RegionValInvKind::PtrInRegion { min_rem_const_node, .. } = inv.kind {
            if (min_rem_const_node as usize) >= efn_len {
                return false;
            }
            proof {
                assert(func.func_nodes@.subrange(0, efn_len as int)[min_rem_const_node as int]
                    == func.func_nodes@[min_rem_const_node as int]);
            }
        }
        ii += 1;
    }

    proof {
        lemma_regions_wf_monotone(func.regions@, efn_len as int, func.func_nodes@.len() as int);
    }
    let rdata_len = rdata.len() as u64;
    let nr = func.regions.len();

    let mut r: usize = 0;
    while r < nr
        invariant
            0 <= r <= nr,
            nr == func.regions@.len(),
            spec_regions_wf(func.regions@, func.func_nodes@.len() as int),
            rdata@.len() <= u64::MAX as int,
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            rdata_len == rdata@.len() as u64,
            forall|j: int| 0 <= j < r ==> match (#[trigger] func.regions@[j]).kind {
                RegionKind::StackRetAddr { ret_node } => ret_node == func.ret_addr_node,
                _ => true,
            },
            forall|j: int, env: PubEnv|
                0 <= j < r
                    && spec_steps_hold_prefix(func.func_nodes@, func.precond_steps@, func.precond_steps@.len() as int, env)
                ==> #[trigger] spec_single_region_env_ok(
                    func.func_nodes@,
                    func.regions@[j],
                    func.ret_addr_node,
                    rdata_base,
                    rdata@.len(),
                    env,
                ),
        decreases nr - r,
    {
        let reg = func.regions[r];
        proof {
            assert(spec_region_wf(func.regions@[r as int], func.func_nodes@.len() as int));
        }
        if let RegionKind::StackRetAddr { ret_node } = reg.kind {
            if ret_node != func.ret_addr_node {
                return false;
            }
        }
        if !check_single_region_valid_from_preconds(
            func.func_nodes,
            func.precond_steps,
            reg,
            func.ret_addr_node,
            rdata_base,
            rdata,
            rdata_len,
        ) {
            return false;
        }
        r += 1;
    }

    let mut r1: usize = 0;
    while r1 < nr
        invariant
            0 <= r1 <= nr,
            nr == func.regions@.len(),
            spec_regions_wf(func.regions@, func.func_nodes@.len() as int),
            forall|i: int, j: int, env: PubEnv|
                0 <= i < r1 && 0 <= j < nr && i != j
                    && spec_steps_hold_prefix(func.func_nodes@, func.precond_steps@, func.precond_steps@.len() as int, env)
                    && !spec_regions_may_overlap((#[trigger] func.regions@[i]).kind, (#[trigger] func.regions@[j]).kind)
                ==> #[trigger] spec_ranges_disjoint(
                    spec_region_base(func.func_nodes@, func.regions@[i], env),
                    spec_region_len(func.func_nodes@, func.regions@[i], env) as nat,
                    spec_region_base(func.func_nodes@, func.regions@[j], env),
                    spec_region_len(func.func_nodes@, func.regions@[j], env) as nat,
                ),
        decreases nr - r1,
    {
        let mut r2: usize = 0;
        while r2 < nr
            invariant
                0 <= r1 < nr,
                0 <= r2 <= nr,
                nr == func.regions@.len(),
                spec_regions_wf(func.regions@, func.func_nodes@.len() as int),
                forall|j: int, env: PubEnv|
                    0 <= j < r2 && (r1 as int) != j
                        && spec_steps_hold_prefix(func.func_nodes@, func.precond_steps@, func.precond_steps@.len() as int, env)
                        && !spec_regions_may_overlap((#[trigger] func.regions@[r1 as int]).kind, (#[trigger] func.regions@[j]).kind)
                    ==> #[trigger] spec_ranges_disjoint(
                        spec_region_base(func.func_nodes@, func.regions@[r1 as int], env),
                        spec_region_len(func.func_nodes@, func.regions@[r1 as int], env) as nat,
                        spec_region_base(func.func_nodes@, func.regions@[j], env),
                        spec_region_len(func.func_nodes@, func.regions@[j], env) as nat,
                    ),
            decreases nr - r2,
        {
            if r1 != r2 {
                proof {
                    assert(spec_region_wf(func.regions@[r1 as int], func.func_nodes@.len() as int));
                    assert(spec_region_wf(func.regions@[r2 as int], func.func_nodes@.len() as int));
                }
                if !check_region_pair_disjoint_from_preconds(
                    func.func_nodes,
                    func.precond_steps,
                    func.regions[r1],
                    func.regions[r2],
                ) {
                    return false;
                }
            }
            r2 += 1;
        }
        r1 += 1;
    }

    proof {
        assert forall|env: PubEnv|
            spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
            implies #[trigger] spec_regions_env_valid(
                func.func_nodes@,
                func.regions@,
                rdata_base,
                rdata@,
                env,
            )
        by {
            assert(spec_steps_hold_prefix(
                func.func_nodes@,
                func.precond_steps@,
                func.precond_steps@.len() as int,
                env,
            ));
            assert forall|j: int| 0 <= j < func.regions@.len() implies ({
                let reg = #[trigger] func.regions@[j];
                let b = spec_region_base(func.func_nodes@, reg, env);
                let l = spec_region_len(func.func_nodes@, reg, env);
                (b as int) + (l as int) <= (u64::MAX as int) + 1
                    && (match reg.kind {
                        RegionKind::StackRetAddr { .. } => l == 8u64,
                        RegionKind::ImageRdata =>
                            (rdata_base as int) <= (b as int)
                            && ((b as int) - (rdata_base as int)) + (l as int) <= (rdata@.len() as int)
                            && (forall|k: int| 0 <= k < rdata@.len() ==>
                                env.pub_mem[(rdata_base + k) as u64] == #[trigger] rdata@[k]),
                        _ => true,
                    })
            }) by {
                assert(spec_single_region_env_ok(
                    func.func_nodes@,
                    func.regions@[j],
                    func.ret_addr_node,
                    rdata_base,
                    rdata@.len(),
                    env,
                ));
                if let RegionKind::ImageRdata = func.regions@[j].kind {
                    assert forall|k: int| 0 <= k < rdata@.len() implies
                        env.pub_mem[(rdata_base + k) as u64] == #[trigger] rdata@[k]
                    by {};
                }
            };
        };
    }
    true
}


pub open spec fn spec_fresh_var_decl_step(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    fi: nat,
    ac: nat,
) -> Option<nat> {
    let fv = (b.num_entry_vars as int) + (fi as int);
    match b.fresh_vars@[fi as int] {
        FreshVarDecl::Unconstrained => if ac <= b.assumptions@.len() { Some(ac) } else { None },
        FreshVarDecl::RegionInv {
            inv_idx,
            var_node,
            lo_const_node,
            hi_const_node,
            ptr_off_node,
            ptr_end_node,
        } => {
            if (inv_idx as nat) >= func.region_invs@.len()
                || (var_node as nat) >= b.nodes@.len()
                || fv > 65534
                || b.nodes@[var_node as int] != SymNode::Var(fv as u16)
            {
                None
            } else {
                let inv = func.region_invs@[inv_idx as int];
                match inv.kind {
                    RegionValInvKind::WordRange { lo, hi, .. } => {
                        if (lo_const_node as nat) < b.nodes@.len()
                            && (hi_const_node as nat) < b.nodes@.len()
                            && b.nodes@[lo_const_node as int] == SymNode::Const(lo)
                            && b.nodes@[hi_const_node as int] == SymNode::Const(hi)
                            && ac + 2 <= b.assumptions@.len()
                            && b.assumptions@[ac as int] == (Constraint::Ule { a: lo_const_node, b: var_node })
                            && b.assumptions@[(ac + 1) as int] == (Constraint::Ule { a: var_node, b: hi_const_node })
                        {
                            Some(ac + 2)
                        } else {
                            None
                        }
                    }
                    RegionValInvKind::PtrInRegion {
                        target_region,
                        min_rem_const_node,
                        ..
                    } => {
                        if (target_region as nat) >= func.regions@.len() {
                            None
                        } else {
                            let treg = func.regions@[target_region as int];
                            if (ptr_off_node as nat) < b.nodes@.len()
                                && (ptr_end_node as nat) < b.nodes@.len()
                                && b.nodes@[ptr_off_node as int] == (SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: var_node,
                                    b: treg.base_node,
                                    cf_in: AbsFlagPub::Const(false),
                                })
                                && b.nodes@[ptr_end_node as int] == (SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: ptr_off_node,
                                    b: min_rem_const_node,
                                    cf_in: AbsFlagPub::Const(false),
                                })
                                && ac + 3 <= b.assumptions@.len()
                                && b.assumptions@[ac as int] == (Constraint::Ule { a: treg.base_node, b: var_node })
                                && b.assumptions@[(ac + 1) as int] == (Constraint::NoOverflowAdd { a: ptr_off_node, b: min_rem_const_node })
                                && b.assumptions@[(ac + 2) as int] == (Constraint::Ule { a: ptr_end_node, b: treg.len_node })
                            {
                                Some(ac + 3)
                            } else {
                                None
                            }
                        }
                    }
                }
            }
        }
    }
}

pub open spec fn spec_fresh_vars_assumptions_ok(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    fi: nat,
    ac: nat,
) -> bool
    decreases b.fresh_vars@.len() - fi,
{
    if fi >= b.fresh_vars@.len() {
        ac == b.assumptions@.len()
    } else {
        match spec_fresh_var_decl_step(func, b, fi, ac) {
            None => false,
            Some(next_ac) => spec_fresh_vars_assumptions_ok(func, b, fi + 1, next_ac),
        }
    }
}

pub fn check_fresh_var_decl_step_exec(
    func: &FuncCert<'_>,
    b: &BlockCert<'_>,
    fi: usize,
    ac: usize,
) -> (res: Option<usize>)
    requires
        fi < b.fresh_vars.len(),
        (b.num_entry_vars as usize) + b.fresh_vars.len() <= 65534,
        ac <= b.assumptions.len(),
    ensures
        match (res, spec_fresh_var_decl_step(*func, *b, fi as nat, ac as nat)) {
            (None, None) => true,
            (Some(na), Some(sna)) => (na as nat) == sna && na <= b.assumptions@.len(),
            _ => false,
        },
{
    let fv = b.num_entry_vars + (fi as u16);
    match b.fresh_vars[fi] {
        FreshVarDecl::Unconstrained => Some(ac),
        FreshVarDecl::RegionInv {
            inv_idx,
            var_node,
            lo_const_node,
            hi_const_node,
            ptr_off_node,
            ptr_end_node,
        } => {
            if (inv_idx as usize) >= func.region_invs.len()
                || (var_node as usize) >= b.nodes.len()
                || !sym_node_eq(b.nodes[var_node as usize], SymNode::Var(fv))
            {
                return None;
            }
            let inv = func.region_invs[inv_idx as usize];
            match inv.kind {
                RegionValInvKind::WordRange { lo, hi, .. } => {
                    if (lo_const_node as usize) >= b.nodes.len()
                        || (hi_const_node as usize) >= b.nodes.len()
                        || !sym_node_eq(b.nodes[lo_const_node as usize], SymNode::Const(lo))
                        || !sym_node_eq(b.nodes[hi_const_node as usize], SymNode::Const(hi))
                        || b.assumptions.len() - ac < 2
                        || !constraint_eq_exec(b.assumptions[ac], Constraint::Ule { a: lo_const_node, b: var_node })
                        || !constraint_eq_exec(b.assumptions[ac + 1], Constraint::Ule { a: var_node, b: hi_const_node })
                    {
                        None
                    } else {
                        Some(ac + 2)
                    }
                }
                RegionValInvKind::PtrInRegion {
                    target_region,
                    min_rem_const_node,
                    ..
                } => {
                    if (target_region as usize) >= func.regions.len() {
                        return None;
                    }
                    let treg = func.regions[target_region as usize];
                    if (ptr_off_node as usize) >= b.nodes.len()
                        || (ptr_end_node as usize) >= b.nodes.len()
                        || !sym_node_eq(
                            b.nodes[ptr_off_node as usize],
                            SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: var_node,
                                b: treg.base_node,
                                cf_in: AbsFlagPub::Const(false),
                            },
                        )
                        || !sym_node_eq(
                            b.nodes[ptr_end_node as usize],
                            SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: ptr_off_node,
                                b: min_rem_const_node,
                                cf_in: AbsFlagPub::Const(false),
                            },
                        )
                        || b.assumptions.len() - ac < 3
                        || !constraint_eq_exec(b.assumptions[ac], Constraint::Ule { a: treg.base_node, b: var_node })
                        || !constraint_eq_exec(
                            b.assumptions[ac + 1],
                            Constraint::NoOverflowAdd { a: ptr_off_node, b: min_rem_const_node },
                        )
                        || !constraint_eq_exec(b.assumptions[ac + 2], Constraint::Ule { a: ptr_end_node, b: treg.len_node })
                    {
                        None
                    } else {
                        Some(ac + 3)
                    }
                }
            }
        }
    }
}

pub fn check_fresh_vars_assumptions_exec(func: &FuncCert<'_>, b: &BlockCert<'_>) -> (ok: bool)
    requires
        (b.num_entry_vars as usize) + b.fresh_vars.len() <= 65534,
        (b.num_entry_assumptions as usize) <= b.assumptions.len(),
    ensures
        ok == spec_fresh_vars_assumptions_ok(*func, *b, 0, b.num_entry_assumptions as nat),
{
    let mut fi: usize = 0;
    let mut ac: usize = b.num_entry_assumptions as usize;
    while fi < b.fresh_vars.len()
        invariant
            0 <= fi <= b.fresh_vars@.len(),
            ac <= b.assumptions@.len(),
            (b.num_entry_vars as usize) + b.fresh_vars@.len() <= 65534,
            spec_fresh_vars_assumptions_ok(*func, *b, 0, b.num_entry_assumptions as nat)
                == spec_fresh_vars_assumptions_ok(*func, *b, fi as nat, ac as nat),
        decreases b.fresh_vars@.len() - fi,
    {
        match check_fresh_var_decl_step_exec(func, b, fi, ac) {
            None => return false,
            Some(next_ac) => {
                ac = next_ac;
                fi += 1;
            }
        }
    }
    ac == b.assumptions.len()
}

pub open spec fn spec_block_header_wf(func: FuncCert<'_>, b: BlockCert<'_>) -> bool {
    b.num_entry_vars >= func.num_func_vars
        && (b.num_vars as int) == (b.num_entry_vars as int) + b.fresh_vars@.len()
        && (b.num_vars as int) <= 65534
        && b.nodes@.len() <= MAX_BLOCK_NODES
        && (func.entry_func_node_len as nat) <= func.func_nodes@.len()
        && (func.entry_func_node_len as nat) <= (b.entry_node_len as nat)
        && (b.entry_node_len as nat) <= b.nodes@.len()
        && spec_nodes_wf(b.nodes@.subrange(0, b.entry_node_len as int), b.num_entry_vars as int)
        && spec_nodes_wf(b.nodes@, b.num_vars as int)
        && (forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==>
            #[trigger] b.nodes@[i] == func.func_nodes@[i])
        && (b.num_entry_assumptions as nat) <= b.assumptions@.len()
        && spec_constraints_wf(b.assumptions@.subrange(0, b.num_entry_assumptions as int), b.entry_node_len as int)
        && spec_constraints_wf(b.assumptions@, b.nodes@.len() as int)
        && spec_fresh_vars_assumptions_ok(func, b, 0, b.num_entry_assumptions as nat)
        && spec_abs_regs_wf(b.entry_core.regs@, b.entry_node_len as int)
        && spec_sym_flags_wf(b.entry_core.flags, b.entry_node_len as int)
        && spec_overrides_wf(b.entry_overrides@, func.regions@.len() as int, b.entry_node_len as int)
        && spec_overrides_default_compat(func.regions@, b.entry_overrides@)
}

pub open spec fn spec_canonical_fresh_var_val(
    func: FuncCert<'_>,
    env: PubEnv,
    decl: FreshVarDecl,
) -> u64 {
    match decl {
        FreshVarDecl::Unconstrained => 0u64,
        FreshVarDecl::RegionInv { inv_idx, .. } => {
            if (inv_idx as nat) < func.region_invs@.len() {
                match func.region_invs@[inv_idx as int].kind {
                    RegionValInvKind::WordRange { lo, .. } => lo,
                    RegionValInvKind::PtrInRegion { target_region, .. } => {
                        if (target_region as nat) < func.regions@.len() {
                            spec_region_base(func.func_nodes@, func.regions@[target_region as int], env)
                        } else {
                            0u64
                        }
                    }
                }
            } else {
                0u64
            }
        }
    }
}

pub open spec fn spec_canonical_block_env(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    env_in: PubEnv,
) -> PubEnv {
    PubEnv {
        vars: env_in.vars.subrange(0, b.num_entry_vars as int).add(
            Seq::new(b.fresh_vars@.len(), |fi: int| spec_canonical_fresh_var_val(func, env_in, b.fresh_vars@[fi])),
        ),
        pub_mem: env_in.pub_mem,
        rw_pub_mem: env_in.rw_pub_mem,
    }
}

pub(crate) proof fn lemma_fresh_var_decl_step_holds(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    fi: nat,
    ac: nat,
    env: PubEnv,
)
    requires
        (func.entry_func_node_len as nat) <= func.func_nodes@.len(),
        spec_nodes_wf(func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.num_func_vars as int),
        spec_regions_wf(func.regions@, func.entry_func_node_len as int),
        spec_region_invs_wf(
            func.region_invs@,
            func.regions@,
            func.func_nodes@.subrange(0, func.entry_func_node_len as int),
            func.precond_steps@,
        ),
        spec_block_header_wf(func, b),
        fi < b.fresh_vars@.len(),
        spec_fresh_var_decl_step(func, b, fi, ac).is_some(),
        env.vars.len() == (b.num_vars as nat),
        spec_steps_hold_prefix(func.func_nodes@, func.precond_steps@, func.precond_steps@.len() as int, env),
        ({
            let fv = (b.num_entry_vars as int) + (fi as int);
            match b.fresh_vars@[fi as int] {
                FreshVarDecl::Unconstrained => true,
                FreshVarDecl::RegionInv { inv_idx, .. } =>
                    spec_inv_value_ok(
                        b.nodes@,
                        func.regions@,
                        func.region_invs@[inv_idx as int],
                        env,
                        env.vars[fv],
                    ),
            }
        }),
    ensures
        ({
            let next_ac = spec_fresh_var_decl_step(func, b, fi, ac).unwrap();
            ac <= next_ac
                && next_ac <= b.assumptions@.len()
                && (forall|k: int| (ac as int) <= k < (next_ac as int) ==>
                    #[trigger] spec_eval_constraint(b.nodes@, b.assumptions@[k], env))
        }),
{
    let fv = (b.num_entry_vars as int) + (fi as int);
    match b.fresh_vars@[fi as int] {
        FreshVarDecl::Unconstrained => {}
        FreshVarDecl::RegionInv {
            inv_idx,
            var_node,
            lo_const_node,
            hi_const_node,
            ptr_off_node,
            ptr_end_node,
        } => {
            let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
            let inv = func.region_invs@[inv_idx as int];
            assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
            reveal(spec_eval_node);
            assert(spec_eval_node(b.nodes@, var_node as nat, env) == env.vars[fv]);
            match inv.kind {
                RegionValInvKind::WordRange { lo, hi, .. } => {
                    lemma_eval_const_node(b.nodes@, lo_const_node as nat, lo, env);
                    lemma_eval_const_node(b.nodes@, hi_const_node as nat, hi, env);
                    assert forall|k: int| (ac as int) <= k < ((ac + 2) as int) implies
                        #[trigger] spec_eval_constraint(b.nodes@, b.assumptions@[k], env)
                    by {
                        assert(k == (ac as int) || k == ((ac + 1) as int));
                    };
                }
                RegionValInvKind::PtrInRegion {
                    target_region,
                    min_rem_len,
                    min_rem_const_node,
                    target_len_bound_step,
                } => {
                    let treg = func.regions@[target_region as int];
                    assert(spec_region_wf(treg, entry_fn.len() as int));
                    assert(b.nodes@[min_rem_const_node as int] == entry_fn[min_rem_const_node as int]);
                    assert(func.func_nodes@[min_rem_const_node as int] == entry_fn[min_rem_const_node as int]);
                    assert(entry_fn[min_rem_const_node as int] == SymNode::Const(min_rem_len));
                    lemma_eval_const_node(b.nodes@, min_rem_const_node as nat, min_rem_len, env);
                    let tbase = spec_region_base(b.nodes@, treg, env);
                    let tlen = spec_region_len(b.nodes@, treg, env);
                    lemma_eval_node_prefix(entry_fn, b.nodes@, treg.len_node as nat, env);
                    lemma_eval_node_prefix(entry_fn, func.func_nodes@, treg.len_node as nat, env);
                    assert(spec_eval_constraint(func.func_nodes@, func.precond_steps@[target_len_bound_step as int].out, env));
                    lemma_eval_const_node(func.func_nodes@, min_rem_const_node as nat, min_rem_len, env);
                    assert(min_rem_len <= tlen);
                    let v = env.vars[fv];
                    assert(tbase <= v);
                    assert((v as int) + (min_rem_len as int) <= (tbase as int) + (tlen as int));
                    lemma_eval_alu_val_node(
                        b.nodes@, b.num_vars as int, ptr_off_node as nat,
                        AluOp::Sub, Width::W64, var_node, treg.base_node, false, env,
                    );
                    lemma_alu_w64_val_props(v, tbase);
                    assert(v.wrapping_sub(tbase) == sub(v, tbase)) by (bit_vector)
                        requires tbase <= v;
                    let poff = spec_eval_node(b.nodes@, ptr_off_node as nat, env);
                    assert((poff as int) == (v as int) - (tbase as int));
                    assert((poff as int) + (min_rem_len as int) <= (tlen as int));
                    assert((tlen as int) <= (u64::MAX as int));
                    lemma_eval_alu_val_node(
                        b.nodes@, b.num_vars as int, ptr_end_node as nat,
                        AluOp::Add, Width::W64, ptr_off_node, min_rem_const_node, false, env,
                    );
                    lemma_alu_w64_val_props(poff, min_rem_len);
                    assert forall|k: int| (ac as int) <= k < ((ac + 3) as int) implies
                        #[trigger] spec_eval_constraint(b.nodes@, b.assumptions@[k], env)
                    by {
                        assert(k == (ac as int) || k == ((ac + 1) as int) || k == ((ac + 2) as int));
                    };
                }
            }
        }
    }
}

pub(crate) proof fn lemma_fresh_vars_assumptions_hold_rec(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    fi: nat,
    ac: nat,
    env: PubEnv,
)
    requires
        (func.entry_func_node_len as nat) <= func.func_nodes@.len(),
        spec_nodes_wf(func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.num_func_vars as int),
        spec_regions_wf(func.regions@, func.entry_func_node_len as int),
        spec_region_invs_wf(
            func.region_invs@,
            func.regions@,
            func.func_nodes@.subrange(0, func.entry_func_node_len as int),
            func.precond_steps@,
        ),
        spec_block_header_wf(func, b),
        fi <= b.fresh_vars@.len(),
        spec_fresh_vars_assumptions_ok(func, b, fi, ac),
        env.vars.len() == (b.num_vars as nat),
        spec_steps_hold_prefix(func.func_nodes@, func.precond_steps@, func.precond_steps@.len() as int, env),
        forall|j: int| (fi as int) <= j < b.fresh_vars@.len() ==> ({
            let fv = (b.num_entry_vars as int) + j;
            match #[trigger] b.fresh_vars@[j] {
                FreshVarDecl::Unconstrained => true,
                FreshVarDecl::RegionInv { inv_idx, .. } =>
                    spec_inv_value_ok(
                        b.nodes@,
                        func.regions@,
                        func.region_invs@[inv_idx as int],
                        env,
                        env.vars[fv],
                    ),
            }
        }),
    ensures
        ac <= b.assumptions@.len(),
        forall|k: int| (ac as int) <= k < b.assumptions@.len() ==>
            #[trigger] spec_eval_constraint(b.nodes@, b.assumptions@[k], env),
    decreases b.fresh_vars@.len() - fi,
{
    if fi < b.fresh_vars@.len() {
        let next_ac = spec_fresh_var_decl_step(func, b, fi, ac).unwrap();
        assert(match b.fresh_vars@[fi as int] {
            FreshVarDecl::Unconstrained => true,
            FreshVarDecl::RegionInv { inv_idx, .. } =>
                spec_inv_value_ok(b.nodes@, func.regions@, func.region_invs@[inv_idx as int], env, env.vars[(b.num_entry_vars as int) + (fi as int)]),
        });
        lemma_fresh_var_decl_step_holds(func, b, fi, ac, env);
        lemma_fresh_vars_assumptions_hold_rec(func, b, fi + 1, next_ac, env);
    }
}

/// Extends any block-entry environment `env_in` (`len >= b.num_entry_vars`) with canonical
/// fresh-variable witnesses so `env_full` (`len == b.num_vars`) satisfies ALL `b.assumptions`
/// while leaving `spec_block_entry_rel(func, b, ...)` identical!
#[verifier::rlimit(50)]
pub proof fn lemma_canonical_fresh_vars_witness(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env_in: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, b),
        env_in.vars.len() >= (b.num_entry_vars as nat),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_in),
        spec_all_constraints_hold(b.nodes@, b.assumptions@.subrange(0, b.num_entry_assumptions as int), env_in),
    ensures
        ({
            let env_full = spec_canonical_block_env(func, b, env_in);
            env_full.vars.len() == (b.num_vars as nat)
                && env_full.pub_mem == env_in.pub_mem
                && env_full.rw_pub_mem == env_in.rw_pub_mem
                && (forall|v: int| 0 <= v < (b.num_entry_vars as int) ==> #[trigger] env_full.vars[v] == env_in.vars[v])
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_full, env_in)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_full)
                && spec_all_constraints_hold(b.nodes@, b.assumptions@, env_full)
                && spec_block_fresh_invs_ok(func, b, env_full)
                && spec_block_entry_rel(func, b, env_full) == spec_block_entry_rel(func, b, env_in)
        }),
{
    let env_full = spec_canonical_block_env(func, b, env_in);
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let b_ent_nodes = b.nodes@.subrange(0, b.entry_node_len as int);

    assert forall|v: int| 0 <= v < (b.num_entry_vars as int) implies #[trigger] env_full.vars[v] == env_in.vars[v] by {};
    lemma_constraints_prefix_env_invariant(
        entry_fn,
        func.num_func_vars as nat,
        func.func_nodes@,
        func.func_nodes@,
        func.preconditions@,
        env_full,
        env_in,
    );
    assert(spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_full));
    assert(spec_steps_hold_prefix(func.func_nodes@, func.precond_steps@, func.precond_steps@.len() as int, env_full));

    lemma_constraints_prefix_env_invariant(
        b_ent_nodes,
        b.num_entry_vars as nat,
        b.nodes@,
        b.nodes@,
        b.assumptions@.subrange(0, b.num_entry_assumptions as int),
        env_full,
        env_in,
    );

    assert forall|j: int| 0 <= j < b.fresh_vars@.len() implies ({
        let fv = (b.num_entry_vars as int) + j;
        match #[trigger] b.fresh_vars@[j] {
            FreshVarDecl::Unconstrained => true,
            FreshVarDecl::RegionInv { inv_idx, .. } =>
                spec_inv_value_ok(
                    b.nodes@,
                    func.regions@,
                    func.region_invs@[inv_idx as int],
                    env_full,
                    env_full.vars[fv],
                ),
        }
    }) by {
        let fv = (b.num_entry_vars as int) + j;
        assert(env_full.vars[fv] == spec_canonical_fresh_var_val(func, env_in, b.fresh_vars@[j]));
        if let FreshVarDecl::RegionInv { inv_idx, .. } = b.fresh_vars@[j] {
            lemma_fresh_var_decl_has_valid_inv(func, b, j as nat, 0, b.num_entry_assumptions as nat);
            let inv = func.region_invs@[inv_idx as int];
            assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
            if let RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_len,
                min_rem_const_node,
                target_len_bound_step,
            } = inv.kind
            {
                let treg = func.regions@[target_region as int];
                assert(spec_region_wf(treg, entry_fn.len() as int));
                lemma_eval_node_prefix(entry_fn, func.func_nodes@, treg.base_node as nat, env_in);
                lemma_eval_node_prefix(entry_fn, b.nodes@, treg.base_node as nat, env_full);
                lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.base_node as nat, env_full, env_in);
                lemma_eval_node_prefix(entry_fn, func.func_nodes@, treg.len_node as nat, env_full);
                lemma_eval_node_prefix(entry_fn, b.nodes@, treg.len_node as nat, env_full);
                assert(spec_eval_constraint(func.func_nodes@, func.precond_steps@[target_len_bound_step as int].out, env_full));
                lemma_eval_const_node(func.func_nodes@, min_rem_const_node as nat, min_rem_len, env_full);
            }
        }
    };

    lemma_fresh_vars_assumptions_hold_rec(func, b, 0, b.num_entry_assumptions as nat, env_full);
    assert forall|k: int| 0 <= k < b.assumptions@.len() implies
        #[trigger] spec_eval_constraint(b.nodes@, b.assumptions@[k], env_full)
    by {
        if k < (b.num_entry_assumptions as int) {
            assert(b.assumptions@.subrange(0, b.num_entry_assumptions as int)[k] == b.assumptions@[k]);
            assert(spec_eval_constraint(b.nodes@, b.assumptions@.subrange(0, b.num_entry_assumptions as int)[k], env_full));
        }
    };

    lemma_regions_prefix_env_invariant(
        entry_fn,
        func.num_func_vars as nat,
        b.nodes@,
        b.nodes@,
        func.regions@,
        rdata_base,
        rdata,
        env_full,
        env_in,
    );
    let r_full = spec_block_entry_rel(func, b, env_full);
    let r_in = spec_block_entry_rel(func, b, env_in);
    assert forall|i: int| 0 <= i < 128 implies #[trigger] r_full.regs[i] == r_in.regs[i] by {
        assert(spec_abs_byte_wf(b.entry_core.regs@[i], b.entry_node_len as int));
        if let AbsByte::PubExpr { node, .. } = b.entry_core.regs@[i] {
            lemma_eval_node_prefix(b_ent_nodes, b.nodes@, node as nat, env_full);
            lemma_eval_node_prefix(b_ent_nodes, b.nodes@, node as nat, env_in);
            lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, node as nat, env_full, env_in);
        }
    };
    if let AbsFlag::Sym(n) = b.entry_core.flags.cf { lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_full); lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_in); lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, n as nat, env_full, env_in); }
    if let AbsFlag::Sym(n) = b.entry_core.flags.pf { lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_full); lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_in); lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, n as nat, env_full, env_in); }
    if let AbsFlag::Sym(n) = b.entry_core.flags.af { lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_full); lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_in); lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, n as nat, env_full, env_in); }
    if let AbsFlag::Sym(n) = b.entry_core.flags.zf { lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_full); lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_in); lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, n as nat, env_full, env_in); }
    if let AbsFlag::Sym(n) = b.entry_core.flags.sf { lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_full); lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_in); lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, n as nat, env_full, env_in); }
    if let AbsFlag::Sym(n) = b.entry_core.flags.of { lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_full); lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_in); lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, n as nat, env_full, env_in); }
    if let AbsFlag::Sym(n) = b.entry_core.flags.df { lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_full); lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_in); lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, n as nat, env_full, env_in); }
    if let AbsFlag::Sym(n) = b.entry_core.flags.if_flag { lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_full); lemma_eval_node_prefix(b_ent_nodes, b.nodes@, n as nat, env_in); lemma_eval_node_env_prefix(b_ent_nodes, b.num_entry_vars as nat, n as nat, env_full, env_in); }
    assert forall|a: u64| #[trigger] spec_all_u64_set().contains(a) implies
        spec_scan_region_byte(b.nodes@, func.regions@, b.entry_overrides@, env_full, a, 0)
            == spec_scan_region_byte(b.nodes@, func.regions@, b.entry_overrides@, env_in, a, 0)
    by {
        lemma_scan_region_byte_entry_prefix_eq(
            entry_fn, func.num_func_vars as nat, b_ent_nodes, b.num_entry_vars as nat,
            b.nodes@, b.nodes@, func.regions@, b.entry_overrides@, env_full, env_in, a, 0,
        );
    };
    assert(r_full.regs =~= r_in.regs);
    assert(r_full.mem =~= r_in.mem);
}

pub(crate) proof fn lemma_fresh_var_decl_has_valid_inv(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    target_fi: nat,
    cur_fi: nat,
    ac: nat,
)
    requires
        cur_fi <= target_fi,
        target_fi < b.fresh_vars@.len(),
        spec_fresh_vars_assumptions_ok(func, b, cur_fi, ac),
    ensures
        exists|ac_t: nat| spec_fresh_var_decl_step(func, b, target_fi, ac_t).is_some(),
        match b.fresh_vars@[target_fi as int] {
            FreshVarDecl::Unconstrained => true,
            FreshVarDecl::RegionInv { inv_idx, .. } => (inv_idx as nat) < func.region_invs@.len(),
        },
    decreases target_fi - cur_fi,
{
    let next_ac = spec_fresh_var_decl_step(func, b, cur_fi, ac).unwrap();
    if cur_fi < target_fi {
        lemma_fresh_var_decl_has_valid_inv(func, b, target_fi, cur_fi + 1, next_ac);
    }
}

pub(crate) proof fn lemma_scan_region_byte_entry_prefix_eq(
    entry_fn: Seq<SymNode>,
    num_func_vars: nat,
    b_ent_nodes: Seq<SymNode>,
    num_entry_vars: nat,
    nodes1: Seq<SymNode>,
    nodes2: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        spec_nodes_wf(entry_fn, num_func_vars as int),
        spec_regions_wf(regions, entry_fn.len() as int),
        spec_nodes_wf(b_ent_nodes, num_entry_vars as int),
        spec_overrides_wf(ovs, regions.len() as int, b_ent_nodes.len() as int),
        num_func_vars <= num_entry_vars,
        entry_fn.len() <= b_ent_nodes.len(),
        b_ent_nodes.len() <= nodes1.len(),
        b_ent_nodes.len() <= nodes2.len(),
        forall|i: int| 0 <= i < entry_fn.len() ==> #[trigger] nodes1[i] == entry_fn[i],
        forall|i: int| 0 <= i < entry_fn.len() ==> #[trigger] nodes2[i] == entry_fn[i],
        forall|i: int| 0 <= i < b_ent_nodes.len() ==> #[trigger] nodes1[i] == b_ent_nodes[i],
        forall|i: int| 0 <= i < b_ent_nodes.len() ==> #[trigger] nodes2[i] == b_ent_nodes[i],
        env1.vars.len() >= num_entry_vars,
        env2.vars.len() >= num_entry_vars,
        forall|v: int| 0 <= v < num_entry_vars ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
        env1.rw_pub_mem == env2.rw_pub_mem,
    ensures
        spec_scan_region_byte(nodes1, regions, ovs, env1, a, idx)
            == spec_scan_region_byte(nodes2, regions, ovs, env2, a, idx),
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        let reg = regions[idx as int];
        assert(spec_region_wf(reg, entry_fn.len() as int));
        lemma_eval_node_prefix(entry_fn, nodes1, reg.base_node as nat, env1);
        lemma_eval_node_prefix(entry_fn, nodes2, reg.base_node as nat, env2);
        lemma_eval_node_env_prefix(entry_fn, num_func_vars, reg.base_node as nat, env1, env2);
        lemma_eval_node_prefix(entry_fn, nodes1, reg.len_node as nat, env1);
        lemma_eval_node_prefix(entry_fn, nodes2, reg.len_node as nat, env2);
        lemma_eval_node_env_prefix(entry_fn, num_func_vars, reg.len_node as nat, env1, env2);
        let base = spec_region_base(nodes1, reg, env1);
        let len = spec_region_len(nodes1, reg, env1);
        if spec_region_contains(base, len, a) {
            match reg.kind {
                RegionKind::StackRetAddr { ret_node } => {
                    lemma_eval_node_prefix(entry_fn, nodes1, ret_node as nat, env1);
                    lemma_eval_node_prefix(entry_fn, nodes2, ret_node as nat, env2);
                    lemma_eval_node_env_prefix(entry_fn, num_func_vars, ret_node as nat, env1, env2);
                }
                RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                    let off = (a as int) - (base as int);
                    if let Some(ab) = spec_lookup_override_opt(ovs, idx as u8, off) {
                        lemma_lookup_override_some_in_seq(ovs, idx as u8, off, ab);
                        let oi = choose|oi: int| 0 <= oi < ovs.len()
                            && (#[trigger] ovs[oi]).region_idx == (idx as u8)
                            && (ovs[oi].off as int) == off
                            && ovs[oi].val == ab;
                        assert(spec_override_wf(ovs[oi], regions.len() as int, b_ent_nodes.len() as int));
                        if let AbsByte::PubExpr { node, .. } = ab {
                            lemma_eval_node_prefix(b_ent_nodes, nodes1, node as nat, env1);
                            lemma_eval_node_prefix(b_ent_nodes, nodes2, node as nat, env2);
                            lemma_eval_node_env_prefix(b_ent_nodes, num_entry_vars, node as nat, env1, env2);
                        }
                    }
                }
                _ => {}
            }
        } else {
            lemma_scan_region_byte_entry_prefix_eq(
                entry_fn, num_func_vars, b_ent_nodes, num_entry_vars,
                nodes1, nodes2, regions, ovs, env1, env2, a, idx + 1,
            );
        }
    }
}

#[verifier::rlimit(45)]

// ============================================================================
// Pure Semantic Block Transition Specification (`spec_block_local_sound`)
// ============================================================================

pub open spec fn spec_func_wf(
    func: FuncCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
) -> bool {
    func.blocks@.len() >= 1
        && func.num_func_vars <= func.num_exit_vars
        && func.num_exit_vars <= 1024
        && (func.entry_func_node_len as nat) <= func.func_nodes@.len()
        && (func.ret_addr_node as nat) < (func.entry_func_node_len as nat)
        && spec_nodes_wf(func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.num_func_vars as int)
        && spec_nodes_wf(func.func_nodes@, func.num_exit_vars as int)
        && spec_regions_wf(func.regions@, func.entry_func_node_len as int)
        && spec_regions_wf(func.regions@, func.func_nodes@.len() as int)
        && spec_region_invs_wf(func.region_invs@, func.regions@, func.func_nodes@, func.precond_steps@)
        && spec_region_invs_wf(
            func.region_invs@,
            func.regions@,
            func.func_nodes@.subrange(0, func.entry_func_node_len as int),
            func.precond_steps@,
        )
        && (forall|env: PubEnv|
            spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            ==> #[trigger] spec_steps_hold_prefix(
                func.func_nodes@,
                func.precond_steps@,
                func.precond_steps@.len() as int,
                env,
            ))
        && (forall|r: int| 0 <= r < func.regions@.len() ==> match (#[trigger] func.regions@[r]).kind {
            RegionKind::StackRetAddr { ret_node } => ret_node == func.ret_addr_node,
            _ => true,
        })
        && spec_constraints_wf(func.preconditions@, func.entry_func_node_len as int)
        && spec_constraints_wf(func.preconditions@, func.func_nodes@.len() as int)
        && spec_constraints_wf(func.postconditions@, func.func_nodes@.len() as int)
        && spec_abs_regs_wf(func.entry_core.regs@, func.entry_func_node_len as int)
        && spec_sym_flags_wf(func.entry_core.flags, func.entry_func_node_len as int)
        && func.entry_core.rip == func.entry_rip
        && spec_overrides_wf(func.entry_overrides@, func.regions@.len() as int, func.entry_func_node_len as int)
        && spec_overrides_default_compat(func.regions@, func.entry_overrides@)
        && spec_abs_regs_wf(func.exit_core.regs@, func.func_nodes@.len() as int)
        && spec_sym_flags_wf(func.exit_core.flags, func.func_nodes@.len() as int)
        && spec_overrides_wf(func.exit_overrides@, func.regions@.len() as int, func.func_nodes@.len() as int)
        && spec_overrides_default_compat(func.regions@, func.exit_overrides@)
        && (match func.alt_exit {
            None => true,
            Some(alt) =>
                spec_constraints_wf(alt.postconditions@, func.func_nodes@.len() as int)
                && spec_abs_regs_wf(alt.exit_core.regs@, func.func_nodes@.len() as int)
                && spec_sym_flags_wf(alt.exit_core.flags, func.func_nodes@.len() as int)
                && spec_overrides_wf(alt.exit_overrides@, func.regions@.len() as int, func.func_nodes@.len() as int)
                && spec_overrides_default_compat(func.regions@, alt.exit_overrides@),
        })
        && func.blocks@[0].num_entry_vars == func.num_func_vars
        && (func.blocks@[0].entry_node_len as nat) == (func.entry_func_node_len as nat)
        && (func.blocks@[0].num_entry_assumptions as nat) == func.preconditions@.len()
        && func.blocks@[0].assumptions@.subrange(0, func.blocks@[0].num_entry_assumptions as int) == func.preconditions@
        && func.blocks@[0].entry_core == func.entry_core
        && func.blocks@[0].entry_overrides@ == func.entry_overrides@
        && (forall|bi: int| 0 <= bi < func.blocks@.len() ==> spec_block_header_wf(func, #[trigger] func.blocks@[bi]))
        && (match func.isr_frame_region {
            None => true,
            Some(fr) =>
                (fr as int) < func.regions@.len()
                && func.regions@[fr as int].kind == RegionKind::StackArgRo
                && func.func_nodes@[func.regions@[fr as int].len_node as int] == SymNode::Const(40u64)
                && func.expected_irq_rip.is_none(),
        })
        && (forall|env: PubEnv|
            spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            ==> #[trigger] spec_regions_env_valid(func.func_nodes@, func.regions@, rdata_base, rdata, env))
        && (if !func.uses_simd {
            func.block_entry_ymms@.len() == 0 && func.exit_ymm.is_none()
        } else {
            func.block_entry_ymms@.len() == func.blocks@.len()
                && func.exit_ymm.is_some()
                && crate::symbolic::simd::spec_simd_entry_ymm_ok(func.block_entry_ymms@[0].bytes@)
                && crate::symbolic::simd::spec_simd_exit_ymm_ok(func.exit_ymm.unwrap().bytes@)
                && (forall|bi: int| 0 <= bi < func.blocks@.len() ==>
                    #[trigger] crate::symbolic::simd::spec_abs_ymm_wf(
                        func.block_entry_ymms@[bi].bytes@,
                        func.blocks@[bi].entry_node_len as int,
                    ))
        })
}

pub(crate) proof fn lemma_fresh_vars_assumptions_alt_func_eq(
    func: FuncCert<'_>,
    alt_func: FuncCert<'_>,
    b: BlockCert<'_>,
    fi: nat,
    ac: nat,
)
    requires
        alt_func.region_invs == func.region_invs,
        alt_func.regions == func.regions,
        fi <= b.fresh_vars@.len(),
    ensures
        spec_fresh_vars_assumptions_ok(alt_func, b, fi, ac)
            == spec_fresh_vars_assumptions_ok(func, b, fi, ac),
    decreases b.fresh_vars@.len() - fi,
{
    if fi < b.fresh_vars@.len() {
        assert(spec_fresh_var_decl_step(alt_func, b, fi, ac) == spec_fresh_var_decl_step(func, b, fi, ac));
        if let Some(next_ac) = spec_fresh_var_decl_step(func, b, fi, ac) {
            lemma_fresh_vars_assumptions_alt_func_eq(func, alt_func, b, fi + 1, next_ac);
        }
    }
}

pub(crate) proof fn lemma_alt_func_wf(
    func: FuncCert<'_>,
    alt: AltExitSpec<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        func.alt_exit == Some(alt),
    ensures
        spec_func_wf(
            FuncCert {
                postconditions: alt.postconditions,
                exit_core: alt.exit_core,
                exit_overrides: alt.exit_overrides,
                alt_exit: None,
                ..func
            },
            rdata_base,
            rdata,
        ),
{
    let alt_func = FuncCert {
        postconditions: alt.postconditions,
        exit_core: alt.exit_core,
        exit_overrides: alt.exit_overrides,
        alt_exit: None,
        ..func
    };
    assert forall|bi: int| 0 <= bi < alt_func.blocks@.len() implies spec_block_header_wf(alt_func, #[trigger] alt_func.blocks@[bi]) by {
        let b = func.blocks@[bi];
        assert(spec_block_header_wf(func, b));
        lemma_fresh_vars_assumptions_alt_func_eq(func, alt_func, b, 0, b.num_entry_assumptions as nat);
    };
}

/// Caller continuation condition after a certified `Call` returns in both relational runs.
pub open spec fn spec_call_return_continues(
    func: FuncCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_cal_ret: SpecConcreteState,
    s2_cal_ret: SpecConcreteState,
) -> bool {
    let s1_res = SpecConcreteState {
        mem_readable: s1_m.mem_readable,
        mem_writable: s1_m.mem_writable,
        mem_sink: s1_m.mem_sink,
        ..s1_cal_ret
    };
    let s2_res = SpecConcreteState {
        mem_readable: s2_m.mem_readable,
        mem_writable: s2_m.mem_writable,
        mem_sink: s2_m.mem_sink,
        ..s2_cal_ret
    };
    exists|next_b: int, next_env: PubEnv|
        0 <= next_b < func.blocks@.len()
        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
        && spec_all_constraints_hold(
            func.blocks@[next_b].nodes@,
            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
            next_env,
        )
        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
        && #[trigger] rel_matches(spec_block_entry_rel(func, func.blocks@[next_b], next_env), param_env1, s1_res)
        && rel_matches(spec_block_entry_rel(func, func.blocks@[next_b], next_env), param_env2, s2_res)
        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_res)
        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_res)
}

/// Relational call-entry + return-continuation contract for witness environment `env_cal`.
pub open spec fn spec_call_witness_valid(
    func: FuncCert<'_>,
    callee: FuncCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    env_cal: PubEnv,
) -> bool {
    let fallthrough = spec_eval_node(callee.func_nodes@, callee.ret_addr_node as nat, env_cal);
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
    env_cal.vars.len() >= (callee.blocks@[0].num_entry_vars as nat)
    && env_cal.pub_mem == env.pub_mem
    && spec_all_constraints_hold(callee.func_nodes@, callee.preconditions@, env_cal)
    && spec_all_constraints_hold(
        callee.blocks@[0].nodes@,
        callee.blocks@[0].assumptions@.subrange(0, callee.blocks@[0].num_entry_assumptions as int),
        env_cal,
    )
    && spec_regions_env_valid(callee.blocks@[0].nodes@, callee.regions@, rdata_base, rdata, env_cal)
    && spec_perm_substate(s1_cal_in, s1_m)
    && spec_perm_substate(s2_cal_in, s2_m)
    && rel_matches(rel_cal_in, spec_callee_param_env(callee, s1_m), s1_cal_in)
    && rel_matches(rel_cal_in, spec_callee_param_env(callee, s2_m), s2_cal_in)
    && spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, s1_cal_in)
    && spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, s2_cal_in)
    && spec_expected_irq_matches(callee, s1_cal_in)
    && spec_expected_irq_matches(callee, s2_cal_in)
    && spec_isr_frame_inv_holds(callee, env_cal, s1_cal_in)
    && spec_isr_frame_inv_holds(callee, env_cal, s2_cal_in)
    && (forall|use_alt: bool, s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState, exit_cal_env: PubEnv|
        #![trigger
            rel_matches(spec_func_exit_rel_k(callee, use_alt, exit_cal_env), s1_m.regs, s1_cal_ret),
            rel_matches(spec_func_exit_rel_k(callee, use_alt, exit_cal_env), s2_m.regs, s2_cal_ret)
        ]
        spec_func_exit_ok(callee, use_alt)
            && s1_cal_ret.rip == fallthrough
            && s2_cal_ret.rip == fallthrough
            && s1_cal_ret.mem_dma == s1_m.mem_dma
            && s2_cal_ret.mem_dma == s2_m.mem_dma
            && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
            && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
            && spec_all_constraints_hold(callee.func_nodes@, spec_func_exit_postconditions(callee, use_alt), exit_cal_env)
            && rel_matches(spec_func_exit_rel_k(callee, use_alt, exit_cal_env), s1_m.regs, s1_cal_ret)
            && rel_matches(spec_func_exit_rel_k(callee, use_alt, exit_cal_env), s2_m.regs, s2_cal_ret)
            && spec_func_region_invs_hold(callee, exit_cal_env, s1_cal_ret)
            && spec_func_region_invs_hold(callee, exit_cal_env, s2_cal_ret)
            && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                s1_cal_ret.mem[a] == s1_m.mem[a])
            && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                s2_cal_ret.mem[a] == s2_m.mem[a])
            && (forall|a: u64|
                !#[trigger] rel_cal_in.mem_writable[a]
                    && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                    && s1_m.mem[a] == s2_m.mem[a]
                ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
            && (s1_m == s2_m ==> s1_cal_ret == s2_cal_ret)
        ==> spec_call_return_continues(
            func, rdata_base, rdata, env, param_env1, param_env2, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
        ))
}

/// Pure semantic transition contract of certified basic block `funcs[fn_idx].blocks[b_idx]`.
/// When `single_trace == false` (M1 & M3), proves full two-trace non-interference over arbitrary
/// `(s1, s2)`. When `single_trace == true` (M2 safety only), restricts to `s1 == s2 && param_env1 == param_env2`
/// so `Rdrand`/`Rdseed` may bind single-trace public values.
pub open spec fn spec_block_local_sound_mode(
    funcs: Seq<FuncCert<'_>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    single_trace: bool,
) -> bool {
    let func = funcs[fn_idx];
    let block = func.blocks@[b_idx];
    let m: nat = (block.inst_hints@.len() + 1) as nat;
    forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1),
            rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1),
            rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, 1)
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
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        ==> (
            // (1) Every strict prefix `0 <= t <= m` runs without faulting and emits identical `SpecObs`.
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s2, t).is_some()
                && ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s2, t).unwrap();
                    tr1.obs == tr2.obs && tr1.final_state.rip == tr2.final_state.rip
                })
            ))
            // (2) After all `m >= 1` instructions of the block, the terminator transitions cleanly:
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                match block.term {
                    BlockTermCert::Jmp { .. }
                    | BlockTermCert::Jcc { .. }
                    | BlockTermCert::Rep(_)
                    | BlockTermCert::Fallthrough { .. } =>
                        exists|next_b: int, next_env: PubEnv|
                            0 <= next_b < func.blocks@.len()
                            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                            && spec_all_constraints_hold(
                                func.blocks@[next_b].nodes@,
                                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                                next_env,
                            )
                            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                            && #[trigger] rel_matches(spec_block_entry_rel(func, func.blocks@[next_b], next_env), param_env1, s1_m)
                            && rel_matches(spec_block_entry_rel(func, func.blocks@[next_b], next_env), param_env2, s2_m)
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
                            && #[trigger] rel_matches(spec_func_exit_rel_k(func, use_alt, exit_env), param_env1, s1_m)
                            && rel_matches(spec_func_exit_rel_k(func, use_alt, exit_env), param_env2, s2_m)
                            && spec_func_region_invs_hold(func, exit_env, s1_m)
                            && spec_func_region_invs_hold(func, exit_env, s2_m)),
                    BlockTermCert::Call(cc) => {
                        let cidx = cc.callee_idx as int;
                        func.isr_frame_region.is_none()
                        && fn_idx < cidx
                        && cidx < funcs.len()
                        && exists|env_cal: PubEnv| #[trigger] spec_call_witness_valid(
                            func, funcs[cidx], rdata_base, rdata, env, param_env1, param_env2, s1_m, s2_m, env_cal,
                        )
                    }
                    BlockTermCert::Hlt(_) =>
                        (exists|next_b: int, next_env: PubEnv|
                            0 <= next_b < func.blocks@.len()
                            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                            && spec_all_constraints_hold(
                                func.blocks@[next_b].nodes@,
                                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                                next_env,
                            )
                            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                            && #[trigger] rel_matches(spec_block_entry_rel(func, func.blocks@[next_b], next_env), param_env1, s1_m)
                            && rel_matches(spec_block_entry_rel(func, func.blocks@[next_b], next_env), param_env2, s2_m)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                            && spec_expected_irq_matches(func, s1_m)
                            && spec_expected_irq_matches(func, s2_m)
                            && spec_isr_frame_inv_holds(func, next_env, s1_m)
                            && spec_isr_frame_inv_holds(func, next_env, s2_m))
                        ||
                        (func.isr_frame_region.is_none()
                            && exists|isr_idx: int, env_isr: PubEnv|
                                fn_idx < isr_idx
                                && isr_idx < funcs.len()
                                && #[trigger] spec_call_witness_valid(
                                    func, funcs[isr_idx], rdata_base, rdata, env, param_env1, param_env2, s1_m, s2_m, env_isr,
                                )),
                    BlockTermCert::Ud2Unreachable(_) => false,
                }
            })
        )
}

pub open spec fn spec_block_local_sound(
    funcs: Seq<FuncCert<'_>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
) -> bool {
    spec_block_local_sound_mode(funcs, fn_idx, b_idx, code, code_base, rdata_base, rdata, false)
}

// ============================================================================
// Terminator Checkers (`Jmp`, `Jcc`, `Ret`, `Rep`, `Call`)
// ============================================================================

pub(crate) fn check_decode_at(
    code: &[u8],
    code_base: u64,
    rip: u64,
) -> (res: Option<(X86Inst, u64)>)
    requires
        (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        res == spec_fetch_decode(code@, code_base, rip),
        res matches Some((_, len)) ==> 1 <= len && len <= 15,
{
    let clen = code.len() as u64;
    if rip < code_base || rip - code_base >= clen {
        return None;
    }
    let off = (rip - code_base) as usize;
    match decode_x86_64(code, off, rip) {
        None => None,
        Some((inst, len)) => Some((inst, len as u64)),
    }
}

pub(crate) proof fn lemma_regions_wf_monotone(regions: Seq<MemRegionSpec>, n1: int, n2: int)
    requires
        spec_regions_wf(regions, n1),
        n1 <= n2,
    ensures
        spec_regions_wf(regions, n2),
{
    assert forall|r: int| 0 <= r < regions.len() implies #[trigger] spec_region_wf(regions[r], n2) by {
        assert(spec_region_wf(regions[r], n1));
    };
}

/// Checks `Ret` terminator against `func.exit_core`, `func.exit_overrides`, and `func.postconditions`.
#[verifier::spinoff_prover]
#[verifier::rlimit(220)]

// Interprocedural `Call` Terminator Helpers & `check_term_call`
// ============================================================================

/// Bridges `spec_func_entry_rel(func, env)` and `spec_block_entry_rel(func, func.blocks@[0], env)`
/// using the function-level prefix equality guaranteed by `spec_func_wf`.
pub proof fn lemma_func_entry_eq_block0_entry(
    func: FuncCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        env.vars.len() >= (func.num_func_vars as nat),
        spec_regions_env_valid(func.func_nodes@, func.regions@, rdata_base, rdata, env),
    ensures
        spec_all_constraints_hold(
            func.blocks@[0].nodes@,
            func.blocks@[0].assumptions@.subrange(0, func.blocks@[0].num_entry_assumptions as int),
            env,
        ) == spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_regions_env_valid(func.blocks@[0].nodes@, func.regions@, rdata_base, rdata, env),
        !func.uses_simd ==> spec_block_entry_rel(func, func.blocks@[0], env)
            == (SpecRelState { irq_handler_rip: None, ..spec_func_entry_rel(func, env) }),
        spec_block_entry_rel(func, func.blocks@[0], env).regs == spec_func_entry_rel(func, env).regs,
        spec_block_entry_rel(func, func.blocks@[0], env).flags == spec_func_entry_rel(func, env).flags,
        spec_block_entry_rel(func, func.blocks@[0], env).if_flag == spec_func_entry_rel(func, env).if_flag,
        spec_block_entry_rel(func, func.blocks@[0], env).rip == spec_func_entry_rel(func, env).rip,
        spec_block_entry_rel(func, func.blocks@[0], env).irq_handler_rip.is_none(),
        spec_block_entry_rel(func, func.blocks@[0], env).mem_readable == spec_func_entry_rel(func, env).mem_readable,
        spec_block_entry_rel(func, func.blocks@[0], env).mem_writable == spec_func_entry_rel(func, env).mem_writable,
        spec_block_entry_rel(func, func.blocks@[0], env).mem_sink == spec_func_entry_rel(func, env).mem_sink,
        spec_block_entry_rel(func, func.blocks@[0], env).mem_dma == spec_func_entry_rel(func, env).mem_dma,
        spec_block_entry_rel(func, func.blocks@[0], env).mem == spec_func_entry_rel(func, env).mem,
        spec_block_entry_rel(func, func.blocks@[0], env).ymm.is_none(),
        forall|pe: Seq<u8>, s: SpecConcreteState|
            #[trigger] rel_matches(spec_func_entry_rel(func, env), pe, s)
            ==> rel_matches(spec_block_entry_rel(func, func.blocks@[0], env), pe, s)
                && spec_expected_irq_matches(func, s),
        forall|s: SpecConcreteState|
            #[trigger] spec_region_invs_hold(func.blocks@[0].nodes@, func.regions@, func.region_invs@, env, s)
                == spec_func_region_invs_hold(func, env, s),
{
    let b0 = func.blocks@[0];
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let b0_ent_as = b0.assumptions@.subrange(0, b0.num_entry_assumptions as int);
    assert(spec_block_header_wf(func, b0));
    assert(b0_ent_as == func.preconditions@);
    lemma_constraints_prefix_env_invariant(
        entry_fn,
        func.num_func_vars as nat,
        b0.nodes@,
        func.func_nodes@,
        func.preconditions@,
        env,
        env,
    );
    lemma_regions_prefix_env_invariant(
        entry_fn,
        func.num_func_vars as nat,
        func.func_nodes@,
        b0.nodes@,
        func.regions@,
        rdata_base,
        rdata,
        env,
        env,
    );
    assert forall|s: SpecConcreteState|
        #[trigger] spec_region_invs_hold(b0.nodes@, func.regions@, func.region_invs@, env, s)
            == spec_func_region_invs_hold(func, env, s)
    by {
        lemma_region_invs_prefix_env_invariant(
            entry_fn,
            func.num_func_vars as nat,
            b0.nodes@,
            func.func_nodes@,
            func.regions@,
            func.region_invs@,
            func.precond_steps@,
            rdata_base,
            rdata,
            env,
            env,
            s,
        );
    };

    let r_fn = spec_func_entry_rel(func, env);
    let r_b0 = spec_block_entry_rel(func, b0, env);
    assert forall|i: int| 0 <= i < 128 implies #[trigger] r_b0.regs[i] == r_fn.regs[i] by {
        assert(spec_abs_byte_wf(func.entry_core.regs@[i], func.entry_func_node_len as int));
        if let AbsByte::PubExpr { node, .. } = func.entry_core.regs@[i] {
            lemma_eval_node_prefix(entry_fn, func.func_nodes@, node as nat, env);
            lemma_eval_node_prefix(entry_fn, b0.nodes@, node as nat, env);
        }
    };
    if let AbsFlag::Sym(n) = func.entry_core.flags.cf { lemma_eval_node_prefix(entry_fn, func.func_nodes@, n as nat, env); lemma_eval_node_prefix(entry_fn, b0.nodes@, n as nat, env); }
    if let AbsFlag::Sym(n) = func.entry_core.flags.pf { lemma_eval_node_prefix(entry_fn, func.func_nodes@, n as nat, env); lemma_eval_node_prefix(entry_fn, b0.nodes@, n as nat, env); }
    if let AbsFlag::Sym(n) = func.entry_core.flags.af { lemma_eval_node_prefix(entry_fn, func.func_nodes@, n as nat, env); lemma_eval_node_prefix(entry_fn, b0.nodes@, n as nat, env); }
    if let AbsFlag::Sym(n) = func.entry_core.flags.zf { lemma_eval_node_prefix(entry_fn, func.func_nodes@, n as nat, env); lemma_eval_node_prefix(entry_fn, b0.nodes@, n as nat, env); }
    if let AbsFlag::Sym(n) = func.entry_core.flags.sf { lemma_eval_node_prefix(entry_fn, func.func_nodes@, n as nat, env); lemma_eval_node_prefix(entry_fn, b0.nodes@, n as nat, env); }
    if let AbsFlag::Sym(n) = func.entry_core.flags.of { lemma_eval_node_prefix(entry_fn, func.func_nodes@, n as nat, env); lemma_eval_node_prefix(entry_fn, b0.nodes@, n as nat, env); }
    if let AbsFlag::Sym(n) = func.entry_core.flags.df { lemma_eval_node_prefix(entry_fn, func.func_nodes@, n as nat, env); lemma_eval_node_prefix(entry_fn, b0.nodes@, n as nat, env); }
    if let AbsFlag::Sym(n) = func.entry_core.flags.if_flag { lemma_eval_node_prefix(entry_fn, func.func_nodes@, n as nat, env); lemma_eval_node_prefix(entry_fn, b0.nodes@, n as nat, env); }
    assert(r_b0.regs =~= r_fn.regs);
    assert(r_b0.flags == r_fn.flags);
    assert(r_b0.if_flag == r_fn.if_flag);

    assert forall|a: u64| #[trigger] r_b0.mem[a] == r_fn.mem[a] by {
        lemma_all_u64_contains(a);
        assert(b0.entry_overrides@ == func.entry_overrides@);
        lemma_scan_region_byte_entry_prefix_eq(
            entry_fn,
            func.num_func_vars as nat,
            entry_fn,
            func.num_func_vars as nat,
            func.func_nodes@,
            b0.nodes@,
            func.regions@,
            func.entry_overrides@,
            env,
            env,
            a,
            0,
        );
    };
    assert(r_b0.mem =~= r_fn.mem);
    assert(r_b0.mem_readable =~= r_fn.mem_readable);
    assert(r_b0.mem_writable =~= r_fn.mem_writable);
    assert(r_b0.mem_sink =~= r_fn.mem_sink);
    assert(r_b0.mem_dma =~= r_fn.mem_dma);
}


pub(crate) fn check_block_header_exec(func: &FuncCert<'_>, b: &BlockCert<'_>) -> (ok: bool)
    ensures
        ok == spec_block_header_wf(*func, *b),
{
    if b.num_entry_vars < func.num_func_vars
        || b.num_vars > 65534
        || b.fresh_vars.len() > 65534
        || (b.num_entry_vars as usize) + b.fresh_vars.len() != (b.num_vars as usize)
        || b.nodes.len() > MAX_BLOCK_NODES
    {
        return false;
    }
    let efn_len = func.entry_func_node_len as usize;
    let ent_len = b.entry_node_len as usize;
    if efn_len > ent_len || ent_len > b.nodes.len() || efn_len > func.func_nodes.len() {
        return false;
    }
    if !check_nodes_prefix_wf(b.nodes, ent_len, b.num_entry_vars)
        || !check_nodes_wf(b.nodes, b.num_vars)
    {
        return false;
    }
    let mut i: usize = 0;
    while i < efn_len
        invariant
            0 <= i <= efn_len,
            efn_len == func.entry_func_node_len as usize,
            efn_len <= b.nodes@.len(),
            efn_len <= func.func_nodes@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] b.nodes@[k] == func.func_nodes@[k],
        decreases efn_len - i,
    {
        if !sym_node_eq(b.nodes[i], func.func_nodes[i]) {
            proof {
                assert(b.nodes@[i as int] != func.func_nodes@[i as int]);
            }
            return false;
        }
        i += 1;
    }
    if (b.num_entry_assumptions as usize) > b.assumptions.len() {
        return false;
    }
    if !check_constraints_prefix_wf(b.assumptions, b.num_entry_assumptions as usize, ent_len)
        || !check_constraints_wf(b.assumptions, b.nodes.len())
        || !check_fresh_vars_assumptions_exec(func, b)
        || !check_abs_regs_wf(&b.entry_core.regs, ent_len)
        || !check_sym_flags_wf(b.entry_core.flags, ent_len)
        || !check_overrides_wf(b.entry_overrides, func.regions.len(), ent_len)
    {
        return false;
    }
    proof {
        lemma_overrides_wf_monotone(b.entry_overrides@, func.regions@.len() as int, ent_len as int, 65536);
        assert(b.entry_overrides@.subrange(0, b.entry_overrides@.len() as int) =~= b.entry_overrides@);
    }
    if !check_overrides_default_compat(func.regions, b.entry_overrides, b.entry_overrides.len()) {
        return false;
    }
    true
}


pub(crate) proof fn lemma_lookup_override_wrong_region_none(
    ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
)
    requires
        forall|k: int| 0 <= k < ovs.len() ==> (#[trigger] ovs[k]).region_idx != r_idx,
    ensures
        spec_lookup_override_opt(ovs, r_idx, off).is_none(),
    decreases ovs.len(),
{
    if ovs.len() > 0 {
        let sub_ovs = ovs.drop_last();
        assert(ovs[ovs.len() - 1].region_idx != r_idx);
        assert forall|k: int| 0 <= k < sub_ovs.len() implies (#[trigger] sub_ovs[k]).region_idx != r_idx by {
            assert(sub_ovs[k] == ovs[k]);
        };
        lemma_lookup_override_wrong_region_none(sub_ovs, r_idx, off);
    }
}

#[verifier::opaque]
pub open spec fn spec_isr_func_shape_ok(isr: FuncCert<'_>, isr_scratch_bytes: u32) -> bool {
    !isr.uses_simd
        && isr.expected_irq_rip.is_none()
        && isr.isr_frame_region == Some(1u8)
        && isr.num_func_vars == 3u16
        && isr.num_exit_vars == 3u16
        && isr.entry_func_node_len == 8u16
        && isr.func_nodes@.len() == 8
        && isr.ret_addr_node == 0u16
        && isr.func_nodes@[0] == SymNode::Var(0)
        && isr.func_nodes@[1] == SymNode::Var(1)
        && isr.func_nodes@[2] == SymNode::Var(2)
        && isr.func_nodes@[3] == SymNode::Const(isr_scratch_bytes as u64)
        && isr.func_nodes@[4] == (SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 0u64.wrapping_sub(isr_scratch_bytes as u64),
            mask: u64::MAX,
        })
        && isr.func_nodes@[5] == SymNode::Const(40u64)
        && isr.func_nodes@[6] == SymNode::Const(KERNEL_CS_SEL)
        && isr.func_nodes@[7] == SymNode::Const(KERNEL_SS_SEL)
        && isr.preconditions@.len() == 3
        && isr.preconditions@[0] == (Constraint::RegionValid { base: 4, len: 3 })
        && isr.preconditions@[1] == (Constraint::RegionValid { base: 1, len: 5 })
        && isr.preconditions@[2] == (Constraint::Disjoint { b1: 4, l1: 3, b2: 1, l2: 5 })
        && isr.postconditions@.len() == 0
        && isr.alt_exit.is_none()
        && isr.regions@.len() == 2
        && isr.region_invs@.len() == 0
        && isr.regions@[0] == (MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: 4,
            len_node: 3,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        })
        && isr.regions@[1] == (MemRegionSpec {
            kind: RegionKind::StackArgRo,
            base_node: 1,
            len_node: 5,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        })
        && isr.entry_core.rip == isr.entry_rip
        && isr.entry_core.flags == (SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        })
        && (forall|i: int| 0 <= i < 128 ==> #[trigger] isr.entry_core.regs@[i] == (
            if 32 <= i && i < 40 {
                AbsByte::PubExpr { node: 1, byte_idx: (i - 32) as u8 }
            } else {
                AbsByte::Param(i as u8)
            }
        ))
        && (forall|oi: int| 0 <= oi < isr.entry_overrides@.len() ==>
            (#[trigger] isr.entry_overrides@[oi]).region_idx == 1u8)
        && (forall|off: int| 0 <= off && off < 40 ==>
            #[trigger] spec_lookup_override_opt(isr.entry_overrides@, 1u8, off) == (
                if off < 8 {
                    Some(AbsByte::PubExpr { node: 0, byte_idx: off as u8 })
                } else if off < 16 {
                    Some(AbsByte::PubExpr { node: 6, byte_idx: (off - 8) as u8 })
                } else if off < 24 {
                    None
                } else if off < 32 {
                    Some(AbsByte::PubExpr { node: 2, byte_idx: (off - 24) as u8 })
                } else {
                    Some(AbsByte::PubExpr { node: 7, byte_idx: (off - 32) as u8 })
                }
            ))
        && isr.exit_overrides@.len() == 0
        && isr.exit_core.flags == (SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(true),
        })
        && (forall|i: int| 0 <= i < 128 ==> #[trigger] isr.exit_core.regs@[i] == (
            if 32 <= i && i < 40 {
                AbsByte::PubExpr { node: 2, byte_idx: (i - 32) as u8 }
            } else {
                AbsByte::Param(i as u8)
            }
        ))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn check_isr_entry_overrides_exec(eovs: &[TrackedMemByte]) -> (ok: bool)
    ensures
        ok ==> (
            (forall|oi: int| 0 <= oi < eovs@.len() ==> (#[trigger] eovs@[oi]).region_idx == 1u8)
            && (forall|off: int| 0 <= off && off < 40 ==>
                #[trigger] spec_lookup_override_opt(eovs@, 1u8, off) == (
                    if off < 8 {
                        Some(AbsByte::PubExpr { node: 0, byte_idx: off as u8 })
                    } else if off < 16 {
                        Some(AbsByte::PubExpr { node: 6, byte_idx: (off - 8) as u8 })
                    } else if off < 24 {
                        None
                    } else if off < 32 {
                        Some(AbsByte::PubExpr { node: 2, byte_idx: (off - 24) as u8 })
                    } else {
                        Some(AbsByte::PubExpr { node: 7, byte_idx: (off - 32) as u8 })
                    }
                ))
        ),
{
    let eov_len = eovs.len();
    let mut oi: usize = 0;
    while oi < eov_len
        invariant
            0 <= oi <= eov_len,
            eov_len == eovs@.len(),
            forall|k: int| 0 <= k < oi ==> (#[trigger] eovs@[k]).region_idx == 1u8,
        decreases eov_len - oi,
    {
        if eovs[oi].region_idx != 1u8 {
            return false;
        }
        oi += 1;
    }
    proof {
        assert(eovs@.subrange(0, eov_len as int) =~= eovs@);
    }

    let mut off: usize = 0;
    while off < 40
        invariant
            0 <= off <= 40,
            eov_len == eovs@.len(),
            eovs@.subrange(0, eov_len as int) == eovs@,
            forall|o: int| 0 <= o && o < off ==>
                #[trigger] spec_lookup_override_opt(eovs@, 1u8, o) == (
                    if o < 8 {
                        Some(AbsByte::PubExpr { node: 0, byte_idx: o as u8 })
                    } else if o < 16 {
                        Some(AbsByte::PubExpr { node: 6, byte_idx: (o - 8) as u8 })
                    } else if o < 24 {
                        None
                    } else if o < 32 {
                        Some(AbsByte::PubExpr { node: 2, byte_idx: (o - 24) as u8 })
                    } else {
                        Some(AbsByte::PubExpr { node: 7, byte_idx: (o - 32) as u8 })
                    }
                ),
        decreases 40 - off,
    {
        let off_u32 = off as u32;
        if off < 8 {
            let Some(v) = lookup_override_opt_exec(eovs, eov_len, 1, off_u32) else { return false; };
            if !abs_byte_eq_exec(v, AbsByte::PubExpr { node: 0, byte_idx: off as u8 }) { return false; }
        } else if off < 16 {
            let Some(v) = lookup_override_opt_exec(eovs, eov_len, 1, off_u32) else { return false; };
            if !abs_byte_eq_exec(v, AbsByte::PubExpr { node: 6, byte_idx: (off - 8) as u8 }) { return false; }
        } else if off < 24 {
            if lookup_override_opt_exec(eovs, eov_len, 1, off_u32).is_some() { return false; }
        } else if off < 32 {
            let Some(v) = lookup_override_opt_exec(eovs, eov_len, 1, off_u32) else { return false; };
            if !abs_byte_eq_exec(v, AbsByte::PubExpr { node: 2, byte_idx: (off - 24) as u8 }) { return false; }
        } else {
            let Some(v) = lookup_override_opt_exec(eovs, eov_len, 1, off_u32) else { return false; };
            if !abs_byte_eq_exec(v, AbsByte::PubExpr { node: 7, byte_idx: (off - 32) as u8 }) { return false; }
        }
        off += 1;
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn check_isr_header_and_regions_exec(isr: &FuncCert<'_>, isr_scratch_bytes: u32) -> (ok: bool)
    ensures
        ok ==> (
            isr.expected_irq_rip.is_none()
            && isr.isr_frame_region == Some(1u8)
            && isr.num_func_vars == 3u16
            && isr.num_exit_vars == 3u16
            && isr.entry_func_node_len == 8u16
            && isr.func_nodes@.len() == 8
            && isr.ret_addr_node == 0u16
            && isr.func_nodes@[0] == SymNode::Var(0)
            && isr.func_nodes@[1] == SymNode::Var(1)
            && isr.func_nodes@[2] == SymNode::Var(2)
            && isr.func_nodes@[3] == SymNode::Const(isr_scratch_bytes as u64)
            && isr.func_nodes@[4] == (SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: 0u64.wrapping_sub(isr_scratch_bytes as u64),
                mask: u64::MAX,
            })
            && isr.func_nodes@[5] == SymNode::Const(40u64)
            && isr.func_nodes@[6] == SymNode::Const(KERNEL_CS_SEL)
            && isr.func_nodes@[7] == SymNode::Const(KERNEL_SS_SEL)
            && isr.preconditions@.len() == 3
            && isr.preconditions@[0] == (Constraint::RegionValid { base: 4, len: 3 })
            && isr.preconditions@[1] == (Constraint::RegionValid { base: 1, len: 5 })
            && isr.preconditions@[2] == (Constraint::Disjoint { b1: 4, l1: 3, b2: 1, l2: 5 })
            && isr.postconditions@.len() == 0
            && isr.alt_exit.is_none()
            && isr.regions@.len() == 2
            && isr.region_invs@.len() == 0
            && isr.exit_overrides@.len() == 0
            && isr.regions@[0] == (MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: 4,
                len_node: 3,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            })
            && isr.regions@[1] == (MemRegionSpec {
                kind: RegionKind::StackArgRo,
                base_node: 1,
                len_node: 5,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            })
        ),
{
    if isr.expected_irq_rip.is_some()
        || isr.isr_frame_region != Some(1u8)
        || isr.num_func_vars != 3
        || isr.num_exit_vars != 3
        || isr.entry_func_node_len != 8
        || isr.func_nodes.len() != 8
        || isr.ret_addr_node != 0
    {
        return false;
    }
    let neg_scr = 0u64.wrapping_sub(isr_scratch_bytes as u64);
    if !sym_node_eq(isr.func_nodes[0], SymNode::Var(0))
        || !sym_node_eq(isr.func_nodes[1], SymNode::Var(1))
        || !sym_node_eq(isr.func_nodes[2], SymNode::Var(2))
        || !sym_node_eq(isr.func_nodes[3], SymNode::Const(isr_scratch_bytes as u64))
        || !sym_node_eq(isr.func_nodes[4], SymNode::AddrVal { base: Some(1), index: None, scale: 1, disp: neg_scr, mask: u64::MAX })
        || !sym_node_eq(isr.func_nodes[5], SymNode::Const(40u64))
        || !sym_node_eq(isr.func_nodes[6], SymNode::Const(KERNEL_CS_SEL))
        || !sym_node_eq(isr.func_nodes[7], SymNode::Const(KERNEL_SS_SEL))
    {
        return false;
    }
    if isr.preconditions.len() != 3
        || !constraint_eq_exec(isr.preconditions[0], Constraint::RegionValid { base: 4, len: 3 })
        || !constraint_eq_exec(isr.preconditions[1], Constraint::RegionValid { base: 1, len: 5 })
        || !constraint_eq_exec(isr.preconditions[2], Constraint::Disjoint { b1: 4, l1: 3, b2: 1, l2: 5 })
        || isr.postconditions.len() != 0
        || isr.alt_exit.is_some()
        || isr.regions.len() != 2
        || isr.region_invs.len() != 0
        || isr.exit_overrides.len() != 0
    {
        return false;
    }
    let r0 = isr.regions[0];
    let r1 = isr.regions[1];
    if !region_kind_eq_exec(r0.kind, RegionKind::StackFrame)
        || r0.base_node != 4 || r0.len_node != 3
        || !region_default_eq_exec(r0.default_class, RegionDefault::Secret)
        || r0.is_sink || r0.is_dma
        || !region_kind_eq_exec(r1.kind, RegionKind::StackArgRo)
        || r1.base_node != 1 || r1.len_node != 5
        || !region_default_eq_exec(r1.default_class, RegionDefault::Secret)
        || r1.is_sink || r1.is_dma
    {
        return false;
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn check_isr_cores_exec(isr: &FuncCert<'_>) -> (ok: bool)
    ensures
        ok ==> (
            isr.entry_core.rip == isr.entry_rip
            && isr.entry_core.flags == (SymFlags {
                cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                df: AbsFlag::Const(false), if_flag: AbsFlag::Const(false),
            })
            && (forall|i: int| 0 <= i < 128 ==> #[trigger] isr.entry_core.regs@[i] == (
                if 32 <= i && i < 40 { AbsByte::PubExpr { node: 1, byte_idx: (i - 32) as u8 } } else { AbsByte::Param(i as u8) }
            ))
            && isr.exit_core.flags == (SymFlags {
                cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                df: AbsFlag::Const(false), if_flag: AbsFlag::Const(true),
            })
            && (forall|i: int| 0 <= i < 128 ==> #[trigger] isr.exit_core.regs@[i] == (
                if 32 <= i && i < 40 { AbsByte::PubExpr { node: 2, byte_idx: (i - 32) as u8 } } else { AbsByte::Param(i as u8) }
            ))
        ),
{
    let exp_ent_flags = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: AbsFlag::Const(false), if_flag: AbsFlag::Const(false),
    };
    let exp_ext_flags = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: AbsFlag::Const(false), if_flag: AbsFlag::Const(true),
    };
    let mut exp_ent_regs = [AbsByte::Secret; 128];
    let mut exp_ext_regs = [AbsByte::Secret; 128];
    let mut ri: usize = 0;
    while ri < 128
        invariant
            0 <= ri <= 128,
            forall|k: int| 0 <= k < ri ==>
                #[trigger] exp_ent_regs@[k] == (if 32 <= k && k < 40 { AbsByte::PubExpr { node: 1, byte_idx: (k - 32) as u8 } } else { AbsByte::Param(k as u8) }),
            forall|k: int| 0 <= k < ri ==>
                #[trigger] exp_ext_regs@[k] == (if 32 <= k && k < 40 { AbsByte::PubExpr { node: 2, byte_idx: (k - 32) as u8 } } else { AbsByte::Param(k as u8) }),
        decreases 128 - ri,
    {
        if ri >= 32 && ri < 40 {
            exp_ent_regs[ri] = AbsByte::PubExpr { node: 1, byte_idx: (ri - 32) as u8 };
            exp_ext_regs[ri] = AbsByte::PubExpr { node: 2, byte_idx: (ri - 32) as u8 };
        } else {
            exp_ent_regs[ri] = AbsByte::Param(ri as u8);
            exp_ext_regs[ri] = AbsByte::Param(ri as u8);
        }
        ri += 1;
    }
    let exp_ent_core = SymCoreState { regs: exp_ent_regs, flags: exp_ent_flags, rip: isr.entry_rip };
    let exp_ext_core = SymCoreState { regs: exp_ext_regs, flags: exp_ext_flags, rip: isr.exit_core.rip };
    if !sym_core_eq_exec(&isr.entry_core, &exp_ent_core)
        || !sym_core_eq_exec(&isr.exit_core, &exp_ext_core)
    {
        return false;
    }
    proof {
        assert forall|i: int| 0 <= i < 128 implies #[trigger] isr.entry_core.regs@[i] == (
            if 32 <= i && i < 40 { AbsByte::PubExpr { node: 1, byte_idx: (i - 32) as u8 } } else { AbsByte::Param(i as u8) }
        ) by {
            assert(exp_ent_core.regs@[i] == exp_ent_regs@[i]);
        };
        assert forall|i: int| 0 <= i < 128 implies #[trigger] isr.exit_core.regs@[i] == (
            if 32 <= i && i < 40 { AbsByte::PubExpr { node: 2, byte_idx: (i - 32) as u8 } } else { AbsByte::Param(i as u8) }
        ) by {
            assert(exp_ent_regs@[i] == exp_ent_regs@[i]);
            assert(exp_ext_core.regs@[i] == exp_ext_regs@[i]);
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn check_isr_func_shape_exec(isr: &FuncCert<'_>, isr_scratch_bytes: u32) -> (ok: bool)
    ensures
        ok ==> spec_isr_func_shape_ok(*isr, isr_scratch_bytes),
{
    if isr.uses_simd
        || !check_isr_header_and_regions_exec(isr, isr_scratch_bytes)
        || !check_isr_cores_exec(isr)
        || !check_isr_entry_overrides_exec(isr.entry_overrides)
    {
        return false;
    }
    proof {
        reveal(spec_isr_func_shape_ok);
    }
    true
}


pub(crate) fn sym_core_eq_exec(a: &SymCoreState, b: &SymCoreState) -> (eq: bool)
    ensures
        eq == (*a == *b),
{
    if a.rip != b.rip
        || !abs_flag_eq_exec(a.flags.cf, b.flags.cf)
        || !abs_flag_eq_exec(a.flags.pf, b.flags.pf)
        || !abs_flag_eq_exec(a.flags.af, b.flags.af)
        || !abs_flag_eq_exec(a.flags.zf, b.flags.zf)
        || !abs_flag_eq_exec(a.flags.sf, b.flags.sf)
        || !abs_flag_eq_exec(a.flags.of, b.flags.of)
        || !abs_flag_eq_exec(a.flags.df, b.flags.df)
        || !abs_flag_eq_exec(a.flags.if_flag, b.flags.if_flag)
    {
        return false;
    }
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            forall|k: int| 0 <= k < i ==> a.regs@[k] == b.regs@[k],
        decreases 128 - i,
    {
        if !abs_byte_eq_exec(a.regs[i], b.regs[i]) {
            return false;
        }
        i += 1;
    }
    proof {
        if *a != *b {
            assert(a.regs@ =~= b.regs@);
            assert(a.regs == b.regs);
        }
    }
    true
}

pub fn check_func_wf_exec(
    func: &FuncCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
) -> (ok: bool)
    requires
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        ok ==> spec_func_wf(*func, rdata_base, rdata@),
{
    let fn_len = func.func_nodes.len();
    let efn_len = func.entry_func_node_len as usize;
    if func.blocks.len() == 0
        || func.num_func_vars > func.num_exit_vars
        || func.num_exit_vars > 1024
        || efn_len > fn_len
        || (func.ret_addr_node as usize) >= efn_len
    {
        return false;
    }
    if !check_nodes_prefix_wf(func.func_nodes, efn_len, func.num_func_vars)
        || !check_nodes_wf(func.func_nodes, func.num_exit_vars)
    {
        return false;
    }
    if !check_func_regions_valid(func, rdata_base, rdata) {
        return false;
    }
    if !check_constraints_wf(func.postconditions, fn_len)
        || !check_abs_regs_wf(&func.entry_core.regs, efn_len)
        || !check_sym_flags_wf(func.entry_core.flags, efn_len)
        || func.entry_core.rip != func.entry_rip
        || !check_overrides_wf(func.entry_overrides, func.regions.len(), efn_len)
        || !check_abs_regs_wf(&func.exit_core.regs, fn_len)
        || !check_sym_flags_wf(func.exit_core.flags, fn_len)
        || !check_overrides_wf(func.exit_overrides, func.regions.len(), fn_len)
    {
        return false;
    }
    proof {
        lemma_overrides_wf_monotone(func.entry_overrides@, func.regions@.len() as int, efn_len as int, 65536);
        lemma_overrides_wf_monotone(func.exit_overrides@, func.regions@.len() as int, fn_len as int, 65536);
        assert(func.entry_overrides@.subrange(0, func.entry_overrides@.len() as int) =~= func.entry_overrides@);
        assert(func.exit_overrides@.subrange(0, func.exit_overrides@.len() as int) =~= func.exit_overrides@);
    }
    if !check_overrides_default_compat(func.regions, func.entry_overrides, func.entry_overrides.len())
        || !check_overrides_default_compat(func.regions, func.exit_overrides, func.exit_overrides.len())
    {
        return false;
    }
    if let Some(alt) = func.alt_exit {
        if !check_constraints_wf(alt.postconditions, fn_len)
            || !check_abs_regs_wf(&alt.exit_core.regs, fn_len)
            || !check_sym_flags_wf(alt.exit_core.flags, fn_len)
            || !check_overrides_wf(alt.exit_overrides, func.regions.len(), fn_len)
        {
            return false;
        }
        proof {
            lemma_overrides_wf_monotone(alt.exit_overrides@, func.regions@.len() as int, fn_len as int, 65536);
            assert(alt.exit_overrides@.subrange(0, alt.exit_overrides@.len() as int) =~= alt.exit_overrides@);
        }
        if !check_overrides_default_compat(func.regions, alt.exit_overrides, alt.exit_overrides.len()) {
            return false;
        }
    }

    if !func.uses_simd {
        if func.block_entry_ymms.len() != 0 || func.exit_ymm.is_some() {
            return false;
        }
    } else {
        if func.block_entry_ymms.len() != func.blocks.len() {
            return false;
        }
        let Some(ref ex_y) = func.exit_ymm else {
            return false;
        };
        if !crate::symbolic::simd::check_simd_entry_ymm(&func.block_entry_ymms[0])
            || !crate::symbolic::simd::check_simd_ret_zero_residue(ex_y)
        {
            return false;
        }
        let mut yi: usize = 0;
        while yi < func.blocks.len()
            invariant
                0 <= yi <= func.blocks@.len(),
                func.block_entry_ymms@.len() == func.blocks@.len(),
                forall|k: int| 0 <= k < yi ==>
                    #[trigger] crate::symbolic::simd::spec_abs_ymm_wf(
                        func.block_entry_ymms@[k].bytes@,
                        func.blocks@[k].entry_node_len as int,
                    ),
            decreases func.blocks@.len() - yi,
        {
            if !crate::symbolic::simd::check_abs_ymm_wf(
                &func.block_entry_ymms[yi],
                func.blocks[yi].entry_node_len as usize,
            ) {
                return false;
            }
            yi += 1;
        }
    }

    // Check `blocks[0]` matches `func` entry signature.
    let b0 = &func.blocks[0];
    if b0.num_entry_vars != func.num_func_vars
        || (b0.entry_node_len as usize) != efn_len
        || (b0.num_entry_assumptions as usize) != func.preconditions.len()
        || (b0.num_entry_assumptions as usize) > b0.assumptions.len()
        || !sym_core_eq_exec(&b0.entry_core, &func.entry_core)
        || b0.entry_overrides.len() != func.entry_overrides.len()
    {
        return false;
    }
    let mut ci: usize = 0;
    while ci < func.preconditions.len()
        invariant
            0 <= ci <= func.preconditions@.len(),
            (b0.num_entry_assumptions as usize) == func.preconditions@.len(),
            (b0.num_entry_assumptions as usize) <= b0.assumptions@.len(),
            forall|k: int| 0 <= k < ci ==> #[trigger] b0.assumptions@[k] == func.preconditions@[k],
        decreases func.preconditions@.len() - ci,
    {
        if !constraint_eq_exec(b0.assumptions[ci], func.preconditions[ci]) {
            return false;
        }
        ci += 1;
    }
    let mut oi: usize = 0;
    while oi < func.entry_overrides.len()
        invariant
            0 <= oi <= func.entry_overrides@.len(),
            b0.entry_overrides@.len() == func.entry_overrides@.len(),
            forall|k: int| 0 <= k < oi ==> #[trigger] b0.entry_overrides@[k] == func.entry_overrides@[k],
        decreases func.entry_overrides@.len() - oi,
    {
        let x = b0.entry_overrides[oi];
        let y = func.entry_overrides[oi];
        if x.region_idx != y.region_idx || x.off != y.off || !abs_byte_eq_exec(x.val, y.val) {
            return false;
        }
        oi += 1;
    }
    proof {
        assert(b0.assumptions@.subrange(0, b0.num_entry_assumptions as int) =~= func.preconditions@);
        assert(b0.entry_overrides@ =~= func.entry_overrides@);
    }

    let mut bi: usize = 0;
    while bi < func.blocks.len()
        invariant
            0 <= bi <= func.blocks@.len(),
            forall|k: int| 0 <= k < bi ==> spec_block_header_wf(*func, #[trigger] func.blocks@[k]),
        decreases func.blocks@.len() - bi,
    {
        if !check_block_header_exec(func, &func.blocks[bi]) {
            return false;
        }
        bi += 1;
    }

    if let Some(fr) = func.isr_frame_region {
        let fr_u = fr as usize;
        if fr_u >= func.regions.len() {
            return false;
        }
        let f_reg = func.regions[fr_u];
        if !region_kind_eq_exec(f_reg.kind, RegionKind::StackArgRo)
            || (f_reg.len_node as usize) >= fn_len
            || !sym_node_eq(func.func_nodes[f_reg.len_node as usize], SymNode::Const(40u64))
            || func.expected_irq_rip.is_some()
        {
            return false;
        }
    }
    true
}

/// Pure bundle validity specification parameterized by `single_trace` (`false` = M1/M3, `true` = M2).


// ============================================================================
// 1. M3 Relational Entry/Exit State, Function WF, and Soundness Contracts
// ============================================================================

/// M3 basic-block entry relational state, promoting `m3_block.entry_pub_ranges`.
pub open spec fn spec_m3_block_entry_rel(func: FuncCert<'_>, block: BlockCert<'_>, m3_block: M3BlockCert<'_>, env: PubEnv, ) -> SpecRelState {
    spec_with_pub_ranges(
        block.nodes@,
        func.regions@,
        m3_block.entry_pub_ranges@,
        env,
        spec_block_entry_rel(func, block, env),
    )
}

/// M3 function entry relational state, promoting `m3_func.entry_pub_ranges`.
pub open spec fn spec_m3_func_entry_rel(func: FuncCert<'_>, m3_func: M3FuncCert<'_>, env: PubEnv, ) -> SpecRelState {
    spec_with_pub_ranges(
        func.func_nodes@,
        func.regions@,
        m3_func.entry_pub_ranges@,
        env,
        spec_func_entry_rel(func, env),
    )
}

/// Selects primary (`false`) or alternate (`true`) M3 exit public memory ranges.
pub open spec fn spec_m3_func_exit_pub_ranges(
    m3_func: M3FuncCert<'_>,
    use_alt: bool,
) -> Seq<PubMemRange> {
    if use_alt {
        m3_func.alt_exit_pub_ranges@
    } else {
        m3_func.exit_pub_ranges@
    }
}

/// M3 function exit relational state for primary (`false`) or alternate (`true`) variant.
pub open spec fn spec_m3_func_exit_rel_k(func: FuncCert<'_>, m3_func: M3FuncCert<'_>, use_alt: bool, env: PubEnv, ) -> SpecRelState {
    spec_with_pub_ranges(
        func.func_nodes@,
        func.regions@,
        spec_m3_func_exit_pub_ranges(m3_func, use_alt),
        env,
        spec_func_exit_rel_k(func, use_alt, env),
    )
}

/// Ensures no override touches `AbsByte::Param(_)` on any region referenced by `prs`.
pub open spec fn spec_no_param_ov_on_pub_ranges(
    overrides: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
) -> bool {
    forall|oi: int, pj: int|
        0 <= oi < overrides.len()
            && 0 <= pj < prs.len()
            && (#[trigger] overrides[oi]).region_idx == (#[trigger] prs[pj]).region_idx
        ==> (match overrides[oi].val {
            AbsByte::Param(_) | AbsByte::CallerXmm(_) => false,
            _ => true,
        })
}

/// Executable check for `spec_no_param_ov_on_pub_ranges` over slice `prs`.
pub(crate) fn check_no_param_ov_on_pub_range_slice_exec(
    overrides: &[TrackedMemByte],
    ov_len: usize,
    prs: &[PubMemRange],
) -> (ok: bool)
    requires
        ov_len <= overrides@.len(),
    ensures
        ok ==> spec_no_param_ov_on_pub_ranges(overrides@.subrange(0, ov_len as int), prs@),
{
    if prs.len() == 0 {
        return true;
    }
    let ghost ov_sub = overrides@.subrange(0, ov_len as int);
    let mut oi: usize = 0;
    while oi < ov_len
        invariant
            0 <= oi <= ov_len,
            ov_len <= overrides@.len(),
            ov_sub == overrides@.subrange(0, ov_len as int),
            forall|k: int, pj: int|
                0 <= k < oi
                    && 0 <= pj < prs@.len()
                    && (#[trigger] ov_sub[k]).region_idx == (#[trigger] prs@[pj]).region_idx
                ==> (match ov_sub[k].val {
                    AbsByte::Param(_) | AbsByte::CallerXmm(_) => false,
                    _ => true,
                }),
        decreases ov_len - oi,
    {
        let ov = overrides[oi];
        if matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_)) {
            let mut pj: usize = 0;
            while pj < prs.len()
                invariant
                    0 <= pj <= prs@.len(),
                    forall|q: int| 0 <= q < pj ==> ov.region_idx != (#[trigger] prs@[q]).region_idx,
                decreases prs@.len() - pj,
            {
                if prs[pj].region_idx == ov.region_idx {
                    return false;
                }
                pj += 1;
            }
        }
        oi += 1;
    }
    true
}

fn pub_mem_range_eq_exec(a: PubMemRange, b: PubMemRange) -> (eq: bool)
    ensures
        eq ==> a == b,
{
    a.region_idx == b.region_idx && a.off_node == b.off_node && a.len_node == b.len_node
}

/// Well-formedness specification pairing `m3_func` with `func`.
pub open spec fn spec_m3_func_wf(func: FuncCert<'_>, m3_func: M3FuncCert<'_>) -> bool {
    func.regions@.len() <= MAX_M3_REGIONS
        && m3_func.blocks@.len() == func.blocks@.len()
        && m3_func.entry_pub_ranges@.len() <= MAX_PUB_RANGES
        && spec_pub_ranges_wf(m3_func.entry_pub_ranges@, func.regions@, func.entry_func_node_len as int)
        && spec_no_param_ov_on_pub_ranges(func.entry_overrides@, m3_func.entry_pub_ranges@)
        && m3_func.exit_pub_ranges@.len() <= MAX_PUB_RANGES
        && spec_pub_ranges_wf(m3_func.exit_pub_ranges@, func.regions@, func.func_nodes@.len() as int)
        && spec_no_param_ov_on_pub_ranges(func.exit_overrides@, m3_func.exit_pub_ranges@)
        && (match func.alt_exit {
            None =>
                m3_func.alt_exit_pub_ranges@.len() == 0
                && m3_func.alt_exit_untouched_regions == 0u64,
            Some(alt) =>
                m3_func.alt_exit_pub_ranges@.len() <= MAX_PUB_RANGES
                && spec_pub_ranges_wf(m3_func.alt_exit_pub_ranges@, func.regions@, func.func_nodes@.len() as int)
                && spec_no_param_ov_on_pub_ranges(alt.exit_overrides@, m3_func.alt_exit_pub_ranges@)
                && spec_untouched_mask_wf(m3_func.alt_exit_untouched_regions, func.regions@),
        })
        && (func.blocks@.len() >= 1 ==> m3_func.blocks@[0].entry_pub_ranges@ == m3_func.entry_pub_ranges@)
        && (forall|bi: int| 0 <= bi < func.blocks@.len() ==> ({
            let b = func.blocks@[bi];
            let mb = #[trigger] m3_func.blocks@[bi];
            mb.entry_pub_ranges@.len() <= MAX_PUB_RANGES
                && spec_pub_ranges_wf(mb.entry_pub_ranges@, func.regions@, b.entry_node_len as int)
                && spec_no_param_ov_on_pub_ranges(b.entry_overrides@, mb.entry_pub_ranges@)
                && mb.inst_certs@.len() == b.inst_hints@.len()
                && spec_untouched_mask_wf(mb.entry_untouched_regions, func.regions@)
        }))
}

/// Checks `spec_m3_func_wf(func, m3_func)`.
pub fn check_m3_func_wf_exec(func: &FuncCert<'_>, m3_func: &M3FuncCert<'_>) -> (ok: bool)
    requires
        func.blocks@.len() >= 1,
        (func.entry_func_node_len as nat) <= func.func_nodes@.len(),
        forall|bi: int| 0 <= bi < func.blocks@.len() ==>
            (#[trigger] func.blocks@[bi].entry_node_len as nat) <= func.blocks@[bi].nodes@.len(),
    ensures
        ok ==> spec_m3_func_wf(*func, *m3_func),
{
    if func.regions.len() > MAX_M3_REGIONS || m3_func.blocks.len() != func.blocks.len() {
        return false;
    }
    if m3_func.entry_pub_ranges.len() > MAX_PUB_RANGES
        || !check_pub_ranges_wf(m3_func.entry_pub_ranges, func.regions, func.entry_func_node_len as usize)
        || !check_no_param_ov_on_pub_range_slice_exec(
            func.entry_overrides, func.entry_overrides.len(), m3_func.entry_pub_ranges,
        )
    {
        return false;
    }
    proof {
        assert(func.entry_overrides@.subrange(0, func.entry_overrides@.len() as int) =~= func.entry_overrides@);
    }
    if m3_func.exit_pub_ranges.len() > MAX_PUB_RANGES
        || !check_pub_ranges_wf(m3_func.exit_pub_ranges, func.regions, func.func_nodes.len())
        || !check_no_param_ov_on_pub_range_slice_exec(
            func.exit_overrides, func.exit_overrides.len(), m3_func.exit_pub_ranges,
        )
    {
        return false;
    }
    proof {
        assert(func.exit_overrides@.subrange(0, func.exit_overrides@.len() as int) =~= func.exit_overrides@);
    }
    match func.alt_exit {
        None => {
            if m3_func.alt_exit_pub_ranges.len() != 0
                || m3_func.alt_exit_untouched_regions != 0u64
            {
                return false;
            }
        }
        Some(alt) => {
            if m3_func.alt_exit_pub_ranges.len() > MAX_PUB_RANGES
                || !check_pub_ranges_wf(m3_func.alt_exit_pub_ranges, func.regions, func.func_nodes.len())
                || !check_no_param_ov_on_pub_range_slice_exec(
                    alt.exit_overrides, alt.exit_overrides.len(), m3_func.alt_exit_pub_ranges,
                )
                || !check_untouched_mask_wf_exec(m3_func.alt_exit_untouched_regions, func.regions)
            {
                return false;
            }
            proof {
                assert(alt.exit_overrides@.subrange(0, alt.exit_overrides@.len() as int) =~= alt.exit_overrides@);
            }
        }
    }
    let b0_prs = m3_func.blocks[0].entry_pub_ranges;
    if b0_prs.len() != m3_func.entry_pub_ranges.len() {
        return false;
    }
    let mut ri: usize = 0;
    while ri < b0_prs.len()
        invariant
            0 <= ri <= b0_prs@.len(),
            b0_prs@.len() == m3_func.entry_pub_ranges@.len(),
            b0_prs@ == m3_func.blocks@[0].entry_pub_ranges@,
            forall|k: int| 0 <= k < ri ==> #[trigger] b0_prs@[k] == m3_func.entry_pub_ranges@[k],
        decreases b0_prs@.len() - ri,
    {
        if !pub_mem_range_eq_exec(b0_prs[ri], m3_func.entry_pub_ranges[ri]) {
            return false;
        }
        ri += 1;
    }
    proof {
        assert(m3_func.blocks@[0].entry_pub_ranges@ =~= m3_func.entry_pub_ranges@);
    }

    let mut bi: usize = 0;
    while bi < func.blocks.len()
        invariant
            0 <= bi <= func.blocks@.len(),
            m3_func.blocks@.len() == func.blocks@.len(),
            forall|k: int| 0 <= k < func.blocks@.len() ==>
                (#[trigger] func.blocks@[k].entry_node_len as nat) <= func.blocks@[k].nodes@.len(),
            forall|k: int| 0 <= k < bi ==> ({
                let b = func.blocks@[k];
                let mb = #[trigger] m3_func.blocks@[k];
                mb.entry_pub_ranges@.len() <= MAX_PUB_RANGES
                    && spec_pub_ranges_wf(mb.entry_pub_ranges@, func.regions@, b.entry_node_len as int)
                    && spec_no_param_ov_on_pub_ranges(b.entry_overrides@, mb.entry_pub_ranges@)
                    && mb.inst_certs@.len() == b.inst_hints@.len()
                    && spec_untouched_mask_wf(mb.entry_untouched_regions, func.regions@)
            }),
        decreases func.blocks@.len() - bi,
    {
        let b = &func.blocks[bi];
        let mb = &m3_func.blocks[bi];
        if mb.entry_pub_ranges.len() > MAX_PUB_RANGES
            || mb.inst_certs.len() != b.inst_hints.len()
            || !check_pub_ranges_wf(mb.entry_pub_ranges, func.regions, b.entry_node_len as usize)
            || !check_no_param_ov_on_pub_range_slice_exec(
                b.entry_overrides, b.entry_overrides.len(), mb.entry_pub_ranges,
            )
            || !check_untouched_mask_wf_exec(mb.entry_untouched_regions, func.regions)
        {
            return false;
        }
        proof {
            assert(b.entry_overrides@.subrange(0, b.entry_overrides@.len() as int) =~= b.entry_overrides@);
        }
        bi += 1;
    }
    true
}

/// Proves `spec_addr_in_pub_ranges` invariance across two DAGs sharing a WF prefix and agreeing on prefix variables.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) proof fn lemma_pub_ranges_prefix_env_eq(
    prefix_nodes: Seq<SymNode>,
    num_prefix_vars: nat,
    full1: Seq<SymNode>,
    full2: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
)
    requires
        prefix_nodes.len() <= full1.len(),
        prefix_nodes.len() <= full2.len(),
        full1.subrange(0, prefix_nodes.len() as int) == prefix_nodes,
        full2.subrange(0, prefix_nodes.len() as int) == prefix_nodes,
        spec_nodes_wf(prefix_nodes, num_prefix_vars as int),
        spec_regions_wf(regions, prefix_nodes.len() as int),
        spec_pub_ranges_wf(prs, regions, prefix_nodes.len() as int),
        env1.vars.len() >= num_prefix_vars,
        env2.vars.len() >= num_prefix_vars,
        forall|v: int| 0 <= v < num_prefix_vars ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_addr_in_pub_ranges(full1, regions, prs, env1, a)
            == spec_addr_in_pub_ranges(full2, regions, prs, env2, a),
{
    reveal(spec_addr_in_pub_ranges);
    assert forall|j: int| 0 <= j < prs.len() implies
        spec_addr_in_pub_range(full1, regions, #[trigger] prs[j], env1, a)
            == spec_addr_in_pub_range(full2, regions, prs[j], env2, a)
    by {
        let pr = prs[j];
        assert(spec_pub_range_wf(pr, regions, prefix_nodes.len() as int));
        let r = pr.region_idx as int;
        assert(spec_region_wf(regions[r], prefix_nodes.len() as int));
        lemma_eval_node_prefix(prefix_nodes, full1, regions[r].base_node as nat, env1);
        lemma_eval_node_prefix(prefix_nodes, full2, regions[r].base_node as nat, env2);
        lemma_eval_node_env_prefix(prefix_nodes, num_prefix_vars, regions[r].base_node as nat, env1, env2);
        lemma_eval_node_prefix(prefix_nodes, full1, regions[r].len_node as nat, env1);
        lemma_eval_node_prefix(prefix_nodes, full2, regions[r].len_node as nat, env2);
        lemma_eval_node_env_prefix(prefix_nodes, num_prefix_vars, regions[r].len_node as nat, env1, env2);
        lemma_eval_node_prefix(prefix_nodes, full1, pr.off_node as nat, env1);
        lemma_eval_node_prefix(prefix_nodes, full2, pr.off_node as nat, env2);
        lemma_eval_node_env_prefix(prefix_nodes, num_prefix_vars, pr.off_node as nat, env1, env2);
        lemma_eval_node_prefix(prefix_nodes, full1, pr.len_node as nat, env1);
        lemma_eval_node_prefix(prefix_nodes, full2, pr.len_node as nat, env2);
        lemma_eval_node_env_prefix(prefix_nodes, num_prefix_vars, pr.len_node as nat, env1, env2);
    };
}

/// Proves `spec_addr_in_region_mask` (and thus `spec_untouched_mem_holds`) invariance across
/// two DAGs sharing a WF prefix and agreeing on prefix variables.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) proof fn lemma_untouched_mask_prefix_env_eq(
    prefix_nodes: Seq<SymNode>,
    num_prefix_vars: nat,
    full1: Seq<SymNode>,
    full2: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    mask: u64,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
)
    requires
        prefix_nodes.len() <= full1.len(),
        prefix_nodes.len() <= full2.len(),
        full1.subrange(0, prefix_nodes.len() as int) == prefix_nodes,
        full2.subrange(0, prefix_nodes.len() as int) == prefix_nodes,
        spec_nodes_wf(prefix_nodes, num_prefix_vars as int),
        spec_regions_wf(regions, prefix_nodes.len() as int),
        env1.vars.len() >= num_prefix_vars,
        env2.vars.len() >= num_prefix_vars,
        forall|v: int| 0 <= v < num_prefix_vars ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_addr_in_region_mask(full1, regions, mask, env1, a)
            == spec_addr_in_region_mask(full2, regions, mask, env2, a),
{
    if spec_addr_in_region_mask(full1, regions, mask, env1, a) {
        let r = choose|r: int|
            0 <= r < regions.len()
            && spec_mask_has_region(mask, r)
            && spec_region_contains(
                spec_region_base(full1, #[trigger] regions[r], env1),
                spec_region_len(full1, regions[r], env1),
                a,
            );
        assert(spec_region_wf(regions[r], prefix_nodes.len() as int));
        lemma_eval_node_prefix(prefix_nodes, full1, regions[r].base_node as nat, env1);
        lemma_eval_node_prefix(prefix_nodes, full2, regions[r].base_node as nat, env2);
        lemma_eval_node_env_prefix(prefix_nodes, num_prefix_vars, regions[r].base_node as nat, env1, env2);
        lemma_eval_node_prefix(prefix_nodes, full1, regions[r].len_node as nat, env1);
        lemma_eval_node_prefix(prefix_nodes, full2, regions[r].len_node as nat, env2);
        lemma_eval_node_env_prefix(prefix_nodes, num_prefix_vars, regions[r].len_node as nat, env1, env2);
    }
    if spec_addr_in_region_mask(full2, regions, mask, env2, a) {
        let r = choose|r: int|
            0 <= r < regions.len()
            && spec_mask_has_region(mask, r)
            && spec_region_contains(
                spec_region_base(full2, #[trigger] regions[r], env2),
                spec_region_len(full2, regions[r], env2),
                a,
            );
        assert(spec_region_wf(regions[r], prefix_nodes.len() as int));
        lemma_eval_node_prefix(prefix_nodes, full1, regions[r].base_node as nat, env1);
        lemma_eval_node_prefix(prefix_nodes, full2, regions[r].base_node as nat, env2);
        lemma_eval_node_env_prefix(prefix_nodes, num_prefix_vars, regions[r].base_node as nat, env1, env2);
        lemma_eval_node_prefix(prefix_nodes, full1, regions[r].len_node as nat, env1);
        lemma_eval_node_prefix(prefix_nodes, full2, regions[r].len_node as nat, env2);
        lemma_eval_node_env_prefix(prefix_nodes, num_prefix_vars, regions[r].len_node as nat, env1, env2);
    }
}

/// Proves M3 function entry equals `blocks[0]` entry (modulo `irq_handler_rip`).
#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub proof fn lemma_m3_func_entry_eq_block0_entry(
    func: FuncCert<'_>,
    m3_func: M3FuncCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_m3_func_wf(func, m3_func),
        env.vars.len() >= (func.num_func_vars as nat),
        spec_regions_env_valid(func.func_nodes@, func.regions@, rdata_base, rdata, env),
    ensures
        spec_all_constraints_hold(
            func.blocks@[0].nodes@,
            func.blocks@[0].assumptions@.subrange(0, func.blocks@[0].num_entry_assumptions as int),
            env,
        ) == spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_regions_env_valid(func.blocks@[0].nodes@, func.regions@, rdata_base, rdata, env),
        !func.uses_simd ==> spec_m3_block_entry_rel(func, func.blocks@[0], m3_func.blocks@[0], env)
            == (SpecRelState { irq_handler_rip: None, ..spec_m3_func_entry_rel(func, m3_func, env) }),
        forall|pe: Seq<u8>, s: SpecConcreteState|
            #[trigger] rel_matches(spec_m3_func_entry_rel(func, m3_func, env), pe, s)
            ==> rel_matches(spec_m3_block_entry_rel(func, func.blocks@[0], m3_func.blocks@[0], env), pe, s)
                && spec_expected_irq_matches(func, s),
        forall|s: SpecConcreteState|
            #[trigger] spec_region_invs_hold(func.blocks@[0].nodes@, func.regions@, func.region_invs@, env, s)
                == spec_func_region_invs_hold(func, env, s),
{
    lemma_func_entry_eq_block0_entry(func, rdata_base, rdata, env);
    let b0 = func.blocks@[0];
    let mb0 = m3_func.blocks@[0];
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    assert(spec_block_header_wf(func, b0));
    assert(func.func_nodes@.subrange(0, entry_fn.len() as int) =~= entry_fn);
    assert(b0.nodes@.subrange(0, entry_fn.len() as int) =~= entry_fn);
    let r_fn = spec_func_entry_rel(func, env);
    let r_b0 = spec_block_entry_rel(func, b0, env);
    let mr_fn = spec_m3_func_entry_rel(func, m3_func, env);
    let mr_b0 = spec_m3_block_entry_rel(func, b0, mb0, env);
    if !func.uses_simd {
        assert(r_b0 == (SpecRelState { irq_handler_rip: None, ..r_fn }));
    } else {
        assert(r_b0.regs == r_fn.regs);
        assert(r_b0.flags == r_fn.flags);
        assert(r_b0.if_flag == r_fn.if_flag);
        assert(r_b0.rip == r_fn.rip);
        assert(r_b0.irq_handler_rip.is_none());
        assert(r_b0.mem_readable == r_fn.mem_readable);
        assert(r_b0.mem_writable == r_fn.mem_writable);
        assert(r_b0.mem_sink == r_fn.mem_sink);
        assert(r_b0.mem_dma == r_fn.mem_dma);
        assert(r_b0.mem == r_fn.mem);
        assert(r_b0.ymm.is_none());
    }
    assert(mb0.entry_pub_ranges@ == m3_func.entry_pub_ranges@);
    assert forall|a: u64| #[trigger] mr_b0.mem[a] == mr_fn.mem[a] by {
        lemma_all_u64_contains(a);
        lemma_pub_ranges_prefix_env_eq(
            entry_fn,
            func.num_func_vars as nat,
            func.func_nodes@,
            b0.nodes@,
            func.regions@,
            m3_func.entry_pub_ranges@,
            env,
            env,
            a,
        );
    };
    assert(mr_b0.mem =~= mr_fn.mem);
    if !func.uses_simd {
        assert(mr_b0 == (SpecRelState { irq_handler_rip: None, ..mr_fn }));
    } else {
        assert(mr_b0.regs == mr_fn.regs);
        assert(mr_b0.flags == mr_fn.flags);
        assert(mr_b0.if_flag == mr_fn.if_flag);
        assert(mr_b0.rip == mr_fn.rip);
        assert(mr_b0.irq_handler_rip.is_none());
        assert(mr_b0.mem_readable == mr_fn.mem_readable);
        assert(mr_b0.mem_writable == mr_fn.mem_writable);
        assert(mr_b0.mem_sink == mr_fn.mem_sink);
        assert(mr_b0.mem_dma == mr_fn.mem_dma);
        assert(mr_b0.ymm.is_none());
    }
    assert forall|pe: Seq<u8>, s: SpecConcreteState|
        #[trigger] rel_matches(mr_fn, pe, s)
        implies rel_matches(mr_b0, pe, s) && spec_expected_irq_matches(func, s)
    by {};
}

/// Post-call / post-ISR return continuation property for M3 basic blocks.
pub open spec fn spec_m3_call_return_continues(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    caller_untouched: u64,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_cal_ret: SpecConcreteState,
    s2_cal_ret: SpecConcreteState,
) -> bool {
    let s1_res = SpecConcreteState {
        mem_readable: s1_m.mem_readable,
        mem_writable: s1_m.mem_writable,
        mem_sink: s1_m.mem_sink,
        ..s1_cal_ret
    };
    let s2_res = SpecConcreteState {
        mem_readable: s2_m.mem_readable,
        mem_writable: s2_m.mem_writable,
        mem_sink: s2_m.mem_sink,
        ..s2_cal_ret
    };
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
        && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), caller_untouched)
        && spec_untouched_mem_holds(
            func.blocks@[next_b].nodes@,
            func.regions@,
            spec_eff_m3_untouched(m3_func_opt, next_b),
            next_env,
            s1_m,
            s1_res,
        )
        && spec_untouched_mem_holds(
            func.blocks@[next_b].nodes@,
            func.regions@,
            spec_eff_m3_untouched(m3_func_opt, next_b),
            next_env,
            s2_m,
            s2_res,
        )
        && #[trigger] rel_matches(
            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
            param_env1,
            s1_res,
        )
        && rel_matches(
            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
            param_env2,
            s2_res,
        )
        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_res)
        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_res)
}

/// Caller parameter environment passed to `callee`: for scalar callees, strictly `s.regs`
/// (`128` bytes); for `uses_simd == true` leaves, `s.regs` concatenated with `XMM6..XMM15[127:0]`
/// (`288` bytes) so `SecByte::CallerXmm(slot)` binds to the caller's preserved vector state.
pub open spec fn spec_callee_param_env(callee: FuncCert<'_>, s: SpecConcreteState) -> Seq<u8> {
    if callee.uses_simd {
        s.regs.add(crate::isa::simd::spec_xmm6_15_bytes(s.ymm))
    } else {
        s.regs
    }
}

/// M3 relational call-entry + return-continuation contract for witness environment `env_cal`.
pub open spec fn spec_m3_call_witness_valid(
    func: FuncCert<'_>,
    m3_func_opt: Option<M3FuncCert<'_>>,
    callee: FuncCert<'_>,
    m3_callee_opt: Option<M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    caller_untouched: u64,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    env_cal: PubEnv,
) -> bool {
    let fallthrough = spec_eval_node(callee.func_nodes@, callee.ret_addr_node as nat, env_cal);
    let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee_opt, 0, env_cal);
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
    callee.blocks@.len() >= 1
    && spec_m3_func_opt_has_b0(m3_callee_opt)
    && env_cal.vars.len() >= (callee.blocks@[0].num_entry_vars as nat)
    && env_cal.pub_mem == env.pub_mem
    && spec_all_constraints_hold(callee.func_nodes@, callee.preconditions@, env_cal)
    && spec_all_constraints_hold(
        callee.blocks@[0].nodes@,
        callee.blocks@[0].assumptions@.subrange(0, callee.blocks@[0].num_entry_assumptions as int),
        env_cal,
    )
    && spec_regions_env_valid(callee.blocks@[0].nodes@, callee.regions@, rdata_base, rdata, env_cal)
    && spec_perm_substate(s1_cal_in, s1_m)
    && spec_perm_substate(s2_cal_in, s2_m)
    && rel_matches(rel_cal_in, spec_callee_param_env(callee, s1_m), s1_cal_in)
    && rel_matches(rel_cal_in, spec_callee_param_env(callee, s2_m), s2_cal_in)
    && spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, s1_cal_in)
    && spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, s2_cal_in)
    && spec_expected_irq_matches(callee, s1_cal_in)
    && spec_expected_irq_matches(callee, s2_cal_in)
    && spec_isr_frame_inv_holds(callee, env_cal, s1_cal_in)
    && spec_isr_frame_inv_holds(callee, env_cal, s2_cal_in)
    && (forall|use_alt: bool, s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState, exit_cal_env: PubEnv|
        #![trigger
            rel_matches(spec_eff_m3_func_exit_rel_k(callee, m3_callee_opt, use_alt, exit_cal_env), spec_callee_param_env(callee, s1_m), s1_cal_ret),
            rel_matches(spec_eff_m3_func_exit_rel_k(callee, m3_callee_opt, use_alt, exit_cal_env), spec_callee_param_env(callee, s2_m), s2_cal_ret)
        ]
        spec_func_exit_ok(callee, use_alt)
            && s1_cal_ret.rip == fallthrough
            && s2_cal_ret.rip == fallthrough
            && s1_cal_ret.mem_dma == s1_m.mem_dma
            && s2_cal_ret.mem_dma == s2_m.mem_dma
            && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
            && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
            && spec_all_constraints_hold(callee.func_nodes@, spec_func_exit_postconditions(callee, use_alt), exit_cal_env)
            && rel_matches(spec_eff_m3_func_exit_rel_k(callee, m3_callee_opt, use_alt, exit_cal_env), spec_callee_param_env(callee, s1_m), s1_cal_ret)
            && rel_matches(spec_eff_m3_func_exit_rel_k(callee, m3_callee_opt, use_alt, exit_cal_env), spec_callee_param_env(callee, s2_m), s2_cal_ret)
            && spec_func_region_invs_hold(callee, exit_cal_env, s1_cal_ret)
            && spec_func_region_invs_hold(callee, exit_cal_env, s2_cal_ret)
            && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                s1_cal_ret.mem[a] == s1_m.mem[a])
            && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                s2_cal_ret.mem[a] == s2_m.mem[a])
            && (forall|a: u64|
                !#[trigger] rel_cal_in.mem_writable[a]
                    && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                    && s1_m.mem[a] == s2_m.mem[a]
                ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
            && (s1_m == s2_m ==> s1_cal_ret == s2_cal_ret)
            && (use_alt ==> (
                spec_untouched_mem_holds(
                    callee.func_nodes@,
                    callee.regions@,
                    spec_eff_m3_func_alt_exit_untouched(m3_callee_opt),
                    exit_cal_env,
                    s1_cal_in,
                    s1_cal_ret,
                )
                && spec_untouched_mem_holds(
                    callee.func_nodes@,
                    callee.regions@,
                    spec_eff_m3_func_alt_exit_untouched(m3_callee_opt),
                    exit_cal_env,
                    s2_cal_in,
                    s2_cal_ret,
                )
            ))
        ==> spec_m3_call_return_continues(
            func, m3_func_opt, rdata_base, rdata, env, param_env1, param_env2,
            caller_untouched, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
        ))
}


} // verus!
