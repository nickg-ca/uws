//! Symbolic memory region partition, override lookup, `PubEnv` sync, and prefix invariance.

use super::dag::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Symbolic Memory Region Partition & Instantiation (`spec_instantiate_rel`)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegionKind {
    StackFrame,
    StackRetAddr { ret_node: u16 },
    StackArgRo,
    ImageRdata,
    PublicRo,
    SecretRo,
    BufferRw,
}

/// Half-open byte offset range `[start, end)` within one stride of a `StridedSecretRanges` region.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SecRange {
    pub start: u32,
    pub end: u32,
}

/// Fixed-capacity table of up to 8 secret offset ranges within a single stride.
/// Stored as algebraic fields rather than `[T; 8]` so Verus structural equality is direct.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SecRangeTable {
    pub r0: SecRange,
    pub r1: SecRange,
    pub r2: SecRange,
    pub r3: SecRange,
    pub r4: SecRange,
    pub r5: SecRange,
    pub r6: SecRange,
    pub r7: SecRange,
}

/// Default security classification for untracked bytes in a `MemRegionSpec`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegionDefault {
    Secret,
    PubUnknown,
    /// Strided struct array (e.g. `[TlsTcpConn; 128]`): bytes with `(off % stride) < pub_prefix_len`
    /// default to `PubUnknown` (`SecByte::Public(env.rw_pub_mem[a])`), while the remainder default to `Secret`.
    StridedPubPrefix {
        stride: u32,
        pub_prefix_len: u32,
    },
    /// Strided struct array (or single struct when `stride == len`): bytes whose
    /// `(off % stride)` lies outside every active `[start, end)` range (`0 <= k < num_ranges`)
    /// default to `PubUnknown` (`SecByte::Public(env.rw_pub_mem[a])`), while bytes inside any
    /// secret range default to `Secret`.
    StridedSecretRanges {
        stride: u32,
        num_ranges: u8,
        ranges: SecRangeTable,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MemRegionSpec {
    pub kind: RegionKind,
    pub base_node: u16,
    pub len_node: u16,
    pub default_class: RegionDefault,
    pub is_sink: bool,
    pub is_dma: bool,
}

pub open spec fn spec_in_sec_range(n: u8, idx: int, r: SecRange, rem: int) -> bool {
    idx < (n as int) && (r.start as int) <= rem && rem < (r.end as int)
}

pub open spec fn spec_sec_range_wf(n: u8, idx: int, r: SecRange, stride: u32) -> bool {
    idx >= (n as int) || ((r.start as int) <= (r.end as int) && (r.end as int) <= (stride as int))
}

pub open spec fn spec_range_disjoint_sec_range(
    n: u8,
    idx: int,
    r: SecRange,
    lo: int,
    hi: int,
) -> bool {
    idx >= (n as int) || hi <= (r.start as int) || (r.end as int) <= lo
}

pub open spec fn spec_range_inside_sec_range(
    n: u8,
    idx: int,
    r: SecRange,
    lo: int,
    hi: int,
) -> bool {
    idx < (n as int) && (r.start as int) <= lo && hi <= (r.end as int)
}

#[verifier::opaque]
pub open spec fn spec_in_secret_ranges(num_ranges: u8, ranges: SecRangeTable, rem: int) -> bool {
    spec_in_sec_range(num_ranges, 0, ranges.r0, rem)
        || spec_in_sec_range(num_ranges, 1, ranges.r1, rem)
        || spec_in_sec_range(num_ranges, 2, ranges.r2, rem)
        || spec_in_sec_range(num_ranges, 3, ranges.r3, rem)
        || spec_in_sec_range(num_ranges, 4, ranges.r4, rem)
        || spec_in_sec_range(num_ranges, 5, ranges.r5, rem)
        || spec_in_sec_range(num_ranges, 6, ranges.r6, rem)
        || spec_in_sec_range(num_ranges, 7, ranges.r7, rem)
}

#[verifier::opaque]
pub open spec fn spec_secret_ranges_wf(stride: u32, num_ranges: u8, ranges: SecRangeTable) -> bool {
    stride > 0
        && num_ranges <= 8
        && spec_sec_range_wf(num_ranges, 0, ranges.r0, stride)
        && spec_sec_range_wf(num_ranges, 1, ranges.r1, stride)
        && spec_sec_range_wf(num_ranges, 2, ranges.r2, stride)
        && spec_sec_range_wf(num_ranges, 3, ranges.r3, stride)
        && spec_sec_range_wf(num_ranges, 4, ranges.r4, stride)
        && spec_sec_range_wf(num_ranges, 5, ranges.r5, stride)
        && spec_sec_range_wf(num_ranges, 6, ranges.r6, stride)
        && spec_sec_range_wf(num_ranges, 7, ranges.r7, stride)
}

#[verifier::opaque]
pub open spec fn spec_range_disjoint_secret_ranges(
    num_ranges: u8,
    ranges: SecRangeTable,
    lo: int,
    hi: int,
) -> bool {
    spec_range_disjoint_sec_range(num_ranges, 0, ranges.r0, lo, hi)
        && spec_range_disjoint_sec_range(num_ranges, 1, ranges.r1, lo, hi)
        && spec_range_disjoint_sec_range(num_ranges, 2, ranges.r2, lo, hi)
        && spec_range_disjoint_sec_range(num_ranges, 3, ranges.r3, lo, hi)
        && spec_range_disjoint_sec_range(num_ranges, 4, ranges.r4, lo, hi)
        && spec_range_disjoint_sec_range(num_ranges, 5, ranges.r5, lo, hi)
        && spec_range_disjoint_sec_range(num_ranges, 6, ranges.r6, lo, hi)
        && spec_range_disjoint_sec_range(num_ranges, 7, ranges.r7, lo, hi)
}

#[verifier::opaque]
pub open spec fn spec_range_inside_one_secret_range(
    num_ranges: u8,
    ranges: SecRangeTable,
    lo: int,
    hi: int,
) -> bool {
    spec_range_inside_sec_range(num_ranges, 0, ranges.r0, lo, hi)
        || spec_range_inside_sec_range(num_ranges, 1, ranges.r1, lo, hi)
        || spec_range_inside_sec_range(num_ranges, 2, ranges.r2, lo, hi)
        || spec_range_inside_sec_range(num_ranges, 3, ranges.r3, lo, hi)
        || spec_range_inside_sec_range(num_ranges, 4, ranges.r4, lo, hi)
        || spec_range_inside_sec_range(num_ranges, 5, ranges.r5, lo, hi)
        || spec_range_inside_sec_range(num_ranges, 6, ranges.r6, lo, hi)
        || spec_range_inside_sec_range(num_ranges, 7, ranges.r7, lo, hi)
}

pub proof fn lemma_range_disjoint_implies_not_in_secret_ranges(
    num_ranges: u8,
    ranges: SecRangeTable,
    lo: int,
    hi: int,
    rem: int,
)
    requires
        spec_range_disjoint_secret_ranges(num_ranges, ranges, lo, hi),
        lo <= rem && rem < hi,
    ensures
        !spec_in_secret_ranges(num_ranges, ranges, rem),
{
    reveal(spec_range_disjoint_secret_ranges);
    reveal(spec_in_secret_ranges);
}

pub proof fn lemma_range_inside_implies_in_secret_ranges(
    num_ranges: u8,
    ranges: SecRangeTable,
    lo: int,
    hi: int,
    rem: int,
)
    requires
        spec_range_inside_one_secret_range(num_ranges, ranges, lo, hi),
        lo <= rem && rem < hi,
    ensures
        spec_in_secret_ranges(num_ranges, ranges, rem),
{
    reveal(spec_range_inside_one_secret_range);
    reveal(spec_in_secret_ranges);
}

pub fn exec_in_sec_range(n: u8, idx: u8, r: SecRange, rem: u32) -> (yes: bool)
    ensures yes == spec_in_sec_range(n, idx as int, r, rem as int),
{
    idx < n && r.start <= rem && rem < r.end
}

pub fn exec_sec_range_wf(n: u8, idx: u8, r: SecRange, stride: u32) -> (ok: bool)
    ensures ok == spec_sec_range_wf(n, idx as int, r, stride),
{
    idx >= n || (r.start <= r.end && r.end <= stride)
}

pub fn exec_range_disjoint_sec_range(
    n: u8,
    idx: u8,
    r: SecRange,
    lo: u64,
    hi: u64,
) -> (ok: bool)
    ensures ok == spec_range_disjoint_sec_range(n, idx as int, r, lo as int, hi as int),
{
    idx >= n || hi <= (r.start as u64) || (r.end as u64) <= lo
}

pub fn exec_range_inside_sec_range(
    n: u8,
    idx: u8,
    r: SecRange,
    lo: u64,
    hi: u64,
) -> (ok: bool)
    ensures ok == spec_range_inside_sec_range(n, idx as int, r, lo as int, hi as int),
{
    idx < n && (r.start as u64) <= lo && hi <= (r.end as u64)
}

pub fn check_in_secret_ranges(num_ranges: u8, ranges: SecRangeTable, rem: u32) -> (yes: bool)
    ensures
        yes == spec_in_secret_ranges(num_ranges, ranges, rem as int),
{
    proof { reveal(spec_in_secret_ranges); }
    exec_in_sec_range(num_ranges, 0, ranges.r0, rem)
        || exec_in_sec_range(num_ranges, 1, ranges.r1, rem)
        || exec_in_sec_range(num_ranges, 2, ranges.r2, rem)
        || exec_in_sec_range(num_ranges, 3, ranges.r3, rem)
        || exec_in_sec_range(num_ranges, 4, ranges.r4, rem)
        || exec_in_sec_range(num_ranges, 5, ranges.r5, rem)
        || exec_in_sec_range(num_ranges, 6, ranges.r6, rem)
        || exec_in_sec_range(num_ranges, 7, ranges.r7, rem)
}

pub fn check_secret_ranges_wf(stride: u32, num_ranges: u8, ranges: SecRangeTable) -> (ok: bool)
    ensures
        ok == spec_secret_ranges_wf(stride, num_ranges, ranges),
{
    proof { reveal(spec_secret_ranges_wf); }
    stride > 0
        && num_ranges <= 8
        && exec_sec_range_wf(num_ranges, 0, ranges.r0, stride)
        && exec_sec_range_wf(num_ranges, 1, ranges.r1, stride)
        && exec_sec_range_wf(num_ranges, 2, ranges.r2, stride)
        && exec_sec_range_wf(num_ranges, 3, ranges.r3, stride)
        && exec_sec_range_wf(num_ranges, 4, ranges.r4, stride)
        && exec_sec_range_wf(num_ranges, 5, ranges.r5, stride)
        && exec_sec_range_wf(num_ranges, 6, ranges.r6, stride)
        && exec_sec_range_wf(num_ranges, 7, ranges.r7, stride)
}

pub fn check_range_disjoint_secret_ranges(
    num_ranges: u8,
    ranges: SecRangeTable,
    lo: u64,
    hi: u64,
) -> (ok: bool)
    ensures
        ok == spec_range_disjoint_secret_ranges(num_ranges, ranges, lo as int, hi as int),
{
    proof { reveal(spec_range_disjoint_secret_ranges); }
    exec_range_disjoint_sec_range(num_ranges, 0, ranges.r0, lo, hi)
        && exec_range_disjoint_sec_range(num_ranges, 1, ranges.r1, lo, hi)
        && exec_range_disjoint_sec_range(num_ranges, 2, ranges.r2, lo, hi)
        && exec_range_disjoint_sec_range(num_ranges, 3, ranges.r3, lo, hi)
        && exec_range_disjoint_sec_range(num_ranges, 4, ranges.r4, lo, hi)
        && exec_range_disjoint_sec_range(num_ranges, 5, ranges.r5, lo, hi)
        && exec_range_disjoint_sec_range(num_ranges, 6, ranges.r6, lo, hi)
        && exec_range_disjoint_sec_range(num_ranges, 7, ranges.r7, lo, hi)
}

pub fn check_range_inside_one_secret_range(
    num_ranges: u8,
    ranges: SecRangeTable,
    lo: u64,
    hi: u64,
) -> (ok: bool)
    ensures
        ok == spec_range_inside_one_secret_range(num_ranges, ranges, lo as int, hi as int),
{
    proof { reveal(spec_range_inside_one_secret_range); }
    exec_range_inside_sec_range(num_ranges, 0, ranges.r0, lo, hi)
        || exec_range_inside_sec_range(num_ranges, 1, ranges.r1, lo, hi)
        || exec_range_inside_sec_range(num_ranges, 2, ranges.r2, lo, hi)
        || exec_range_inside_sec_range(num_ranges, 3, ranges.r3, lo, hi)
        || exec_range_inside_sec_range(num_ranges, 4, ranges.r4, lo, hi)
        || exec_range_inside_sec_range(num_ranges, 5, ranges.r5, lo, hi)
        || exec_range_inside_sec_range(num_ranges, 6, ranges.r6, lo, hi)
        || exec_range_inside_sec_range(num_ranges, 7, ranges.r7, lo, hi)
}

pub fn sec_range_eq_exec(x: SecRange, y: SecRange) -> (eq: bool)
    ensures eq == (x == y),
{
    x.start == y.start && x.end == y.end
}

pub fn sec_range_table_eq_exec(x: SecRangeTable, y: SecRangeTable) -> (eq: bool)
    ensures eq == (x == y),
{
    sec_range_eq_exec(x.r0, y.r0)
        && sec_range_eq_exec(x.r1, y.r1)
        && sec_range_eq_exec(x.r2, y.r2)
        && sec_range_eq_exec(x.r3, y.r3)
        && sec_range_eq_exec(x.r4, y.r4)
        && sec_range_eq_exec(x.r5, y.r5)
        && sec_range_eq_exec(x.r6, y.r6)
        && sec_range_eq_exec(x.r7, y.r7)
}

pub fn region_default_eq_exec(x: RegionDefault, y: RegionDefault) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (RegionDefault::Secret, RegionDefault::Secret)
        | (RegionDefault::PubUnknown, RegionDefault::PubUnknown) => true,
        (
            RegionDefault::StridedPubPrefix { stride: s1, pub_prefix_len: p1 },
            RegionDefault::StridedPubPrefix { stride: s2, pub_prefix_len: p2 },
        ) => s1 == s2 && p1 == p2,
        (
            RegionDefault::StridedSecretRanges { stride: s1, num_ranges: n1, ranges: r1 },
            RegionDefault::StridedSecretRanges { stride: s2, num_ranges: n2, ranges: r2 },
        ) => s1 == s2 && n1 == n2 && sec_range_table_eq_exec(r1, r2),
        _ => false,
    }
}

pub open spec fn spec_region_default_is_pub(dc: RegionDefault, off: int) -> bool {
    match dc {
        RegionDefault::Secret => false,
        RegionDefault::PubUnknown => true,
        RegionDefault::StridedPubPrefix { stride, pub_prefix_len } =>
            stride > 0 && off >= 0 && (off % (stride as int)) < (pub_prefix_len as int),
        RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } =>
            stride > 0 && off >= 0 && !spec_in_secret_ranges(num_ranges, ranges, off % (stride as int)),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TrackedMemByte {
    pub region_idx: u8,
    pub off: u32,
    pub val: AbsByte,
}

pub fn region_kind_eq_exec(x: RegionKind, y: RegionKind) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (RegionKind::StackFrame, RegionKind::StackFrame)
        | (RegionKind::StackArgRo, RegionKind::StackArgRo)
        | (RegionKind::ImageRdata, RegionKind::ImageRdata)
        | (RegionKind::PublicRo, RegionKind::PublicRo)
        | (RegionKind::SecretRo, RegionKind::SecretRo)
        | (RegionKind::BufferRw, RegionKind::BufferRw) => true,
        (RegionKind::StackRetAddr { ret_node: a }, RegionKind::StackRetAddr { ret_node: b }) => a == b,
        _ => false,
    }
}

pub open spec fn spec_region_is_writable(k: RegionKind) -> bool {
    match k {
        RegionKind::StackFrame | RegionKind::BufferRw => true,
        _ => false,
    }
}

pub fn region_is_writable_exec(k: RegionKind) -> (w: bool)
    ensures w == spec_region_is_writable(k),
{
    match k {
        RegionKind::StackFrame | RegionKind::BufferRw => true,
        _ => false,
    }
}

pub open spec fn spec_region_is_pub_ro(k: RegionKind) -> bool {
    match k {
        RegionKind::ImageRdata | RegionKind::PublicRo => true,
        _ => false,
    }
}

pub fn region_is_pub_ro_exec(k: RegionKind) -> (p: bool)
    ensures p == spec_region_is_pub_ro(k),
{
    match k {
        RegionKind::ImageRdata | RegionKind::PublicRo => true,
        _ => false,
    }
}

pub open spec fn spec_region_uses_overrides(k: RegionKind) -> bool {
    match k {
        RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => true,
        _ => false,
    }
}

pub fn region_uses_overrides_exec(k: RegionKind) -> (u: bool)
    ensures u == spec_region_uses_overrides(k),
{
    match k {
        RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => true,
        _ => false,
    }
}

pub open spec fn spec_regions_may_overlap(k1: RegionKind, k2: RegionKind) -> bool {
    (spec_region_is_pub_ro(k1) && spec_region_is_pub_ro(k2))
        || (k1 == RegionKind::SecretRo && k2 == RegionKind::SecretRo)
}

pub fn regions_may_overlap_exec(k1: RegionKind, k2: RegionKind) -> (ok: bool)
    ensures ok == spec_regions_may_overlap(k1, k2),
{
    (region_is_pub_ro_exec(k1) && region_is_pub_ro_exec(k2))
        || (region_kind_eq_exec(k1, RegionKind::SecretRo) && region_kind_eq_exec(k2, RegionKind::SecretRo))
}

pub open spec fn spec_region_wf(r: MemRegionSpec, num_nodes: int) -> bool {
    (r.base_node as int) < num_nodes
        && (r.len_node as int) < num_nodes
        && match r.kind {
            RegionKind::StackRetAddr { ret_node } => (ret_node as int) < num_nodes,
            _ => true,
        }
        && (r.is_sink ==> r.kind == RegionKind::BufferRw)
        && (r.is_dma ==> (r.kind == RegionKind::BufferRw || r.kind == RegionKind::StackArgRo))
        && (r.is_dma ==> r.default_class == RegionDefault::PubUnknown)
        && (!spec_region_uses_overrides(r.kind) ==> r.default_class == RegionDefault::Secret)
        && match r.default_class {
            RegionDefault::StridedPubPrefix { stride, pub_prefix_len } =>
                stride > 0 && pub_prefix_len <= stride,
            RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } =>
                spec_secret_ranges_wf(stride, num_ranges, ranges),
            _ => true,
        }
}

pub fn check_region_wf(r: MemRegionSpec, num_nodes: usize) -> (ok: bool)
    ensures ok == spec_region_wf(r, num_nodes as int),
{
    let k_ok = match r.kind {
        RegionKind::StackRetAddr { ret_node } => (ret_node as usize) < num_nodes,
        _ => true,
    };
    let sink_ok = if r.is_sink {
        region_kind_eq_exec(r.kind, RegionKind::BufferRw)
    } else {
        true
    };
    let dma_kind_ok = if r.is_dma {
        region_kind_eq_exec(r.kind, RegionKind::BufferRw)
            || region_kind_eq_exec(r.kind, RegionKind::StackArgRo)
    } else {
        true
    };
    let dma_pub_ok = if r.is_dma {
        region_default_eq_exec(r.default_class, RegionDefault::PubUnknown)
    } else {
        true
    };
    let non_ov_ok = if !region_uses_overrides_exec(r.kind) {
        region_default_eq_exec(r.default_class, RegionDefault::Secret)
    } else {
        true
    };
    let dc_ok = match r.default_class {
        RegionDefault::StridedPubPrefix { stride, pub_prefix_len } =>
            stride > 0 && pub_prefix_len <= stride,
        RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } =>
            check_secret_ranges_wf(stride, num_ranges, ranges),
        _ => true,
    };
    (r.base_node as usize) < num_nodes
        && (r.len_node as usize) < num_nodes
        && k_ok
        && sink_ok
        && dma_kind_ok
        && dma_pub_ok
        && non_ov_ok
        && dc_ok
}

pub open spec fn spec_regions_wf(regions: Seq<MemRegionSpec>, num_nodes: int) -> bool {
    regions.len() <= 255
        && (forall|r: int| 0 <= r < regions.len() ==> #[trigger] spec_region_wf(regions[r], num_nodes))
}

pub fn check_regions_wf(regions: &[MemRegionSpec], num_nodes: usize) -> (ok: bool)
    ensures ok == spec_regions_wf(regions@, num_nodes as int),
{
    if regions.len() > 255 {
        return false;
    }
    let mut i: usize = 0;
    while i < regions.len()
        invariant
            0 <= i <= regions@.len(),
            regions@.len() <= 255,
            forall|j: int| 0 <= j < i ==> #[trigger] spec_region_wf(regions@[j], num_nodes as int),
        decreases regions@.len() - i,
    {
        if !check_region_wf(regions[i], num_nodes) {
            proof {
                assert(!spec_region_wf(regions@[i as int], num_nodes as int));
            }
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_override_wf(ov: TrackedMemByte, num_regions: int, num_nodes: int) -> bool {
    (ov.region_idx as int) < num_regions && spec_abs_byte_wf(ov.val, num_nodes)
}

pub fn check_override_wf(ov: TrackedMemByte, num_regions: usize, num_nodes: usize) -> (ok: bool)
    ensures ok == spec_override_wf(ov, num_regions as int, num_nodes as int),
{
    (ov.region_idx as usize) < num_regions && check_abs_byte_wf(ov.val, num_nodes)
}

pub open spec fn spec_overrides_wf(overrides: Seq<TrackedMemByte>, num_regions: int, num_nodes: int) -> bool {
    forall|i: int| 0 <= i < overrides.len() ==> #[trigger] spec_override_wf(overrides[i], num_regions, num_nodes)
}

pub fn check_overrides_wf(overrides: &[TrackedMemByte], num_regions: usize, num_nodes: usize) -> (ok: bool)
    ensures ok == spec_overrides_wf(overrides@, num_regions as int, num_nodes as int),
{
    let mut i: usize = 0;
    while i < overrides.len()
        invariant
            0 <= i <= overrides@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] spec_override_wf(overrides@[j], num_regions as int, num_nodes as int),
        decreases overrides@.len() - i,
    {
        if !check_override_wf(overrides[i], num_regions, num_nodes) {
            proof {
                assert(!spec_override_wf(overrides@[i as int], num_regions as int, num_nodes as int));
            }
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_region_base(nodes: Seq<SymNode>, r: MemRegionSpec, env: PubEnv) -> u64 {
    spec_eval_node(nodes, r.base_node as nat, env)
}

pub open spec fn spec_region_len(nodes: Seq<SymNode>, r: MemRegionSpec, env: PubEnv) -> u64 {
    spec_eval_node(nodes, r.len_node as nat, env)
}

pub open spec fn spec_region_contains(base: u64, len: u64, a: u64) -> bool {
    (base as int) <= (a as int) && (a as int) < (base as int) + (len as int)
}

/// Runtime validity of `regions` under concrete public assignment `env`.
pub open spec fn spec_regions_env_valid(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
) -> bool {
    regions.len() <= 255
        && (forall|r: int| 0 <= r < regions.len() ==> {
            let reg = #[trigger] regions[r];
            let b = spec_region_base(nodes, reg, env);
            let l = spec_region_len(nodes, reg, env);
            (b as int) + (l as int) <= (u64::MAX as int) + 1
                && (match reg.kind {
                    RegionKind::StackRetAddr { .. } => l == 8u64,
                    RegionKind::ImageRdata =>
                        (rdata_base as int) <= (b as int)
                        && ((b as int) - (rdata_base as int)) + (l as int) <= (rdata.len() as int)
                        && (forall|k: int| 0 <= k < rdata.len() ==>
                            env.pub_mem[(rdata_base + k) as u64] == #[trigger] rdata[k]),
                    _ => true,
                })
        })
        && (forall|r1: int, r2: int|
            0 <= r1 < regions.len() && 0 <= r2 < regions.len() && r1 != r2
                && !spec_regions_may_overlap((#[trigger] regions[r1]).kind, (#[trigger] regions[r2]).kind)
            ==> spec_ranges_disjoint(
                spec_region_base(nodes, regions[r1], env),
                spec_region_len(nodes, regions[r1], env) as nat,
                spec_region_base(nodes, regions[r2], env),
                spec_region_len(nodes, regions[r2], env) as nat,
            ))
}

pub open spec fn spec_lookup_override_opt(
    overrides: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
) -> Option<AbsByte>
    decreases overrides.len(),
{
    if overrides.len() == 0 {
        None
    } else {
        let last = overrides[overrides.len() - 1];
        if last.region_idx == r_idx && (last.off as int) == off {
            Some(last.val)
        } else {
            spec_lookup_override_opt(overrides.drop_last(), r_idx, off)
        }
    }
}

pub fn lookup_override_opt_exec(
    overrides: &[TrackedMemByte],
    ov_len: usize,
    r_idx: u8,
    off: u32,
) -> (val: Option<AbsByte>)
    requires
        ov_len <= overrides@.len(),
    ensures
        val == spec_lookup_override_opt(overrides@.subrange(0, ov_len as int), r_idx, off as int),
{
    let mut k: usize = ov_len;
    while k > 0
        invariant
            0 <= k <= ov_len,
            ov_len <= overrides@.len(),
            spec_lookup_override_opt(overrides@.subrange(0, ov_len as int), r_idx, off as int)
                == spec_lookup_override_opt(overrides@.subrange(0, k as int), r_idx, off as int),
        decreases k,
    {
        let next_k = k - 1;
        let item = overrides[next_k];
        proof {
            let sub_k = overrides@.subrange(0, k as int);
            assert(sub_k.len() == k as int);
            assert(sub_k[sub_k.len() - 1] == item);
            assert(sub_k.drop_last() =~= overrides@.subrange(0, next_k as int));
        }
        if item.region_idx == r_idx && item.off == off {
            return Some(item.val);
        }
        k = next_k;
    }
    proof {
        assert(overrides@.subrange(0, 0).len() == 0);
    }
    None
}

pub open spec fn spec_lookup_override_abs(
    overrides: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
) -> AbsByte
    decreases overrides.len(),
{
    if overrides.len() == 0 {
        AbsByte::Secret
    } else {
        let last = overrides[overrides.len() - 1];
        if last.region_idx == r_idx && (last.off as int) == off {
            last.val
        } else {
            spec_lookup_override_abs(overrides.drop_last(), r_idx, off)
        }
    }
}

pub proof fn lemma_lookup_override_opt_vs_abs(
    overrides: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
)
    ensures
        match spec_lookup_override_opt(overrides, r_idx, off) {
            Some(v) => spec_lookup_override_abs(overrides, r_idx, off) == v,
            None => spec_lookup_override_abs(overrides, r_idx, off) == AbsByte::Secret,
        },
    decreases overrides.len(),
{
    if overrides.len() > 0 {
        let last = overrides[overrides.len() - 1];
        if !(last.region_idx == r_idx && (last.off as int) == off) {
            lemma_lookup_override_opt_vs_abs(overrides.drop_last(), r_idx, off);
        }
    }
}

pub fn lookup_override_abs_exec(
    overrides: &[TrackedMemByte],
    ov_len: usize,
    r_idx: u8,
    off: u32,
) -> (val: AbsByte)
    requires
        ov_len <= overrides@.len(),
    ensures
        val == spec_lookup_override_abs(overrides@.subrange(0, ov_len as int), r_idx, off as int),
{
    match lookup_override_opt_exec(overrides, ov_len, r_idx, off) {
        Some(v) => {
            proof { lemma_lookup_override_opt_vs_abs(overrides@.subrange(0, ov_len as int), r_idx, off as int); }
            v
        }
        None => {
            proof { lemma_lookup_override_opt_vs_abs(overrides@.subrange(0, ov_len as int), r_idx, off as int); }
            AbsByte::Secret
        }
    }
}

pub open spec fn spec_region_one_byte(
    nodes: Seq<SymNode>,
    reg: MemRegionSpec,
    r_idx: u8,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
) -> SecByte {
    let base = spec_region_base(nodes, reg, env);
    let off = (a as int) - (base as int);
    match reg.kind {
        RegionKind::ImageRdata | RegionKind::PublicRo => SecByte::Public(env.pub_mem[a]),
        RegionKind::SecretRo => SecByte::Secret,
        RegionKind::StackRetAddr { ret_node } =>
            SecByte::Public(spec_extract_byte(spec_eval_node(nodes, ret_node as nat, env), off)),
        RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw =>
            match spec_lookup_override_opt(overrides, r_idx, off) {
                Some(ab) => spec_instantiate_byte(nodes, ab, env),
                None => if spec_region_default_is_pub(reg.default_class, off) {
                    SecByte::Public(env.rw_pub_mem[a])
                } else {
                    SecByte::Secret
                },
            },
    }
}

pub open spec fn spec_scan_region_byte(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
    idx: nat,
) -> SecByte
    decreases regions.len() - idx,
{
    if idx >= regions.len() {
        SecByte::Secret
    } else {
        let reg = regions[idx as int];
        let base = spec_region_base(nodes, reg, env);
        let len = spec_region_len(nodes, reg, env);
        if spec_region_contains(base, len, a) {
            spec_region_one_byte(nodes, reg, idx as u8, overrides, env, a)
        } else {
            spec_scan_region_byte(nodes, regions, overrides, env, a, idx + 1)
        }
    }
}

pub open spec fn spec_region_addr_readable(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    env: PubEnv,
    a: u64,
) -> bool {
    exists|r: int| 0 <= r < regions.len() && spec_region_contains(
        spec_region_base(nodes, #[trigger] regions[r], env),
        spec_region_len(nodes, regions[r], env),
        a,
    )
}

pub open spec fn spec_region_addr_writable(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    env: PubEnv,
    a: u64,
) -> bool {
    exists|r: int| 0 <= r < regions.len()
        && spec_region_is_writable((#[trigger] regions[r]).kind)
        && spec_region_contains(
            spec_region_base(nodes, regions[r], env),
            spec_region_len(nodes, regions[r], env),
            a,
        )
}

pub open spec fn spec_region_addr_sink(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    env: PubEnv,
    a: u64,
) -> bool {
    exists|r: int| 0 <= r < regions.len()
        && (#[trigger] regions[r]).is_sink
        && spec_region_contains(
            spec_region_base(nodes, regions[r], env),
            spec_region_len(nodes, regions[r], env),
            a,
        )
}

pub open spec fn spec_region_addr_dma(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    env: PubEnv,
    a: u64,
) -> bool {
    exists|r: int| 0 <= r < regions.len()
        && (#[trigger] regions[r]).is_dma
        && spec_region_contains(
            spec_region_base(nodes, regions[r], env),
            spec_region_len(nodes, regions[r], env),
            a,
        )
}

pub open spec fn spec_instantiate_regs(
    nodes: Seq<SymNode>,
    regs: Seq<AbsByte>,
    env: PubEnv,
) -> Seq<SecByte> {
    Seq::new(128, |i: int| spec_instantiate_byte(nodes, regs[i], env))
}

pub open spec fn spec_instantiate_rel(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    regs: Seq<AbsByte>,
    flags: SymFlags,
    rip: u64,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
) -> SpecRelState {
    SpecRelState {
        regs: spec_instantiate_regs(nodes, regs, env),
        ymm: None,
        flags: spec_instantiate_flags(nodes, flags, env),
        if_flag: spec_instantiate_flag(nodes, flags.if_flag, env),
        rip,
        irq_handler_rip: None,
        mem_readable: Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes, regions, env, a)),
        mem_writable: Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_writable(nodes, regions, env, a)),
        mem_sink: Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_sink(nodes, regions, env, a)),
        mem_dma: Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_dma(nodes, regions, env, a)),
        mem: Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes, regions, overrides, env, a, 0)),
    }
}

/// Updates `env.rw_pub_mem[a]` only where `mem[a]` is explicitly `SecByte::Public(v)`,
/// preserving `env.rw_pub_mem[a]` on non-public bytes so active `PubMemRange` witnesses
/// on unrelated bytes are never clobbered with `0u8`.
pub open spec fn spec_sync_rw_pub_mem(env: PubEnv, mem: Map<u64, SecByte>) -> PubEnv {
    PubEnv {
        vars: env.vars,
        pub_mem: env.pub_mem,
        rw_pub_mem: Map::new(
            spec_all_u64_set(),
            |a: u64| match mem[a] {
                SecByte::Public(v) => v,
                _ => env.rw_pub_mem[a],
            },
        ),
    }
}

pub proof fn lemma_scan_region_byte_sync_unchanged(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
    idx: nat,
)
    ensures
        ({
            let m = Map::new(spec_all_u64_set(), |x: u64| spec_scan_region_byte(nodes, regions, overrides, env, x, 0));
            let env2 = spec_sync_rw_pub_mem(env, m);
            idx == 0 ==> spec_scan_region_byte(nodes, regions, overrides, env2, a, 0)
                == spec_scan_region_byte(nodes, regions, overrides, env, a, 0)
        }),
{
    lemma_scan_region_byte_sync_unchanged_rec(nodes, regions, overrides, env, a, 0);
}

proof fn lemma_scan_region_byte_sync_unchanged_rec(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        forall|j: int| 0 <= j < idx ==> !spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[j], env),
            spec_region_len(nodes, regions[j], env),
            a,
        ),
    ensures
        ({
            let m = Map::new(spec_all_u64_set(), |x: u64| spec_scan_region_byte(nodes, regions, overrides, env, x, 0));
            let env2 = spec_sync_rw_pub_mem(env, m);
            spec_scan_region_byte(nodes, regions, overrides, env2, a, idx)
                == spec_scan_region_byte(nodes, regions, overrides, env, a, idx)
        }),
    decreases regions.len() - idx,
{
    let m = Map::new(spec_all_u64_set(), |x: u64| spec_scan_region_byte(nodes, regions, overrides, env, x, 0));
    let env2 = spec_sync_rw_pub_mem(env, m);
    if idx < regions.len() {
        let reg = regions[idx as int];
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env2, env);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env2, env);
        let base = spec_region_base(nodes, reg, env);
        let len = spec_region_len(nodes, reg, env);
        if spec_region_contains(base, len, a) {
            lemma_scan_region_byte_first_hit(nodes, regions, overrides, env, a, idx, 0);
            lemma_all_u64_contains(a);
            match reg.kind {
                RegionKind::StackRetAddr { ret_node } => {
                    lemma_eval_node_same_sym(nodes, ret_node as nat, env2, env);
                }
                RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                    let off = (a as int) - (base as int);
                    if let Some(ab) = spec_lookup_override_opt(overrides, idx as u8, off) {
                        if let AbsByte::PubExpr { node, .. } = ab {
                            lemma_eval_node_same_sym(nodes, node as nat, env2, env);
                        }
                    } else if spec_region_default_is_pub(reg.default_class, off) {
                        assert(m[a] == SecByte::Public(env.rw_pub_mem[a]));
                        assert(env2.rw_pub_mem[a] == env.rw_pub_mem[a]);
                    }
                }
                _ => {}
            }
        } else {
            lemma_scan_region_byte_sync_unchanged_rec(nodes, regions, overrides, env, a, idx + 1);
        }
    }
}

proof fn lemma_scan_region_byte_first_hit(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
    hit_idx: nat,
    cur: nat,
)
    requires
        hit_idx < regions.len(),
        cur <= hit_idx,
        forall|j: int| (cur as int) <= j < (hit_idx as int) ==> !spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[j], env),
            spec_region_len(nodes, regions[j], env),
            a,
        ),
        spec_region_contains(
            spec_region_base(nodes, regions[hit_idx as int], env),
            spec_region_len(nodes, regions[hit_idx as int], env),
            a,
        ),
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env, a, cur)
            == spec_region_one_byte(nodes, regions[hit_idx as int], hit_idx as u8, overrides, env, a),
    decreases hit_idx - cur,
{
    if cur < hit_idx {
        assert(!spec_region_contains(
            spec_region_base(nodes, regions[cur as int], env),
            spec_region_len(nodes, regions[cur as int], env),
            a,
        ));
        lemma_scan_region_byte_first_hit(nodes, regions, overrides, env, a, hit_idx, cur + 1);
    }
}

pub proof fn lemma_sync_rw_pub_mem_unchanged(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    regs: Seq<AbsByte>,
    sf: SymFlags,
    rip: u64,
    old_regs: Seq<AbsByte>,
    old_sf: SymFlags,
    old_rip: u64,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
)
    ensures
        ({
            let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_sf, old_rip, overrides, env);
            let env2 = spec_sync_rw_pub_mem(env, rel_pre.mem);
            spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env2)
                == spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env)
        }),
{
    let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_sf, old_rip, overrides, env);
    let env2 = spec_sync_rw_pub_mem(env, rel_pre.mem);
    let r2 = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env2);
    let r1 = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env);

    assert forall|i: int| 0 <= i < 128 implies #[trigger] r2.regs[i] == r1.regs[i] by {
        if let AbsByte::PubExpr { node, .. } = regs[i] {
            lemma_eval_node_same_sym(nodes, node as nat, env2, env);
        }
    };
    if let AbsFlag::Sym(n) = sf.cf { lemma_eval_node_same_sym(nodes, n as nat, env2, env); }
    if let AbsFlag::Sym(n) = sf.pf { lemma_eval_node_same_sym(nodes, n as nat, env2, env); }
    if let AbsFlag::Sym(n) = sf.af { lemma_eval_node_same_sym(nodes, n as nat, env2, env); }
    if let AbsFlag::Sym(n) = sf.zf { lemma_eval_node_same_sym(nodes, n as nat, env2, env); }
    if let AbsFlag::Sym(n) = sf.sf { lemma_eval_node_same_sym(nodes, n as nat, env2, env); }
    if let AbsFlag::Sym(n) = sf.of { lemma_eval_node_same_sym(nodes, n as nat, env2, env); }
    if let AbsFlag::Sym(n) = sf.df { lemma_eval_node_same_sym(nodes, n as nat, env2, env); }
    if let AbsFlag::Sym(n) = sf.if_flag { lemma_eval_node_same_sym(nodes, n as nat, env2, env); }

    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env2) == spec_region_base(nodes, regions[r], env)
        && spec_region_len(nodes, regions[r], env2) == spec_region_len(nodes, regions[r], env)
    ) by {
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env2, env);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env2, env);
    };
    assert forall|a: u64|
        spec_region_addr_readable(nodes, regions, env2, a) == spec_region_addr_readable(nodes, regions, env, a)
        && spec_region_addr_writable(nodes, regions, env2, a) == spec_region_addr_writable(nodes, regions, env, a)
        && spec_region_addr_sink(nodes, regions, env2, a) == spec_region_addr_sink(nodes, regions, env, a)
        && spec_region_addr_dma(nodes, regions, env2, a) == spec_region_addr_dma(nodes, regions, env, a)
    by {
        if spec_region_addr_readable(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_readable(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_writable(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_writable(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_sink(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_sink(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_dma(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_dma(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
    };
    assert forall|a: u64| #[trigger] spec_all_u64_set().contains(a) implies
        spec_scan_region_byte(nodes, regions, overrides, env2, a, 0)
            == spec_scan_region_byte(nodes, regions, overrides, env, a, 0)
    by {
        lemma_scan_region_byte_sync_unchanged(nodes, regions, overrides, env, a, 0);
    };
    assert(r2.regs =~= r1.regs);
    assert(r2.mem_readable =~= r1.mem_readable);
    assert(r2.mem_writable =~= r1.mem_writable);
    assert(r2.mem_sink =~= r1.mem_sink);
    assert(r2.mem_dma =~= r1.mem_dma);
    assert(r2.mem =~= r1.mem);
}

pub proof fn lemma_all_u64_contains(a: u64)
    ensures
        spec_all_u64_set().contains(a),
{
    assert(spec_all_u64_seq()[a as int] == a);
}

/// Partition Uniqueness / Order-Independence Theorem:
/// Under `spec_regions_env_valid`, for ANY region `r` containing `a`, `spec_scan_region_byte`
/// equals `spec_region_one_byte(..., regions[r], r as u8, ..., a)` regardless of region order!
pub proof fn lemma_scan_region_byte_exact(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    r: int,
    a: u64,
    idx: nat,
)
    requires
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        0 <= r < regions.len(),
        spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a),
        idx <= r as nat,
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env, a, idx)
            == spec_region_one_byte(nodes, regions[r], r as u8, overrides, env, a),
    decreases (r as nat) - idx,
{
    if idx == (r as nat) {
    } else {
        let reg_i = regions[idx as int];
        let b_i = spec_region_base(nodes, reg_i, env);
        let l_i = spec_region_len(nodes, reg_i, env);
        if spec_region_contains(b_i, l_i, a) {
            if !spec_regions_may_overlap(reg_i.kind, regions[r].kind) {
                assert(spec_ranges_disjoint(
                    b_i,
                    l_i as nat,
                    spec_region_base(nodes, regions[r], env),
                    spec_region_len(nodes, regions[r], env) as nat,
                ));
                assert(false);
            }
        } else {
            lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, overrides, env, r, a, idx + 1);
        }
    }
}

/// Prefix & Environment Invariance of `spec_regions_env_valid`, `mem_readable`, and `mem_writable`:
/// Whenever two blocks share the function-level node prefix `func_nodes` and `env1, env2` agree on
/// `vars[0..num_func_vars]` and `pub_mem`, `spec_regions_env_valid` AND the induced permission maps
/// `mem_readable` and `mem_writable` are definitionally equal!
pub proof fn lemma_regions_prefix_env_invariant(
    func_nodes: Seq<SymNode>,
    num_func_vars: nat,
    nodes1: Seq<SymNode>,
    nodes2: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_nodes_wf(func_nodes, num_func_vars as int),
        spec_regions_wf(regions, func_nodes.len() as int),
        func_nodes.len() <= nodes1.len(),
        func_nodes.len() <= nodes2.len(),
        forall|i: int| 0 <= i < func_nodes.len() ==> #[trigger] nodes1[i] == func_nodes[i],
        forall|i: int| 0 <= i < func_nodes.len() ==> #[trigger] nodes2[i] == func_nodes[i],
        env1.vars.len() >= num_func_vars,
        env2.vars.len() >= num_func_vars,
        forall|v: int| 0 <= v < num_func_vars ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
    ensures
        forall|r: int| 0 <= r < regions.len() ==> (
            spec_region_base(nodes1, #[trigger] regions[r], env1) == spec_region_base(nodes2, regions[r], env2)
            && spec_region_len(nodes1, regions[r], env1) == spec_region_len(nodes2, regions[r], env2)
        ),
        spec_regions_env_valid(nodes1, regions, rdata_base, rdata, env1)
            == spec_regions_env_valid(nodes2, regions, rdata_base, rdata, env2),
        Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes1, regions, env1, a))
            == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes2, regions, env2, a)),
        Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_writable(nodes1, regions, env1, a))
            == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_writable(nodes2, regions, env2, a)),
        Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_sink(nodes1, regions, env1, a))
            == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_sink(nodes2, regions, env2, a)),
        Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_dma(nodes1, regions, env1, a))
            == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_dma(nodes2, regions, env2, a)),
{
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes1, #[trigger] regions[r], env1) == spec_region_base(nodes2, regions[r], env2)
        && spec_region_len(nodes1, regions[r], env1) == spec_region_len(nodes2, regions[r], env2)
    ) by {
        assert(spec_region_wf(regions[r], func_nodes.len() as int));
        let bn = regions[r].base_node as nat;
        let ln = regions[r].len_node as nat;
        lemma_eval_node_prefix(func_nodes, nodes1, bn, env1);
        lemma_eval_node_prefix(func_nodes, nodes2, bn, env2);
        lemma_eval_node_env_prefix(func_nodes, num_func_vars, bn, env1, env2);
        lemma_eval_node_prefix(func_nodes, nodes1, ln, env1);
        lemma_eval_node_prefix(func_nodes, nodes2, ln, env2);
        lemma_eval_node_env_prefix(func_nodes, num_func_vars, ln, env1, env2);
    };

    assert forall|a: u64|
        spec_region_addr_readable(nodes1, regions, env1, a) == spec_region_addr_readable(nodes2, regions, env2, a)
        && spec_region_addr_writable(nodes1, regions, env1, a) == spec_region_addr_writable(nodes2, regions, env2, a)
        && spec_region_addr_sink(nodes1, regions, env1, a) == spec_region_addr_sink(nodes2, regions, env2, a)
        && spec_region_addr_dma(nodes1, regions, env1, a) == spec_region_addr_dma(nodes2, regions, env2, a)
    by {
        if spec_region_addr_readable(nodes1, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(
                spec_region_base(nodes1, #[trigger] regions[r], env1),
                spec_region_len(nodes1, regions[r], env1),
                a,
            );
            assert(spec_region_contains(spec_region_base(nodes2, regions[r], env2), spec_region_len(nodes2, regions[r], env2), a));
        }
        if spec_region_addr_readable(nodes2, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(
                spec_region_base(nodes2, #[trigger] regions[r], env2),
                spec_region_len(nodes2, regions[r], env2),
                a,
            );
            assert(spec_region_contains(spec_region_base(nodes1, regions[r], env1), spec_region_len(nodes1, regions[r], env1), a));
        }
        if spec_region_addr_writable(nodes1, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len()
                && spec_region_is_writable((#[trigger] regions[r]).kind)
                && spec_region_contains(spec_region_base(nodes1, regions[r], env1), spec_region_len(nodes1, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes2, regions[r], env2), spec_region_len(nodes2, regions[r], env2), a));
        }
        if spec_region_addr_writable(nodes2, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len()
                && spec_region_is_writable((#[trigger] regions[r]).kind)
                && spec_region_contains(spec_region_base(nodes2, regions[r], env2), spec_region_len(nodes2, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes1, regions[r], env1), spec_region_len(nodes1, regions[r], env1), a));
        }
        if spec_region_addr_sink(nodes1, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len()
                && (#[trigger] regions[r]).is_sink
                && spec_region_contains(spec_region_base(nodes1, regions[r], env1), spec_region_len(nodes1, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes2, regions[r], env2), spec_region_len(nodes2, regions[r], env2), a));
        }
        if spec_region_addr_sink(nodes2, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len()
                && (#[trigger] regions[r]).is_sink
                && spec_region_contains(spec_region_base(nodes2, regions[r], env2), spec_region_len(nodes2, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes1, regions[r], env1), spec_region_len(nodes1, regions[r], env1), a));
        }
        if spec_region_addr_dma(nodes1, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len()
                && (#[trigger] regions[r]).is_dma
                && spec_region_contains(spec_region_base(nodes1, regions[r], env1), spec_region_len(nodes1, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes2, regions[r], env2), spec_region_len(nodes2, regions[r], env2), a));
        }
        if spec_region_addr_dma(nodes2, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len()
                && (#[trigger] regions[r]).is_dma
                && spec_region_contains(spec_region_base(nodes2, regions[r], env2), spec_region_len(nodes2, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes1, regions[r], env1), spec_region_len(nodes1, regions[r], env1), a));
        }
    };
    assert(Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes1, regions, env1, a))
        =~= Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes2, regions, env2, a)));
    assert(Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_writable(nodes1, regions, env1, a))
        =~= Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_writable(nodes2, regions, env2, a)));
    assert(Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_sink(nodes1, regions, env1, a))
        =~= Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_sink(nodes2, regions, env2, a)));
    assert(Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_dma(nodes1, regions, env1, a))
        =~= Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_dma(nodes2, regions, env2, a)));
}

} // verus!

impl SecRange {
    pub const ZERO: SecRange = SecRange { start: 0, end: 0 };
}

impl SecRangeTable {
    pub const EMPTY: SecRangeTable = SecRangeTable {
        r0: SecRange::ZERO,
        r1: SecRange::ZERO,
        r2: SecRange::ZERO,
        r3: SecRange::ZERO,
        r4: SecRange::ZERO,
        r5: SecRange::ZERO,
        r6: SecRange::ZERO,
        r7: SecRange::ZERO,
    };
}
