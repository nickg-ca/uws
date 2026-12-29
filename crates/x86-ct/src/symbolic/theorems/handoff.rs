//! Boot-to-Serve Handoff Compatibility Checker & Composition Theorem.
//!
//! Formally bridges Milestone M2's post-boot `run_network` layout (`m2_boot_layout`)
//! and Milestone M3's steady-state `serve_loop` layout (`m3_serve_layout`):
//! - `check_boot_to_serve_layout_compatibility` (`0` preconditions, zero-alloc `#![no_std]`):
//!   verifies that `m2` and `m3` agree on `stack_top`, `isr_entry_rip`, `.rdata` permissions,
//!   readable/DMA byte maps, writable byte maps outside the 512 KiB stack, sink monotonicity,
//!   `RegionValInv` compatibility, and that every byte in every declared `HandoffSecretRange`
//!   is unconditionally `SecByte::Secret` in `m3`.
//! - `lemma_boot_to_serve_handoff_soundness`: proves that any two post-`boot_phase` concrete
//!   states `(s1, s2)` positioned at `serve_loop` entry that satisfy `m2`'s permission frame
//!   and region invariants and agree outside `secret_ranges` satisfy `spec_h_boot_1_m3_pair`,
//!   and therefore satisfy full M3 steady-state non-interference modulo `RP-1..RP-10` for all
//!   adversarial `ext_tape` and all `fuel: nat`.
//! - `lemma_boot_to_serve_handoff_non_vacuous`: concrete witness exercising stack-frame/ret-slot
//!   partitioning, `.rdata` splitting around `SecretRo`, sink strengthening (`is_sink = false -> true`),
//!   and `StridedSecretRanges` with differing secret bytes across `(s1, s2)`.

use crate::isa::model::*;
use crate::isa::semantics::*;
use crate::symbolic::bundle::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::exec::*;
use crate::symbolic::release::*;
use crate::symbolic::step::*;
use vstd::prelude::*;

verus! {

/// Half-open byte range `[base, base + len)` whose contents may differ arbitrarily across
/// two executions of `boot_phase` entering `serve_loop` (e.g., private keys, ticket keys,
/// `RAW_ORIGIN_VERIFY_TOKEN`, `isn_secret`, or `serve_loop`'s `StackFrame`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HandoffSecretRange {
    pub base: u64,
    pub len: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpanCoverMode {
    Readable,
    Writable,
    WritableOrStack { stack_lo: u64, stack_top: u64 },
    Sink,
    Dma,
    ReadOnlyData,
    SecretRo,
    PubRo,
}

// ============================================================================
// 1. Constant Region Spans & Pairwise Disjointness Helpers
// ============================================================================

pub open spec fn spec_stack_lo(stack_top: u64) -> u64 {
    sub(stack_top, (512u64 * 1024u64) as u64)
}

pub open spec fn spec_is_ro_section_kind(k: RegionKind) -> bool {
    match k {
        RegionKind::ImageRdata | RegionKind::PublicRo | RegionKind::SecretRo => true,
        _ => false,
    }
}

fn is_ro_section_kind_exec(k: RegionKind) -> (yes: bool)
    ensures yes == spec_is_ro_section_kind(k),
{
    match k {
        RegionKind::ImageRdata | RegionKind::PublicRo | RegionKind::SecretRo => true,
        _ => false,
    }
}

pub open spec fn spec_span_no_overflow(base: u64, len: u64) -> bool {
    (base as int) + (len as int) <= (u64::MAX as int) + 1
}

fn check_span_no_overflow(base: u64, len: u64) -> (ok: bool)
    ensures ok == spec_span_no_overflow(base, len),
{
    if len == 0 {
        true
    } else {
        (len - 1) <= (u64::MAX - base)
    }
}

pub open spec fn spec_const_span(nodes: Seq<SymNode>, r: MemRegionSpec) -> Option<(u64, u64)> {
    if (r.base_node as int) < nodes.len() && (r.len_node as int) < nodes.len() {
        match (nodes[r.base_node as int], nodes[r.len_node as int]) {
            (SymNode::Const(b), SymNode::Const(l)) =>
                if spec_span_no_overflow(b, l) {
                    Some((b, l))
                } else {
                    None
                },
            _ => None,
        }
    } else {
        None
    }
}

fn exec_const_span(nodes: &[SymNode], r: MemRegionSpec) -> (res: Option<(u64, u64)>)
    ensures res == spec_const_span(nodes@, r),
{
    if (r.base_node as usize) >= nodes.len() || (r.len_node as usize) >= nodes.len() {
        return None;
    }
    match (nodes[r.base_node as usize], nodes[r.len_node as usize]) {
        (SymNode::Const(b), SymNode::Const(l)) => {
            if check_span_no_overflow(b, l) {
                Some((b, l))
            } else {
                None
            }
        }
        _ => None,
    }
}

proof fn lemma_const_span_eval(
    nodes: Seq<SymNode>,
    r: MemRegionSpec,
    b: u64,
    l: u64,
    env: PubEnv,
)
    requires
        spec_const_span(nodes, r) == Some((b, l)),
    ensures
        spec_region_base(nodes, r, env) == b,
        spec_region_len(nodes, r, env) == l,
        spec_span_no_overflow(b, l),
{
    lemma_eval_const_node(nodes, r.base_node as nat, b, env);
    lemma_eval_const_node(nodes, r.len_node as nat, l, env);
}

pub open spec fn spec_all_regions_const_disjoint(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
) -> bool {
    (forall|i: int| 0 <= i < regions.len() ==> spec_const_span(nodes, #[trigger] regions[i]).is_some())
        && (forall|i: int, j: int|
            0 <= i < regions.len() && 0 <= j < regions.len() && i != j ==> {
                let si = spec_const_span(nodes, #[trigger] regions[i]).unwrap();
                let sj = spec_const_span(nodes, #[trigger] regions[j]).unwrap();
                spec_ranges_disjoint(si.0, si.1 as nat, sj.0, sj.1 as nat)
            })
}

fn check_ranges_disjoint_exec(b1: u64, l1: u64, b2: u64, l2: u64) -> (ok: bool)
    requires
        spec_span_no_overflow(b1, l1),
        spec_span_no_overflow(b2, l2),
    ensures
        ok == spec_ranges_disjoint(b1, l1 as nat, b2, l2 as nat),
{
    if l1 == 0 || l2 == 0 {
        true
    } else {
        let last1 = b1 + (l1 - 1);
        let last2 = b2 + (l2 - 1);
        last1 < b2 || last2 < b1
    }
}

fn check_all_regions_const_disjoint(nodes: &[SymNode], regions: &[MemRegionSpec]) -> (ok: bool)
    ensures ok == spec_all_regions_const_disjoint(nodes@, regions@),
{
    let n = regions.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == regions@.len(),
            forall|k: int| 0 <= k < i ==> spec_const_span(nodes@, #[trigger] regions@[k]).is_some(),
        decreases n - i,
    {
        if exec_const_span(nodes, regions[i]).is_none() {
            return false;
        }
        i += 1;
    }
    let mut a: usize = 0;
    while a < n
        invariant
            0 <= a <= n,
            n == regions@.len(),
            forall|k: int| 0 <= k < n ==> spec_const_span(nodes@, #[trigger] regions@[k]).is_some(),
            forall|i: int, j: int|
                0 <= i < a && 0 <= j < n && i != j ==> {
                    let si = spec_const_span(nodes@, #[trigger] regions@[i]).unwrap();
                    let sj = spec_const_span(nodes@, #[trigger] regions@[j]).unwrap();
                    spec_ranges_disjoint(si.0, si.1 as nat, sj.0, sj.1 as nat)
                },
        decreases n - a,
    {
        let (b1, l1) = match exec_const_span(nodes, regions[a]) {
            Some(p) => p,
            None => return false,
        };
        let mut b: usize = 0;
        while b < n
            invariant
                0 <= a < n,
                0 <= b <= n,
                n == regions@.len(),
                spec_const_span(nodes@, regions@[a as int]) == Some((b1, l1)),
                spec_span_no_overflow(b1, l1),
                forall|k: int| 0 <= k < n ==> spec_const_span(nodes@, #[trigger] regions@[k]).is_some(),
                forall|j: int|
                    0 <= j < b && (a as int) != j ==> {
                        let sj = spec_const_span(nodes@, #[trigger] regions@[j]).unwrap();
                        spec_ranges_disjoint(b1, l1 as nat, sj.0, sj.1 as nat)
                    },
            decreases n - b,
        {
            if a != b {
                let (b2, l2) = match exec_const_span(nodes, regions[b]) {
                    Some(p) => p,
                    None => return false,
                };
                if !check_ranges_disjoint_exec(b1, l1, b2, l2) {
                    proof {
                        assert(!spec_ranges_disjoint(
                            spec_const_span(nodes@, regions@[a as int]).unwrap().0,
                            spec_const_span(nodes@, regions@[a as int]).unwrap().1 as nat,
                            spec_const_span(nodes@, regions@[b as int]).unwrap().0,
                            spec_const_span(nodes@, regions@[b as int]).unwrap().1 as nat,
                        ));
                    }
                    return false;
                }
            }
            b += 1;
        }
        a += 1;
    }
    true
}

pub open spec fn spec_span_in_range(b: u64, l: u64, outer_b: u64, outer_l: u64) -> bool {
    (outer_b as int) <= (b as int) && (b as int) + (l as int) <= (outer_b as int) + (outer_l as int)
}

fn check_span_in_range_exec(b: u64, l: u64, outer_b: u64, outer_l: u64) -> (ok: bool)
    requires
        spec_span_no_overflow(b, l),
        spec_span_no_overflow(outer_b, outer_l),
    ensures
        ok == spec_span_in_range(b, l, outer_b, outer_l),
{
    if l == 0 {
        // For an empty span, require `outer_b <= b <= outer_b + outer_l`.
        outer_b <= b && (b - outer_b) <= outer_l
    } else if outer_l == 0 {
        false
    } else {
        outer_b <= b && (b - outer_b) <= outer_l && l <= outer_l - (b - outer_b)
    }
}

// ============================================================================
// 2. Zero-Allocation Interval Coverage Checker
// ============================================================================

pub open spec fn spec_region_matches_cover_mode(r: MemRegionSpec, mode: SpanCoverMode) -> bool {
    match mode {
        SpanCoverMode::Readable => true,
        SpanCoverMode::Writable => spec_region_is_writable(r.kind),
        SpanCoverMode::WritableOrStack { .. } => spec_region_is_writable(r.kind),
        SpanCoverMode::Sink => r.is_sink,
        SpanCoverMode::Dma => r.is_dma,
        SpanCoverMode::ReadOnlyData => spec_is_ro_section_kind(r.kind) && !r.is_sink && !r.is_dma,
        SpanCoverMode::SecretRo => r.kind == RegionKind::SecretRo,
        SpanCoverMode::PubRo => spec_region_is_pub_ro(r.kind),
    }
}

fn region_matches_cover_mode_exec(r: MemRegionSpec, mode: SpanCoverMode) -> (ok: bool)
    ensures ok == spec_region_matches_cover_mode(r, mode),
{
    match mode {
        SpanCoverMode::Readable => true,
        SpanCoverMode::Writable | SpanCoverMode::WritableOrStack { .. } => region_is_writable_exec(r.kind),
        SpanCoverMode::Sink => r.is_sink,
        SpanCoverMode::Dma => r.is_dma,
        SpanCoverMode::ReadOnlyData => is_ro_section_kind_exec(r.kind) && !r.is_sink && !r.is_dma,
        SpanCoverMode::SecretRo => region_kind_eq_exec(r.kind, RegionKind::SecretRo),
        SpanCoverMode::PubRo => region_is_pub_ro_exec(r.kind),
    }
}

pub open spec fn spec_addr_covered_by_mode(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    mode: SpanCoverMode,
    a: u64,
) -> bool {
    (match mode {
        SpanCoverMode::WritableOrStack { stack_lo, stack_top } =>
            (stack_lo as int) <= (a as int) && (a as int) < (stack_top as int),
        _ => false,
    })
        || (exists|j: int|
            0 <= j < regions.len()
            && spec_region_matches_cover_mode(#[trigger] regions[j], mode)
            && ({
                let sp = spec_const_span(nodes, regions[j]);
                sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
            }))
}

fn check_span_covered(
    base: u64,
    len: u64,
    nodes: &[SymNode],
    regions: &[MemRegionSpec],
    mode: SpanCoverMode,
) -> (ok: bool)
    requires
        spec_span_no_overflow(base, len),
        spec_all_regions_const_disjoint(nodes@, regions@),
    ensures
        ok ==> forall|a: u64| spec_region_contains(base, len, a) ==>
            spec_addr_covered_by_mode(nodes@, regions@, mode, a),
{
    let mut done: u64 = 0;
    while done < len
        invariant
            0 <= done <= len,
            spec_span_no_overflow(base, len),
            spec_all_regions_const_disjoint(nodes@, regions@),
            forall|a: u64| (base as int) <= (a as int) && (a as int) < (base as int) + (done as int) ==>
                spec_addr_covered_by_mode(nodes@, regions@, mode, a),
        decreases len - done,
    {
        let cur: u64 = base + done;
        let rem: u64 = len - done;
        let mut step: u64 = 0;

        if let SpanCoverMode::WritableOrStack { stack_lo, stack_top } = mode {
            if stack_lo <= cur && cur < stack_top {
                let avail = stack_top - cur;
                step = if avail < rem { avail } else { rem };
                proof {
                    assert forall|a: u64| (base as int) <= (a as int) && (a as int) < (base as int) + ((done + step) as int) implies
                        spec_addr_covered_by_mode(nodes@, regions@, mode, a)
                    by {
                        if (a as int) >= (base as int) + (done as int) {
                            assert((stack_lo as int) <= (a as int) && (a as int) < (stack_top as int));
                        }
                    };
                }
            }
        }

        if step == 0 {
            let mut j: usize = 0;
            while j < regions.len()
                invariant
                    0 <= j <= regions@.len(),
                    done < len,
                    cur == base + done,
                    rem == len - done,
                    spec_span_no_overflow(base, len),
                    spec_all_regions_const_disjoint(nodes@, regions@),
                    step > 0 ==> (
                        step <= rem
                        && exists|k: int|
                            0 <= k < regions@.len()
                            && spec_region_matches_cover_mode(#[trigger] regions@[k], mode)
                            && ({
                                let sp = spec_const_span(nodes@, regions@[k]);
                                sp.is_some()
                                    && (sp.unwrap().0 as int) <= (cur as int)
                                    && (cur as int) + (step as int) <= (sp.unwrap().0 as int) + (sp.unwrap().1 as int)
                            })
                    ),
                decreases regions@.len() - j,
            {
                let reg = regions[j];
                if region_matches_cover_mode_exec(reg, mode) {
                    if let Some((rb, rl)) = exec_const_span(nodes, reg) {
                        if rb <= cur && cur - rb < rl {
                            let avail = rl - (cur - rb);
                            step = if avail < rem { avail } else { rem };
                            proof {
                                assert(0 <= (j as int) < regions@.len());
                                assert(spec_region_matches_cover_mode(regions@[j as int], mode));
                                assert(spec_const_span(nodes@, regions@[j as int]) == Some((rb, rl)));
                                assert((cur as int) + (step as int) <= (rb as int) + (rl as int));
                            }
                            break;
                        }
                    }
                }
                j += 1;
            }
            if step == 0 {
                return false;
            }
            proof {
                let k = choose|k: int|
                    0 <= k < regions@.len()
                    && spec_region_matches_cover_mode(#[trigger] regions@[k], mode)
                    && ({
                        let sp = spec_const_span(nodes@, regions@[k]);
                        sp.is_some()
                            && (sp.unwrap().0 as int) <= (cur as int)
                            && (cur as int) + (step as int) <= (sp.unwrap().0 as int) + (sp.unwrap().1 as int)
                    });
                let sp = spec_const_span(nodes@, regions@[k]).unwrap();
                assert forall|a: u64| (base as int) <= (a as int) && (a as int) < (base as int) + ((done + step) as int) implies
                    spec_addr_covered_by_mode(nodes@, regions@, mode, a)
                by {
                    if (a as int) >= (base as int) + (done as int) {
                        assert(spec_region_contains(sp.0, sp.1, a));
                    }
                };
            }
        }
        done += step;
    }
    true
}

// ============================================================================
// 3. Secret Range Coverage & Region Invariant Transfer
// ============================================================================

pub open spec fn spec_in_any_handoff_secret_range(
    secret_ranges: Seq<HandoffSecretRange>,
    a: u64,
) -> bool {
    exists|i: int|
        0 <= i < secret_ranges.len()
        && spec_region_contains((#[trigger] secret_ranges[i]).base, secret_ranges[i].len, a)
}

pub open spec fn spec_overrides_preserve_secret(
    overrides: Seq<TrackedMemByte>,
    r_idx: u8,
    lo: u64,
    len: u64,
) -> bool {
    forall|i: int|
        0 <= i < overrides.len()
        && (#[trigger] overrides[i]).region_idx == r_idx
        && lo <= (overrides[i].off as u64)
        && ((overrides[i].off as u64) - lo) < len
        ==> overrides[i].val == AbsByte::Secret
}

fn check_overrides_preserve_secret(
    overrides: &[TrackedMemByte],
    r_idx: u8,
    lo: u64,
    len: u64,
) -> (ok: bool)
    ensures ok == spec_overrides_preserve_secret(overrides@, r_idx, lo, len),
{
    let mut i: usize = 0;
    while i < overrides.len()
        invariant
            0 <= i <= overrides@.len(),
            forall|k: int|
                0 <= k < i
                && (#[trigger] overrides@[k]).region_idx == r_idx
                && lo <= (overrides@[k].off as u64)
                && ((overrides@[k].off as u64) - lo) < len
                ==> overrides@[k].val == AbsByte::Secret,
        decreases overrides@.len() - i,
    {
        let ov = overrides[i];
        if ov.region_idx == r_idx {
            let ov_off = ov.off as u64;
            if lo <= ov_off && (ov_off - lo) < len {
                if !abs_byte_eq_exec(ov.val, AbsByte::Secret) {
                    return false;
                }
            }
        }
        i += 1;
    }
    true
}

proof fn lemma_lookup_override_opt_secret(
    overrides: Seq<TrackedMemByte>,
    r_idx: u8,
    lo: u64,
    len: u64,
    off: int,
)
    requires
        spec_overrides_preserve_secret(overrides, r_idx, lo, len),
        (lo as int) <= off && off < (lo as int) + (len as int),
    ensures
        match spec_lookup_override_opt(overrides, r_idx, off) {
            None => true,
            Some(ab) => ab == AbsByte::Secret,
        },
    decreases overrides.len(),
{
    if overrides.len() > 0 {
        let last_idx = overrides.len() - 1;
        let last = overrides[last_idx];
        if last.region_idx == r_idx && (last.off as int) == off {
            assert(lo <= (last.off as u64) && ((last.off as u64) - lo) < len);
            assert(last.val == AbsByte::Secret);
        } else {
            let pref = overrides.drop_last();
            assert(spec_overrides_preserve_secret(pref, r_idx, lo, len)) by {
                assert forall|i: int|
                    0 <= i < pref.len()
                    && (#[trigger] pref[i]).region_idx == r_idx
                    && lo <= (pref[i].off as u64)
                    && ((pref[i].off as u64) - lo) < len
                implies pref[i].val == AbsByte::Secret by {
                    assert(pref[i] == overrides[i]);
                };
            };
            lemma_lookup_override_opt_secret(pref, r_idx, lo, len, off);
        }
    }
}

pub open spec fn spec_region_default_secret_on_slice(
    r: MemRegionSpec,
    lo: u64,
    len: u64,
) -> bool {
    len == 0
        || r.kind == RegionKind::SecretRo
        || (spec_region_uses_overrides(r.kind)
            && match r.default_class {
                RegionDefault::Secret => true,
                RegionDefault::PubUnknown => false,
                RegionDefault::StridedPubPrefix { stride, pub_prefix_len } =>
                    stride > 0
                        && (lo as int) / (stride as int) == ((lo as int) + (len as int) - 1) / (stride as int)
                        && (lo as int) % (stride as int) >= (pub_prefix_len as int),
                RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } =>
                    stride > 0
                        && (lo as int) / (stride as int) == ((lo as int) + (len as int) - 1) / (stride as int)
                        && spec_range_inside_one_secret_range(
                            num_ranges,
                            ranges,
                            (lo as int) % (stride as int),
                            (((lo as int) + (len as int) - 1) % (stride as int)) + 1,
                        ),
            })
}

fn check_region_default_secret_on_slice(
    r: MemRegionSpec,
    lo: u64,
    len: u64,
) -> (ok: bool)
    requires
        spec_span_no_overflow(lo, len),
    ensures
        ok == spec_region_default_secret_on_slice(r, lo, len),
{
    if len == 0 || region_kind_eq_exec(r.kind, RegionKind::SecretRo) {
        return true;
    }
    if !region_uses_overrides_exec(r.kind) {
        return false;
    }
    let last: u64 = lo + (len - 1);
    match r.default_class {
        RegionDefault::Secret => true,
        RegionDefault::PubUnknown => false,
        RegionDefault::StridedPubPrefix { stride, pub_prefix_len } => {
            if stride == 0 {
                return false;
            }
            let su = stride as u64;
            (lo / su) == (last / su) && (lo % su) >= (pub_prefix_len as u64)
        }
        RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } => {
            if stride == 0 {
                return false;
            }
            let su = stride as u64;
            if (lo / su) != (last / su) {
                return false;
            }
            let rem_lo = lo % su;
            let rem_hi = (last % su) + 1;
            check_range_inside_one_secret_range(num_ranges, ranges, rem_lo, rem_hi)
        }
    }
}

proof fn lemma_same_stride_rem_bounds(lo: int, last: int, off: int, stride: int)
    requires
        stride > 0,
        0 <= lo && lo <= off && off <= last,
        lo / stride == last / stride,
    ensures
        lo % stride <= off % stride && off % stride <= last % stride,
{
    let q = lo / stride;
    assert(lo == q * stride + (lo % stride) && 0 <= lo % stride && lo % stride < stride) by (nonlinear_arith)
        requires stride > 0, 0 <= lo, q == lo / stride;
    assert(last == q * stride + (last % stride) && 0 <= last % stride && last % stride < stride) by (nonlinear_arith)
        requires stride > 0, 0 <= last, q == last / stride;
    assert(off / stride == q && off % stride == off - q * stride) by (nonlinear_arith)
        requires
            stride > 0,
            lo == q * stride + (lo % stride),
            last == q * stride + (last % stride),
            lo <= off && off <= last,
            0 <= lo % stride && lo % stride < stride,
            0 <= last % stride && last % stride < stride;
}

pub open spec fn spec_handoff_secret_range_covered(
    m3: SteadyStateLayout,
    sr: HandoffSecretRange,
) -> bool {
    spec_span_no_overflow(sr.base, sr.len)
        && (sr.len == 0
            || exists|r_idx: int|
                0 <= r_idx < m3.regions.len()
                && ({
                    let reg = #[trigger] m3.regions[r_idx];
                    let sp = spec_const_span(m3.func_nodes, reg);
                    sp.is_some()
                        && spec_span_in_range(sr.base, sr.len, sp.unwrap().0, sp.unwrap().1)
                        && (reg.kind == RegionKind::SecretRo
                            || (spec_region_uses_overrides(reg.kind)
                                && spec_region_default_secret_on_slice(reg, sub(sr.base, sp.unwrap().0), sr.len)
                                && spec_overrides_preserve_secret(m3.entry_overrides, r_idx as u8, sub(sr.base, sp.unwrap().0), sr.len)))
                }))
}

fn check_handoff_secret_range_covered(
    m3: &SteadyStateLayoutExec<'_>,
    sr: HandoffSecretRange,
) -> (ok: bool)
    requires
        m3.regions@.len() <= 255,
        spec_all_regions_const_disjoint(m3.func_nodes@, m3.regions@),
    ensures
        ok == spec_handoff_secret_range_covered(m3@, sr),
{
    if !check_span_no_overflow(sr.base, sr.len) {
        return false;
    }
    if sr.len == 0 {
        return true;
    }
    let mut r_idx: usize = 0;
    while r_idx < m3.regions.len()
        invariant
            0 <= r_idx <= m3.regions@.len(),
            m3.regions@.len() <= 255,
            sr.len > 0,
            spec_span_no_overflow(sr.base, sr.len),
            spec_all_regions_const_disjoint(m3.func_nodes@, m3.regions@),
            forall|k: int| 0 <= k < r_idx ==> !({
                let reg = #[trigger] m3.regions@[k];
                let sp = spec_const_span(m3.func_nodes@, reg);
                sp.is_some()
                    && spec_span_in_range(sr.base, sr.len, sp.unwrap().0, sp.unwrap().1)
                    && (reg.kind == RegionKind::SecretRo
                        || (spec_region_uses_overrides(reg.kind)
                            && spec_region_default_secret_on_slice(reg, sub(sr.base, sp.unwrap().0), sr.len)
                            && spec_overrides_preserve_secret(m3.entry_overrides@, k as u8, sub(sr.base, sp.unwrap().0), sr.len)))
            }),
        decreases m3.regions@.len() - r_idx,
    {
        let reg = m3.regions[r_idx];
        if let Some((rb, rl)) = exec_const_span(m3.func_nodes, reg) {
            if check_span_in_range_exec(sr.base, sr.len, rb, rl) {
                if region_kind_eq_exec(reg.kind, RegionKind::SecretRo) {
                    return true;
                }
                let lo: u64 = sr.base - rb;
                if region_uses_overrides_exec(reg.kind)
                    && check_region_default_secret_on_slice(reg, lo, sr.len)
                    && check_overrides_preserve_secret(m3.entry_overrides, r_idx as u8, lo, sr.len)
                {
                    return true;
                }
            }
        }
        r_idx += 1;
    }
    false
}

proof fn lemma_handoff_secret_range_is_secret(
    m3: SteadyStateLayout,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    sr: HandoffSecretRange,
    a: u64,
)
    requires
        spec_all_regions_const_disjoint(m3.func_nodes, m3.regions),
        spec_regions_env_valid(m3.func_nodes, m3.regions, rdata_base, rdata, env),
        spec_handoff_secret_range_covered(m3, sr),
        spec_region_contains(sr.base, sr.len, a),
    ensures
        spec_layout_entry_rel(m3, env).mem[a] == SecByte::Secret,
{
    assert(sr.len > 0);
    let r_idx = choose|r_idx: int|
        0 <= r_idx < m3.regions.len()
        && ({
            let reg = #[trigger] m3.regions[r_idx];
            let sp = spec_const_span(m3.func_nodes, reg);
            sp.is_some()
                && spec_span_in_range(sr.base, sr.len, sp.unwrap().0, sp.unwrap().1)
                && (reg.kind == RegionKind::SecretRo
                    || (spec_region_uses_overrides(reg.kind)
                        && spec_region_default_secret_on_slice(reg, sub(sr.base, sp.unwrap().0), sr.len)
                        && spec_overrides_preserve_secret(m3.entry_overrides, r_idx as u8, sub(sr.base, sp.unwrap().0), sr.len)))
        });
    let reg = m3.regions[r_idx];
    let (rb, rl) = spec_const_span(m3.func_nodes, reg).unwrap();
    lemma_const_span_eval(m3.func_nodes, reg, rb, rl, env);
    assert(spec_region_contains(rb, rl, a));
    lemma_all_u64_contains(a);
    lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, r_idx, a, 0);
    if reg.kind == RegionKind::SecretRo {
        assert(spec_region_one_byte(m3.func_nodes, reg, r_idx as u8, m3.entry_overrides, env, a) == SecByte::Secret);
    } else {
        let lo = sub(sr.base, rb);
        let off = (a as int) - (rb as int);
        assert((lo as int) <= off && off < (lo as int) + (sr.len as int));
        lemma_lookup_override_opt_secret(m3.entry_overrides, r_idx as u8, lo, sr.len, off);
        match spec_lookup_override_opt(m3.entry_overrides, r_idx as u8, off) {
            Some(ab) => {
                assert(ab == AbsByte::Secret);
            }
            None => {
                match reg.default_class {
                    RegionDefault::Secret => {}
                    RegionDefault::PubUnknown => {
                        assert(false);
                    }
                    RegionDefault::StridedPubPrefix { stride, pub_prefix_len } => {
                        let last = (lo as int) + (sr.len as int) - 1;
                        lemma_same_stride_rem_bounds(lo as int, last, off, stride as int);
                        assert(!spec_region_default_is_pub(reg.default_class, off));
                    }
                    RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } => {
                        let last = (lo as int) + (sr.len as int) - 1;
                        lemma_same_stride_rem_bounds(lo as int, last, off, stride as int);
                        lemma_range_inside_implies_in_secret_ranges(
                            num_ranges,
                            ranges,
                            (lo as int) % (stride as int),
                            (last % (stride as int)) + 1,
                            off % (stride as int),
                        );
                        assert(!spec_region_default_is_pub(reg.default_class, off));
                    }
                }
            }
        }
    }
}

pub open spec fn spec_inv_matches_layout(
    m2: SteadyStateLayout,
    inv2: RegionValInv,
    m3: SteadyStateLayout,
    inv3: RegionValInv,
) -> bool {
    (inv2.region_idx as int) < m2.regions.len()
        && (inv3.region_idx as int) < m3.regions.len()
        && spec_const_span(m2.func_nodes, m2.regions[inv2.region_idx as int]).is_some()
        && spec_const_span(m2.func_nodes, m2.regions[inv2.region_idx as int])
            == spec_const_span(m3.func_nodes, m3.regions[inv3.region_idx as int])
        && inv2.start_off == inv3.start_off
        && inv2.end_off == inv3.end_off
        && inv2.stride == inv3.stride
        && inv2.field_off == inv3.field_off
        && match (inv2.kind, inv3.kind) {
            (
                RegionValInvKind::WordRange { width: w2, lo: l2, hi: h2 },
                RegionValInvKind::WordRange { width: w3, lo: l3, hi: h3 },
            ) => w2 == w3 && l2 == l3 && h2 == h3,
            (
                RegionValInvKind::PtrInRegion { target_region: t2, min_rem_len: mr2, .. },
                RegionValInvKind::PtrInRegion { target_region: t3, min_rem_len: mr3, .. },
            ) =>
                (t2 as int) < m2.regions.len()
                    && (t3 as int) < m3.regions.len()
                    && mr2 == mr3
                    && spec_const_span(m2.func_nodes, m2.regions[t2 as int]).is_some()
                    && spec_const_span(m2.func_nodes, m2.regions[t2 as int])
                        == spec_const_span(m3.func_nodes, m3.regions[t3 as int]),
            _ => false,
        }
}

fn check_inv_matches_layout(
    m2: &SteadyStateLayoutExec<'_>,
    inv2: RegionValInv,
    m3: &SteadyStateLayoutExec<'_>,
    inv3: RegionValInv,
) -> (ok: bool)
    ensures ok == spec_inv_matches_layout(m2@, inv2, m3@, inv3),
{
    if (inv2.region_idx as usize) >= m2.regions.len() || (inv3.region_idx as usize) >= m3.regions.len() {
        return false;
    }
    let s2 = exec_const_span(m2.func_nodes, m2.regions[inv2.region_idx as usize]);
    let s3 = exec_const_span(m3.func_nodes, m3.regions[inv3.region_idx as usize]);
    let src_ok = match (s2, s3) {
        (Some((b2, l2)), Some((b3, l3))) => b2 == b3 && l2 == l3,
        _ => false,
    };
    if !src_ok
        || inv2.start_off != inv3.start_off
        || inv2.end_off != inv3.end_off
        || inv2.stride != inv3.stride
        || inv2.field_off != inv3.field_off
    {
        return false;
    }
    match (inv2.kind, inv3.kind) {
        (
            RegionValInvKind::WordRange { width: w2, lo: l2, hi: h2 },
            RegionValInvKind::WordRange { width: w3, lo: l3, hi: h3 },
        ) => width_eq_exec(w2, w3) && l2 == l3 && h2 == h3,
        (
            RegionValInvKind::PtrInRegion { target_region: t2, min_rem_len: mr2, .. },
            RegionValInvKind::PtrInRegion { target_region: t3, min_rem_len: mr3, .. },
        ) => {
            if (t2 as usize) >= m2.regions.len() || (t3 as usize) >= m3.regions.len() || mr2 != mr3 {
                return false;
            }
            let ts2 = exec_const_span(m2.func_nodes, m2.regions[t2 as usize]);
            let ts3 = exec_const_span(m3.func_nodes, m3.regions[t3 as usize]);
            match (ts2, ts3) {
                (Some((tb2, tl2)), Some((tb3, tl3))) => tb2 == tb3 && tl2 == tl3,
                _ => false,
            }
        }
        _ => false,
    }
}

pub open spec fn spec_inv_matched_in_m2(
    m2: SteadyStateLayout,
    m3: SteadyStateLayout,
    inv3: RegionValInv,
) -> bool {
    exists|i: int| 0 <= i < m2.region_invs.len()
        && #[trigger] spec_inv_matches_layout(m2, m2.region_invs[i], m3, inv3)
}

pub open spec fn spec_region_invs_compatible(
    m2: SteadyStateLayout,
    m3: SteadyStateLayout,
) -> bool {
    forall|j: int| 0 <= j < m3.region_invs.len() ==>
        spec_inv_matched_in_m2(m2, m3, #[trigger] m3.region_invs[j])
}

fn check_region_invs_compatible(
    m2: &SteadyStateLayoutExec<'_>,
    m3: &SteadyStateLayoutExec<'_>,
) -> (ok: bool)
    ensures ok == spec_region_invs_compatible(m2@, m3@),
{
    let mut j: usize = 0;
    while j < m3.region_invs.len()
        invariant
            0 <= j <= m3.region_invs@.len(),
            forall|k: int| 0 <= k < j ==>
                spec_inv_matched_in_m2(m2@, m3@, #[trigger] m3.region_invs@[k]),
        decreases m3.region_invs@.len() - j,
    {
        let inv3 = m3.region_invs[j];
        let mut found = false;
        let mut i: usize = 0;
        while i < m2.region_invs.len() && !found
            invariant
                0 <= i <= m2.region_invs@.len(),
                found ==> exists|k: int| 0 <= k < m2.region_invs@.len()
                    && #[trigger] spec_inv_matches_layout(m2@, m2.region_invs@[k], m3@, inv3),
                !found ==> forall|k: int| 0 <= k < i ==>
                    !spec_inv_matches_layout(m2@, m2.region_invs@[k], m3@, inv3),
            decreases (m2.region_invs@.len() - i) + (if !found { 1int } else { 0int }),
        {
            if check_inv_matches_layout(m2, m2.region_invs[i], m3, inv3) {
                found = true;
            } else {
                i += 1;
            }
        }
        if !found {
            proof {
                assert(i == m2.region_invs@.len());
                if spec_inv_matched_in_m2(m2@, m3@, inv3) {
                    let k = choose|k: int| 0 <= k < m2.region_invs@.len()
                        && #[trigger] spec_inv_matches_layout(m2@, m2.region_invs@[k], m3@, inv3);
                    assert(0 <= k < i);
                    assert(!spec_inv_matches_layout(m2@, m2.region_invs@[k], m3@, inv3));
                    assert(false);
                }
                assert(m3@.region_invs[j as int] == m3.region_invs@[j as int]);
                assert(!spec_inv_matched_in_m2(m2@, m3@, m3@.region_invs[j as int]));
                assert(!spec_region_invs_compatible(m2@, m3@));
            }
            return false;
        }
        proof {
            let k = choose|k: int| 0 <= k < m2.region_invs@.len()
                && #[trigger] spec_inv_matches_layout(m2@, m2.region_invs@[k], m3@, inv3);
            assert(m2@.region_invs[k] == m2.region_invs@[k]);
            assert(inv3 == m3.region_invs@[j as int]);
            assert(spec_inv_matches_layout(m2@, m2@.region_invs[k], m3@, m3.region_invs@[j as int]));
            assert(spec_inv_matched_in_m2(m2@, m3@, m3.region_invs@[j as int]));
        }
        j += 1;
    }
    true
}

proof fn lemma_handoff_region_invs_transfer(
    m2: SteadyStateLayout,
    m3: SteadyStateLayout,
    env_m2: PubEnv,
    env_m3: PubEnv,
    s: SpecConcreteState,
)
    requires
        spec_region_invs_compatible(m2, m3),
        spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2, s),
    ensures
        spec_region_invs_hold(m3.func_nodes, m3.regions, m3.region_invs, env_m3, s),
{
    assert forall|j: int| 0 <= j < m3.region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(m3.func_nodes, m3.regions, m3.region_invs[j], env_m3, s)
    by {
        let i = choose|i: int| 0 <= i < m2.region_invs.len()
            && #[trigger] spec_inv_matches_layout(m2, m2.region_invs[i], m3, m3.region_invs[j]);
        let inv2 = m2.region_invs[i];
        let inv3 = m3.region_invs[j];
        assert(spec_single_region_inv_holds(m2.func_nodes, m2.regions, inv2, env_m2, s));
        let (sb, sl) = spec_const_span(m2.func_nodes, m2.regions[inv2.region_idx as int]).unwrap();
        lemma_const_span_eval(m2.func_nodes, m2.regions[inv2.region_idx as int], sb, sl, env_m2);
        lemma_const_span_eval(m3.func_nodes, m3.regions[inv3.region_idx as int], sb, sl, env_m3);
        assert forall|off: int| #[trigger] spec_inv_slot_active(inv3, sl, off) implies
            spec_inv_value_ok(
                m3.func_nodes,
                m3.regions,
                inv3,
                env_m3,
                spec_post_mem_word_concrete(s.mem, (sb + off) as u64, inv3.spec_width()),
            )
        by {
            assert(spec_inv_slot_active(inv2, sl, off));
            assert(inv3.spec_width() == inv2.spec_width());
            let word = spec_post_mem_word_concrete(s.mem, (sb + off) as u64, inv2.spec_width());
            assert(spec_inv_value_ok(m2.func_nodes, m2.regions, inv2, env_m2, word));
            match (inv2.kind, inv3.kind) {
                (RegionValInvKind::WordRange { .. }, RegionValInvKind::WordRange { .. }) => {}
                (
                    RegionValInvKind::PtrInRegion { target_region: t2, .. },
                    RegionValInvKind::PtrInRegion { target_region: t3, .. },
                ) => {
                    let (tb, tl) = spec_const_span(m2.func_nodes, m2.regions[t2 as int]).unwrap();
                    lemma_const_span_eval(m2.func_nodes, m2.regions[t2 as int], tb, tl, env_m2);
                    lemma_const_span_eval(m3.func_nodes, m3.regions[t3 as int], tb, tl, env_m3);
                }
                _ => { assert(false); }
            }
        };
    };
}

// ============================================================================
// 4. Top-Level Boot-to-Serve Compatibility Spec & Exec Checker (0 Preconditions)
// ============================================================================

/// Machine-checked compatibility predicate between M2's post-boot `run_network` layout (`m2`)
/// and M3's steady-state `serve_loop` layout (`m3`) over `.rdata` `[rdata_base, rdata_base + rdata_len)`
/// and declared `secret_ranges`.
#[verifier::opaque]
pub open spec fn spec_boot_to_serve_layout_compatible(
    m2: SteadyStateLayout,
    m3: SteadyStateLayout,
    rdata_base: u64,
    rdata_len: u64,
    secret_ranges: Seq<HandoffSecretRange>,
) -> bool {
    let stack_lo = spec_stack_lo(m2.stack_top);
    m2.stack_top >= 512u64 * 1024u64
        && m3.stack_top == m2.stack_top
        && m2.isr_entry_rip == m3.isr_entry_rip
        && spec_span_no_overflow(rdata_base, rdata_len)
        && spec_regions_wf(m2.regions, m2.func_nodes.len() as int)
        && spec_regions_wf(m3.regions, m3.func_nodes.len() as int)
        && spec_overrides_wf(m3.entry_overrides, m3.regions.len() as int, m3.func_nodes.len() as int)
        && m2.regions.len() >= 1
        && m3.regions.len() >= 1
        && m2.regions[0].kind == RegionKind::StackFrame
        && m3.regions[0].kind == RegionKind::StackFrame
        && m3.regions[0].default_class == RegionDefault::Secret
        && spec_all_regions_const_disjoint(m2.func_nodes, m2.regions)
        && spec_all_regions_const_disjoint(m3.func_nodes, m3.regions)
        && spec_overrides_preserve_secret(
            m3.entry_overrides,
            0u8,
            0u64,
            spec_const_span(m3.func_nodes, m3.regions[0]).unwrap().1,
        )
        // Stack bounds & non-sink/non-DMA stack hygiene.
        && spec_span_in_range(
            spec_const_span(m2.func_nodes, m2.regions[0]).unwrap().0,
            spec_const_span(m2.func_nodes, m2.regions[0]).unwrap().1,
            add(stack_lo, 128u64),
            (512u64 * 1024u64 - 128u64) as u64,
        )
        && spec_span_in_range(
            spec_const_span(m3.func_nodes, m3.regions[0]).unwrap().0,
            spec_const_span(m3.func_nodes, m3.regions[0]).unwrap().1,
            add(stack_lo, 128u64),
            (512u64 * 1024u64 - 128u64) as u64,
        )
        && (forall|r: int| 0 <= r < m3.regions.len() ==> {
            let reg = #[trigger] m3.regions[r];
            let sp = spec_const_span(m3.func_nodes, reg).unwrap();
            match reg.kind {
                RegionKind::StackRetAddr { .. } =>
                    sp.1 == 8u64 && spec_span_in_range(sp.0, sp.1, stack_lo, (512u64 * 1024u64) as u64),
                RegionKind::ImageRdata =>
                    spec_span_in_range(sp.0, sp.1, rdata_base, rdata_len),
                _ => true,
            }
        })
        && (forall|r: int| 0 <= r < m2.regions.len() ==> {
            let reg = #[trigger] m2.regions[r];
            let sp = spec_const_span(m2.func_nodes, reg).unwrap();
            !spec_ranges_disjoint(sp.0, sp.1 as nat, stack_lo, (512u64 * 1024u64) as nat)
                ==> (!reg.is_sink && !reg.is_dma)
        })
        && (forall|r: int| 0 <= r < m3.regions.len() ==> {
            let reg = #[trigger] m3.regions[r];
            let sp = spec_const_span(m3.func_nodes, reg).unwrap();
            !spec_ranges_disjoint(sp.0, sp.1 as nat, stack_lo, (512u64 * 1024u64) as nat)
                ==> (!reg.is_sink && !reg.is_dma)
        })
        // Byte-granular permission & classification agreement across all `u64` addresses.
        && (forall|a: u64|
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Readable, a)
                == spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::Readable, a))
        && (forall|a: u64|
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Writable, a)
                ==> spec_addr_covered_by_mode(
                    m3.func_nodes,
                    m3.regions,
                    SpanCoverMode::WritableOrStack { stack_lo, stack_top: m2.stack_top },
                    a,
                ))
        && (forall|a: u64|
            spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::Writable, a)
                ==> spec_addr_covered_by_mode(
                    m2.func_nodes,
                    m2.regions,
                    SpanCoverMode::WritableOrStack { stack_lo, stack_top: m2.stack_top },
                    a,
                ))
        && (forall|a: u64|
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Sink, a)
                ==> spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::Sink, a))
        && (forall|a: u64|
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Dma, a)
                == spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::Dma, a))
        // `.rdata` read-only permissions & `SecretRo` monotonicity (never downgrade `SecretRo` to public).
        && (forall|a: u64| spec_region_contains(rdata_base, rdata_len, a) ==> (
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::ReadOnlyData, a)
            && spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::ReadOnlyData, a)
        ))
        && (forall|a: u64|
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::SecretRo, a)
                ==> spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::SecretRo, a))
        && (forall|a: u64|
            spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::PubRo, a)
                ==> spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::PubRo, a))
        // `RegionValInv` compatibility & `secret_ranges` unconditionally `Secret` in `m3`.
        && spec_region_invs_compatible(m2, m3)
        && (forall|i: int| 0 <= i < secret_ranges.len() ==>
            spec_handoff_secret_range_covered(m3, #[trigger] secret_ranges[i]))
}

/// Top-level Verus-verified boot-to-serve layout compatibility checker (`0` preconditions!).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn check_boot_to_serve_layout_compatibility(
    m2_boot_layout: &SteadyStateLayoutExec<'_>,
    m3_serve_layout: &SteadyStateLayoutExec<'_>,
    rdata_base: u64,
    rdata_len: u64,
    secret_ranges: &[HandoffSecretRange],
) -> (ok: bool)
    ensures
        ok ==> spec_boot_to_serve_layout_compatible(
            m2_boot_layout@,
            m3_serve_layout@,
            rdata_base,
            rdata_len,
            secret_ranges@,
        ),
{
    let stack_bytes: u64 = 512u64 * 1024u64;
    if m2_boot_layout.stack_top < stack_bytes
        || m3_serve_layout.stack_top != m2_boot_layout.stack_top
        || m2_boot_layout.isr_entry_rip != m3_serve_layout.isr_entry_rip
        || !check_span_no_overflow(rdata_base, rdata_len)
        || !check_regions_wf(m2_boot_layout.regions, m2_boot_layout.func_nodes.len())
        || !check_regions_wf(m3_serve_layout.regions, m3_serve_layout.func_nodes.len())
        || !check_overrides_wf(
            m3_serve_layout.entry_overrides,
            m3_serve_layout.regions.len(),
            m3_serve_layout.func_nodes.len(),
        )
        || m2_boot_layout.regions.len() == 0
        || m3_serve_layout.regions.len() == 0
        || !region_kind_eq_exec(m2_boot_layout.regions[0].kind, RegionKind::StackFrame)
        || !region_kind_eq_exec(m3_serve_layout.regions[0].kind, RegionKind::StackFrame)
        || !region_default_eq_exec(m3_serve_layout.regions[0].default_class, RegionDefault::Secret)
        || !check_all_regions_const_disjoint(m2_boot_layout.func_nodes, m2_boot_layout.regions)
        || !check_all_regions_const_disjoint(m3_serve_layout.func_nodes, m3_serve_layout.regions)
    {
        return false;
    }

    let stack_lo: u64 = m2_boot_layout.stack_top - stack_bytes;
    let stack_top: u64 = m2_boot_layout.stack_top;
    let non_isr_floor: u64 = stack_lo + 128u64;
    let non_isr_len: u64 = stack_bytes - 128u64;
    proof {
        assert(spec_span_no_overflow(stack_lo, stack_bytes));
        assert(spec_span_no_overflow(non_isr_floor, non_isr_len));
    }

    let (m2_fb, m2_fl) = match exec_const_span(m2_boot_layout.func_nodes, m2_boot_layout.regions[0]) {
        Some(p) => p,
        None => return false,
    };
    let (m3_fb, m3_fl) = match exec_const_span(m3_serve_layout.func_nodes, m3_serve_layout.regions[0]) {
        Some(p) => p,
        None => return false,
    };
    if !check_overrides_preserve_secret(m3_serve_layout.entry_overrides, 0u8, 0u64, m3_fl)
        || !check_span_in_range_exec(m2_fb, m2_fl, non_isr_floor, non_isr_len)
        || !check_span_in_range_exec(m3_fb, m3_fl, non_isr_floor, non_isr_len)
    {
        return false;
    }

    // Check `m2` stack hygiene & `m2 -> m3` region coverage.
    let w_or_stack = SpanCoverMode::WritableOrStack { stack_lo, stack_top };
    let mut i: usize = 0;
    while i < m2_boot_layout.regions.len()
        invariant
            0 <= i <= m2_boot_layout.regions@.len(),
            stack_lo == spec_stack_lo(m2_boot_layout.stack_top),
            stack_top == m2_boot_layout.stack_top,
            stack_bytes == (512u64 * 1024u64) as u64,
            stack_top >= 512u64 * 1024u64,
            spec_span_no_overflow(stack_lo, stack_bytes),
            w_or_stack == (SpanCoverMode::WritableOrStack { stack_lo, stack_top }),
            spec_all_regions_const_disjoint(m2_boot_layout.func_nodes@, m2_boot_layout.regions@),
            spec_all_regions_const_disjoint(m3_serve_layout.func_nodes@, m3_serve_layout.regions@),
            forall|k: int| 0 <= k < i ==> {
                let reg = #[trigger] m2_boot_layout.regions@[k];
                let sp = spec_const_span(m2_boot_layout.func_nodes@, reg).unwrap();
                (!spec_ranges_disjoint(sp.0, sp.1 as nat, stack_lo, (512u64 * 1024u64) as nat)
                    ==> (!reg.is_sink && !reg.is_dma))
                && (forall|a: u64| spec_region_contains(sp.0, sp.1, a) ==> (
                    spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Readable, a)
                    && (spec_region_is_writable(reg.kind)
                        ==> spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, w_or_stack, a))
                    && (reg.is_sink
                        ==> spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Sink, a))
                    && (reg.is_dma
                        ==> spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Dma, a))
                    && (reg.kind == RegionKind::SecretRo
                        ==> spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::SecretRo, a))
                ))
            },
        decreases m2_boot_layout.regions@.len() - i,
    {
        let reg = m2_boot_layout.regions[i];
        let (rb, rl) = match exec_const_span(m2_boot_layout.func_nodes, reg) {
            Some(p) => p,
            None => return false,
        };
        if !check_ranges_disjoint_exec(rb, rl, stack_lo, stack_bytes) && (reg.is_sink || reg.is_dma) {
            return false;
        }
        if !check_span_covered(rb, rl, m3_serve_layout.func_nodes, m3_serve_layout.regions, SpanCoverMode::Readable) {
            return false;
        }
        if region_is_writable_exec(reg.kind)
            && !check_span_covered(rb, rl, m3_serve_layout.func_nodes, m3_serve_layout.regions, w_or_stack)
        {
            return false;
        }
        if reg.is_sink
            && !check_span_covered(rb, rl, m3_serve_layout.func_nodes, m3_serve_layout.regions, SpanCoverMode::Sink)
        {
            return false;
        }
        if reg.is_dma
            && !check_span_covered(rb, rl, m3_serve_layout.func_nodes, m3_serve_layout.regions, SpanCoverMode::Dma)
        {
            return false;
        }
        if region_kind_eq_exec(reg.kind, RegionKind::SecretRo)
            && !check_span_covered(rb, rl, m3_serve_layout.func_nodes, m3_serve_layout.regions, SpanCoverMode::SecretRo)
        {
            return false;
        }
        i += 1;
    }

    // Check `m3` region invariants (`StackRetAddr`, `ImageRdata`, stack hygiene) & `m3 -> m2` coverage.
    let mut j: usize = 0;
    while j < m3_serve_layout.regions.len()
        invariant
            0 <= j <= m3_serve_layout.regions@.len(),
            stack_lo == spec_stack_lo(m2_boot_layout.stack_top),
            stack_top == m2_boot_layout.stack_top,
            stack_bytes == (512u64 * 1024u64) as u64,
            stack_top >= 512u64 * 1024u64,
            spec_span_no_overflow(stack_lo, stack_bytes),
            spec_span_no_overflow(rdata_base, rdata_len),
            w_or_stack == (SpanCoverMode::WritableOrStack { stack_lo, stack_top }),
            spec_all_regions_const_disjoint(m2_boot_layout.func_nodes@, m2_boot_layout.regions@),
            spec_all_regions_const_disjoint(m3_serve_layout.func_nodes@, m3_serve_layout.regions@),
            forall|k: int| 0 <= k < j ==> {
                let reg = #[trigger] m3_serve_layout.regions@[k];
                let sp = spec_const_span(m3_serve_layout.func_nodes@, reg).unwrap();
                (match reg.kind {
                    RegionKind::StackRetAddr { .. } =>
                        sp.1 == 8u64 && spec_span_in_range(sp.0, sp.1, stack_lo, (512u64 * 1024u64) as u64),
                    RegionKind::ImageRdata =>
                        spec_span_in_range(sp.0, sp.1, rdata_base, rdata_len),
                    _ => true,
                })
                && (!spec_ranges_disjoint(sp.0, sp.1 as nat, stack_lo, (512u64 * 1024u64) as nat)
                    ==> (!reg.is_sink && !reg.is_dma))
                && (forall|a: u64| spec_region_contains(sp.0, sp.1, a) ==> (
                    spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::Readable, a)
                    && (spec_region_is_writable(reg.kind)
                        ==> spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, w_or_stack, a))
                    && (reg.is_dma
                        ==> spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::Dma, a))
                    && (spec_region_is_pub_ro(reg.kind)
                        ==> spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::PubRo, a))
                ))
            },
        decreases m3_serve_layout.regions@.len() - j,
    {
        let reg = m3_serve_layout.regions[j];
        let (rb, rl) = match exec_const_span(m3_serve_layout.func_nodes, reg) {
            Some(p) => p,
            None => return false,
        };
        match reg.kind {
            RegionKind::StackRetAddr { .. } => {
                if rl != 8u64 || !check_span_in_range_exec(rb, rl, stack_lo, stack_bytes) {
                    return false;
                }
            }
            RegionKind::ImageRdata => {
                if !check_span_in_range_exec(rb, rl, rdata_base, rdata_len) {
                    return false;
                }
            }
            _ => {}
        }
        if !check_ranges_disjoint_exec(rb, rl, stack_lo, stack_bytes) && (reg.is_sink || reg.is_dma) {
            return false;
        }
        if !check_span_covered(rb, rl, m2_boot_layout.func_nodes, m2_boot_layout.regions, SpanCoverMode::Readable) {
            return false;
        }
        if region_is_writable_exec(reg.kind)
            && !check_span_covered(rb, rl, m2_boot_layout.func_nodes, m2_boot_layout.regions, w_or_stack)
        {
            return false;
        }
        if reg.is_dma
            && !check_span_covered(rb, rl, m2_boot_layout.func_nodes, m2_boot_layout.regions, SpanCoverMode::Dma)
        {
            return false;
        }
        if region_is_pub_ro_exec(reg.kind)
            && !check_span_covered(rb, rl, m2_boot_layout.func_nodes, m2_boot_layout.regions, SpanCoverMode::PubRo)
        {
            return false;
        }
        j += 1;
    }

    // Check `.rdata` read-only coverage in both layouts, `RegionValInv` compatibility, and `secret_ranges`.
    if !check_span_covered(rdata_base, rdata_len, m2_boot_layout.func_nodes, m2_boot_layout.regions, SpanCoverMode::ReadOnlyData)
        || !check_span_covered(rdata_base, rdata_len, m3_serve_layout.func_nodes, m3_serve_layout.regions, SpanCoverMode::ReadOnlyData)
        || !check_region_invs_compatible(m2_boot_layout, m3_serve_layout)
    {
        return false;
    }

    let mut s_idx: usize = 0;
    while s_idx < secret_ranges.len()
        invariant
            0 <= s_idx <= secret_ranges@.len(),
            m3_serve_layout.regions@.len() <= 255,
            spec_all_regions_const_disjoint(m3_serve_layout.func_nodes@, m3_serve_layout.regions@),
            forall|k: int| 0 <= k < s_idx ==>
                spec_handoff_secret_range_covered(m3_serve_layout@, #[trigger] secret_ranges@[k]),
        decreases secret_ranges@.len() - s_idx,
    {
        if !check_handoff_secret_range_covered(m3_serve_layout, secret_ranges[s_idx]) {
            return false;
        }
        s_idx += 1;
    }

    proof {
        reveal(spec_boot_to_serve_layout_compatible);
        assert forall|a: u64|
            spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::Readable, a)
                == spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Readable, a)
        by {
            if spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::Readable, a) {
                let k = choose|k: int|
                    0 <= k < m2_boot_layout.regions@.len()
                    && spec_region_matches_cover_mode(#[trigger] m2_boot_layout.regions@[k], SpanCoverMode::Readable)
                    && ({
                        let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]);
                        sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                    });
                let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]).unwrap();
                assert(spec_region_contains(sp.0, sp.1, a));
            }
            if spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Readable, a) {
                let k = choose|k: int|
                    0 <= k < m3_serve_layout.regions@.len()
                    && spec_region_matches_cover_mode(#[trigger] m3_serve_layout.regions@[k], SpanCoverMode::Readable)
                    && ({
                        let sp = spec_const_span(m3_serve_layout.func_nodes@, m3_serve_layout.regions@[k]);
                        sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                    });
                let sp = spec_const_span(m3_serve_layout.func_nodes@, m3_serve_layout.regions@[k]).unwrap();
                assert(spec_region_contains(sp.0, sp.1, a));
            }
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::Writable, a)
                implies spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, w_or_stack, a)
        by {
            let k = choose|k: int|
                0 <= k < m2_boot_layout.regions@.len()
                && spec_region_matches_cover_mode(#[trigger] m2_boot_layout.regions@[k], SpanCoverMode::Writable)
                && ({
                    let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]);
                    sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                });
            let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]).unwrap();
            assert(spec_region_is_writable(m2_boot_layout.regions@[k].kind));
            assert(spec_region_contains(sp.0, sp.1, a));
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Writable, a)
                implies spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, w_or_stack, a)
        by {
            let k = choose|k: int|
                0 <= k < m3_serve_layout.regions@.len()
                && spec_region_matches_cover_mode(#[trigger] m3_serve_layout.regions@[k], SpanCoverMode::Writable)
                && ({
                    let sp = spec_const_span(m3_serve_layout.func_nodes@, m3_serve_layout.regions@[k]);
                    sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                });
            let sp = spec_const_span(m3_serve_layout.func_nodes@, m3_serve_layout.regions@[k]).unwrap();
            assert(spec_region_is_writable(m3_serve_layout.regions@[k].kind));
            assert(spec_region_contains(sp.0, sp.1, a));
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::Sink, a)
                implies spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Sink, a)
        by {
            let k = choose|k: int|
                0 <= k < m2_boot_layout.regions@.len()
                && spec_region_matches_cover_mode(#[trigger] m2_boot_layout.regions@[k], SpanCoverMode::Sink)
                && ({
                    let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]);
                    sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                });
            let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]).unwrap();
            assert(m2_boot_layout.regions@[k].is_sink);
            assert(spec_region_contains(sp.0, sp.1, a));
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::Dma, a)
                == spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Dma, a)
        by {
            if spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::Dma, a) {
                let k = choose|k: int|
                    0 <= k < m2_boot_layout.regions@.len()
                    && spec_region_matches_cover_mode(#[trigger] m2_boot_layout.regions@[k], SpanCoverMode::Dma)
                    && ({
                        let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]);
                        sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                    });
                let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]).unwrap();
                assert(m2_boot_layout.regions@[k].is_dma);
                assert(spec_region_contains(sp.0, sp.1, a));
            }
            if spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::Dma, a) {
                let k = choose|k: int|
                    0 <= k < m3_serve_layout.regions@.len()
                    && spec_region_matches_cover_mode(#[trigger] m3_serve_layout.regions@[k], SpanCoverMode::Dma)
                    && ({
                        let sp = spec_const_span(m3_serve_layout.func_nodes@, m3_serve_layout.regions@[k]);
                        sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                    });
                let sp = spec_const_span(m3_serve_layout.func_nodes@, m3_serve_layout.regions@[k]).unwrap();
                assert(m3_serve_layout.regions@[k].is_dma);
                assert(spec_region_contains(sp.0, sp.1, a));
            }
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::SecretRo, a)
                implies spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::SecretRo, a)
        by {
            let k = choose|k: int|
                0 <= k < m2_boot_layout.regions@.len()
                && spec_region_matches_cover_mode(#[trigger] m2_boot_layout.regions@[k], SpanCoverMode::SecretRo)
                && ({
                    let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]);
                    sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                });
            let sp = spec_const_span(m2_boot_layout.func_nodes@, m2_boot_layout.regions@[k]).unwrap();
            assert(m2_boot_layout.regions@[k].kind == RegionKind::SecretRo);
            assert(spec_region_contains(sp.0, sp.1, a));
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m3_serve_layout.func_nodes@, m3_serve_layout.regions@, SpanCoverMode::PubRo, a)
                implies spec_addr_covered_by_mode(m2_boot_layout.func_nodes@, m2_boot_layout.regions@, SpanCoverMode::PubRo, a)
        by {
            let k = choose|k: int|
                0 <= k < m3_serve_layout.regions@.len()
                && spec_region_matches_cover_mode(#[trigger] m3_serve_layout.regions@[k], SpanCoverMode::PubRo)
                && ({
                    let sp = spec_const_span(m3_serve_layout.func_nodes@, m3_serve_layout.regions@[k]);
                    sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                });
            let sp = spec_const_span(m3_serve_layout.func_nodes@, m3_serve_layout.regions@[k]).unwrap();
            assert(spec_region_is_pub_ro(m3_serve_layout.regions@[k].kind));
            assert(spec_region_contains(sp.0, sp.1, a));
        };
    }
    true
}

// ============================================================================
// 5. Post-Boot Handoff Pair & End-to-End Composition Theorem
// ============================================================================

/// Helper connecting `spec_addr_covered_by_mode` to `spec_region_addr_*` under constant spans.
proof fn lemma_cover_mode_iff_region_addr(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    env: PubEnv,
    a: u64,
)
    requires
        spec_all_regions_const_disjoint(nodes, regions),
    ensures
        spec_addr_covered_by_mode(nodes, regions, SpanCoverMode::Readable, a)
            == spec_region_addr_readable(nodes, regions, env, a),
        spec_addr_covered_by_mode(nodes, regions, SpanCoverMode::Writable, a)
            == spec_region_addr_writable(nodes, regions, env, a),
        spec_addr_covered_by_mode(nodes, regions, SpanCoverMode::Sink, a)
            == spec_region_addr_sink(nodes, regions, env, a),
        spec_addr_covered_by_mode(nodes, regions, SpanCoverMode::Dma, a)
            == spec_region_addr_dma(nodes, regions, env, a),
{
    assert forall|r: int| 0 <= r < regions.len() implies ({
        let sp = spec_const_span(nodes, #[trigger] regions[r]).unwrap();
        spec_region_base(nodes, regions[r], env) == sp.0
            && spec_region_len(nodes, regions[r], env) == sp.1
    }) by {
        let sp = spec_const_span(nodes, regions[r]).unwrap();
        lemma_const_span_eval(nodes, regions[r], sp.0, sp.1, env);
    };
}

/// Paired post-`boot_phase` machine states `(s1, s2)` positioned at `serve_loop` entry:
/// - Both states satisfy `m2`'s readable/writable/DMA permission frame, the 512 KiB stack
///   invariant, `m2`'s `region_invs`, and the platform TX sink map (`m3`'s `mem_sink`).
/// - Both states match `m3`'s entry register/flag constraints under a shared public `env`
///   (e.g., `RCX = nic`, `RDX = content`, `RSP = serve_loop_rsp`, `R8 = not_after_unix`).
/// - `s1.mem` matches `m3`'s entry memory relation (`param_env1`).
/// - `s2.mem` agrees with `s1.mem` on every byte readable in `m3` **outside** `secret_ranges`
///   (and matches `param_env2` on any `SecByte::Param` memory slot); bytes **inside**
///   `secret_ranges` may differ arbitrarily between `s1` and `s2`.
pub open spec fn spec_post_boot_handoff_pair(
    m2: SteadyStateLayout,
    m3: SteadyStateLayout,
    rdata_base: u64,
    rdata: Seq<u8>,
    secret_ranges: Seq<HandoffSecretRange>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
) -> bool {
    let stack_lo = spec_stack_lo(m2.stack_top);
    m2.stack_top >= 512u64 * 1024u64
        && s1.rip == m3.run_network_rip
        && s2.rip == m3.run_network_rip
        && s1.irq_handler_rip == m2.isr_entry_rip
        && s2.irq_handler_rip == m2.isr_entry_rip
        && !s1.flags.df
        && !s2.flags.df
        && (forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s1.mem_readable[(stack_lo + k) as u64]
            && s1.mem_writable[(stack_lo + k) as u64]
            && !s1.mem_sink[(stack_lo + k) as u64])
        && (forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s2.mem_readable[(stack_lo + k) as u64]
            && s2.mem_writable[(stack_lo + k) as u64]
            && !s2.mem_sink[(stack_lo + k) as u64])
        && (exists|env: PubEnv, env_m2_1: PubEnv, env_m2_2: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>|
            #![trigger
                spec_layout_entry_rel(m3, env),
                spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2_1, s1),
                spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2_2, s2),
                param_env1.len(),
                param_env2.len()
            ]
            env.vars.len() >= (m3.num_func_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(m3.func_nodes, m3.preconditions, env)
            && spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2_1, s1)
            && spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2_2, s2)
            // `m2` permission frame established by `boot_phase` on `s1` and `s2`.
            && (forall|a: u64| #[trigger] spec_region_addr_readable(m2.func_nodes, m2.regions, env_m2_1, a) ==>
                s1.mem_readable[a]
                && s1.mem_dma[a] == spec_region_addr_dma(m2.func_nodes, m2.regions, env_m2_1, a))
            && (forall|a: u64| #[trigger] spec_region_addr_writable(m2.func_nodes, m2.regions, env_m2_1, a) ==>
                s1.mem_writable[a])
            && (forall|a: u64| #[trigger] spec_region_addr_readable(m2.func_nodes, m2.regions, env_m2_2, a) ==>
                s2.mem_readable[a]
                && s2.mem_dma[a] == spec_region_addr_dma(m2.func_nodes, m2.regions, env_m2_2, a))
            && (forall|a: u64| #[trigger] spec_region_addr_writable(m2.func_nodes, m2.regions, env_m2_2, a) ==>
                s2.mem_writable[a])
            // Platform TX sink map (`m3.mem_sink`, which is a superset of `m2.mem_sink`).
            && (forall|a: u64| #[trigger] spec_region_addr_readable(m3.func_nodes, m3.regions, env, a) ==>
                s1.mem_sink[a] == spec_region_addr_sink(m3.func_nodes, m3.regions, env, a)
                && s2.mem_sink[a] == spec_region_addr_sink(m3.func_nodes, m3.regions, env, a))
            // Entry registers, flags, and `m3` entry memory relation.
            && ({
                let rel3 = spec_layout_entry_rel(m3, env);
                rel3.regs.len() == 128
                    && s1.regs.len() == 128
                    && s2.regs.len() == 128
                    && s1.ymm.len() == 512
                    && s2.ymm.len() == 512
                    && param_env1.len() >= 64
                    && param_env2.len() >= 64
                    && s1.rip == rel3.rip
                    && s2.rip == rel3.rip
                    && flags_match(rel3.flags, s1.flags)
                    && flags_match(rel3.flags, s2.flags)
                    && sec_bit_matches(rel3.if_flag, s1.if_flag)
                    && sec_bit_matches(rel3.if_flag, s2.if_flag)
                    && (forall|i: int| 0 <= i < 128 ==>
                        sec_byte_matches(#[trigger] rel3.regs[i], param_env1, s1.regs[i])
                        && sec_byte_matches(rel3.regs[i], param_env2, s2.regs[i]))
                    && (forall|a: u64| #[trigger] rel3.mem_readable[a] ==> (
                        sec_byte_matches(rel3.mem[a], param_env1, s1.mem[a])
                        && (!spec_in_any_handoff_secret_range(secret_ranges, a) ==> s2.mem[a] == s1.mem[a])
                        && (match rel3.mem[a] {
                            SecByte::Param(_) | SecByte::CallerXmm(_) => sec_byte_matches(rel3.mem[a], param_env2, s2.mem[a]),
                            _ => true,
                        })
                    ))
            }))
}

#[verifier::rlimit(80)]
proof fn lemma_post_boot_handoff_pair_intro(
    m2: SteadyStateLayout,
    m3: SteadyStateLayout,
    rdata_base: u64,
    rdata: Seq<u8>,
    secret_ranges: Seq<HandoffSecretRange>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    env: PubEnv,
    param_env: Seq<u8>,
)
    requires
        m2.stack_top >= 512u64 * 1024u64,
        s1.rip == m3.run_network_rip,
        s2.rip == m3.run_network_rip,
        s1.irq_handler_rip == m2.isr_entry_rip,
        s2.irq_handler_rip == m2.isr_entry_rip,
        !s1.flags.df,
        !s2.flags.df,
        forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s1.mem_readable[(spec_stack_lo(m2.stack_top) + k) as u64]
            && s1.mem_writable[(spec_stack_lo(m2.stack_top) + k) as u64]
            && !s1.mem_sink[(spec_stack_lo(m2.stack_top) + k) as u64],
        forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s2.mem_readable[(spec_stack_lo(m2.stack_top) + k) as u64]
            && s2.mem_writable[(spec_stack_lo(m2.stack_top) + k) as u64]
            && !s2.mem_sink[(spec_stack_lo(m2.stack_top) + k) as u64],
        env.vars.len() >= (m3.num_func_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(m3.func_nodes, m3.preconditions, env),
        spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env, s1),
        spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env, s2),
        forall|a: u64| #[trigger] spec_region_addr_readable(m2.func_nodes, m2.regions, env, a) ==>
            s1.mem_readable[a]
            && s1.mem_dma[a] == spec_region_addr_dma(m2.func_nodes, m2.regions, env, a)
            && s2.mem_readable[a]
            && s2.mem_dma[a] == spec_region_addr_dma(m2.func_nodes, m2.regions, env, a),
        forall|a: u64| #[trigger] spec_region_addr_writable(m2.func_nodes, m2.regions, env, a) ==>
            s1.mem_writable[a] && s2.mem_writable[a],
        forall|a: u64| #[trigger] spec_region_addr_readable(m3.func_nodes, m3.regions, env, a) ==>
            s1.mem_sink[a] == spec_region_addr_sink(m3.func_nodes, m3.regions, env, a)
            && s2.mem_sink[a] == spec_region_addr_sink(m3.func_nodes, m3.regions, env, a),
        ({
            let rel3 = spec_layout_entry_rel(m3, env);
            rel3.regs.len() == 128
                && s1.regs.len() == 128
                && s2.regs.len() == 128
                && s1.ymm.len() == 512
                && s2.ymm.len() == 512
                && param_env.len() >= 64
                && s1.rip == rel3.rip
                && s2.rip == rel3.rip
                && flags_match(rel3.flags, s1.flags)
                && flags_match(rel3.flags, s2.flags)
                && sec_bit_matches(rel3.if_flag, s1.if_flag)
                && sec_bit_matches(rel3.if_flag, s2.if_flag)
                && (forall|i: int| 0 <= i < 128 ==>
                    sec_byte_matches(#[trigger] rel3.regs[i], param_env, s1.regs[i])
                    && sec_byte_matches(rel3.regs[i], param_env, s2.regs[i]))
                && (forall|a: u64| #[trigger] rel3.mem_readable[a] ==> (
                    sec_byte_matches(rel3.mem[a], param_env, s1.mem[a])
                    && (!spec_in_any_handoff_secret_range(secret_ranges, a) ==> s2.mem[a] == s1.mem[a])
                    && (match rel3.mem[a] {
                        SecByte::Param(_) | SecByte::CallerXmm(_) => sec_byte_matches(rel3.mem[a], param_env, s2.mem[a]),
                        _ => true,
                    })
                ))
        }),
    ensures
        spec_post_boot_handoff_pair(m2, m3, rdata_base, rdata, secret_ranges, s1, s2),
{
    let rel3 = spec_layout_entry_rel(m3, env);
    assert(rel3.regs.len() == 128);
    assert(param_env.len() >= 64);
    assert(spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env, s1));
    assert(spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env, s2));
}

/// Bridges `spec_boot_to_serve_layout_compatible` and `spec_post_boot_handoff_pair` into
/// `spec_h_boot_1_m3_pair(m3, rdata_base, rdata, s1, s2)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_boot_to_serve_handoff_establishes_m3_pair(
    m2: SteadyStateLayout,
    m3: SteadyStateLayout,
    rdata_base: u64,
    rdata: Seq<u8>,
    secret_ranges: Seq<HandoffSecretRange>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        rdata.len() <= u64::MAX as int,
        spec_boot_to_serve_layout_compatible(m2, m3, rdata_base, rdata.len() as u64, secret_ranges),
        spec_post_boot_handoff_pair(m2, m3, rdata_base, rdata, secret_ranges, s1, s2),
    ensures
        spec_h_boot_1_m3_pair(m3, rdata_base, rdata, s1, s2),
{
    reveal(spec_boot_to_serve_layout_compatible);
    let rdata_len = rdata.len() as u64;
    assert((rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1);
    let stack_lo = spec_stack_lo(m2.stack_top);
    let stack_top = m2.stack_top;
    let (env, env_m2_1, env_m2_2, param_env1, param_env2) =
        choose|env: PubEnv, env_m2_1: PubEnv, env_m2_2: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>|
            #![trigger
                spec_layout_entry_rel(m3, env),
                spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2_1, s1),
                spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2_2, s2),
                param_env1.len(),
                param_env2.len()
            ]
            env.vars.len() >= (m3.num_func_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(m3.func_nodes, m3.preconditions, env)
            && spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2_1, s1)
            && spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env_m2_2, s2)
            && (forall|a: u64| #[trigger] spec_region_addr_readable(m2.func_nodes, m2.regions, env_m2_1, a) ==>
                s1.mem_readable[a]
                && s1.mem_dma[a] == spec_region_addr_dma(m2.func_nodes, m2.regions, env_m2_1, a))
            && (forall|a: u64| #[trigger] spec_region_addr_writable(m2.func_nodes, m2.regions, env_m2_1, a) ==>
                s1.mem_writable[a])
            && (forall|a: u64| #[trigger] spec_region_addr_readable(m2.func_nodes, m2.regions, env_m2_2, a) ==>
                s2.mem_readable[a]
                && s2.mem_dma[a] == spec_region_addr_dma(m2.func_nodes, m2.regions, env_m2_2, a))
            && (forall|a: u64| #[trigger] spec_region_addr_writable(m2.func_nodes, m2.regions, env_m2_2, a) ==>
                s2.mem_writable[a])
            && (forall|a: u64| #[trigger] spec_region_addr_readable(m3.func_nodes, m3.regions, env, a) ==>
                s1.mem_sink[a] == spec_region_addr_sink(m3.func_nodes, m3.regions, env, a)
                && s2.mem_sink[a] == spec_region_addr_sink(m3.func_nodes, m3.regions, env, a))
            && ({
                let rel3 = spec_layout_entry_rel(m3, env);
                rel3.regs.len() == 128
                    && s1.regs.len() == 128
                    && s2.regs.len() == 128
                    && s1.ymm.len() == 512
                    && s2.ymm.len() == 512
                    && param_env1.len() >= 64
                    && param_env2.len() >= 64
                    && s1.rip == rel3.rip
                    && s2.rip == rel3.rip
                    && flags_match(rel3.flags, s1.flags)
                    && flags_match(rel3.flags, s2.flags)
                    && sec_bit_matches(rel3.if_flag, s1.if_flag)
                    && sec_bit_matches(rel3.if_flag, s2.if_flag)
                    && (forall|i: int| 0 <= i < 128 ==>
                        sec_byte_matches(#[trigger] rel3.regs[i], param_env1, s1.regs[i])
                        && sec_byte_matches(rel3.regs[i], param_env2, s2.regs[i]))
                    && (forall|a: u64| #[trigger] rel3.mem_readable[a] ==> (
                        sec_byte_matches(rel3.mem[a], param_env1, s1.mem[a])
                        && (!spec_in_any_handoff_secret_range(secret_ranges, a) ==> s2.mem[a] == s1.mem[a])
                        && (match rel3.mem[a] {
                            SecByte::Param(_) | SecByte::CallerXmm(_) => sec_byte_matches(rel3.mem[a], param_env2, s2.mem[a]),
                            _ => true,
                        })
                    ))
            });

    // 1. Establish `spec_regions_env_valid` for `m3`.
    assert(spec_regions_env_valid(m3.func_nodes, m3.regions, rdata_base, rdata, env)) by {
        assert forall|r: int| 0 <= r < m3.regions.len() implies {
            let reg = #[trigger] m3.regions[r];
            let b = spec_region_base(m3.func_nodes, reg, env);
            let l = spec_region_len(m3.func_nodes, reg, env);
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
        } by {
            let reg = m3.regions[r];
            let (b, l) = spec_const_span(m3.func_nodes, reg).unwrap();
            lemma_const_span_eval(m3.func_nodes, reg, b, l, env);
        };
        assert forall|r1: int, r2: int|
            0 <= r1 < m3.regions.len() && 0 <= r2 < m3.regions.len() && r1 != r2
                && !spec_regions_may_overlap((#[trigger] m3.regions[r1]).kind, (#[trigger] m3.regions[r2]).kind)
        implies spec_ranges_disjoint(
            spec_region_base(m3.func_nodes, m3.regions[r1], env),
            spec_region_len(m3.func_nodes, m3.regions[r1], env) as nat,
            spec_region_base(m3.func_nodes, m3.regions[r2], env),
            spec_region_len(m3.func_nodes, m3.regions[r2], env) as nat,
        ) by {
            let s_r1 = spec_const_span(m3.func_nodes, m3.regions[r1]).unwrap();
            let s_r2 = spec_const_span(m3.func_nodes, m3.regions[r2]).unwrap();
            lemma_const_span_eval(m3.func_nodes, m3.regions[r1], s_r1.0, s_r1.1, env);
            lemma_const_span_eval(m3.func_nodes, m3.regions[r2], s_r2.0, s_r2.1, env);
        };
    };

    // 2. Establish `rel_matches_perm_superset` for both `s1` and `s2`.
    let rel3 = spec_layout_entry_rel(m3, env);
    assert forall|a: u64| #[trigger] rel3.mem_readable[a] implies (
        s1.mem_readable[a]
        && s2.mem_readable[a]
        && s1.mem_sink[a] == rel3.mem_sink[a]
        && s2.mem_sink[a] == rel3.mem_sink[a]
        && s1.mem_dma[a] == rel3.mem_dma[a]
        && s2.mem_dma[a] == rel3.mem_dma[a]
    ) by {
        lemma_all_u64_contains(a);
        lemma_cover_mode_iff_region_addr(m3.func_nodes, m3.regions, env, a);
        lemma_cover_mode_iff_region_addr(m2.func_nodes, m2.regions, env_m2_1, a);
        lemma_cover_mode_iff_region_addr(m2.func_nodes, m2.regions, env_m2_2, a);
    };
    let w_or_stack = SpanCoverMode::WritableOrStack { stack_lo, stack_top };
    assert forall|a: u64| #[trigger] rel3.mem_writable[a] implies (
        s1.mem_writable[a] && s2.mem_writable[a]
    ) by {
        lemma_all_u64_contains(a);
        assert(spec_region_addr_writable(m3.func_nodes, m3.regions, env, a));
        lemma_cover_mode_iff_region_addr(m3.func_nodes, m3.regions, env, a);
        assert(spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::Writable, a));
        assert(spec_addr_covered_by_mode(m2.func_nodes, m2.regions, w_or_stack, a));
        if (stack_lo as int) <= (a as int) && (a as int) < (stack_top as int) {
            let k = (a - stack_lo) as int;
            assert(0 <= k < 512 * 1024);
            assert((stack_lo + k) as u64 == a);
            assert(s1.mem_readable[(stack_lo + k) as u64]);
            assert(s2.mem_readable[(stack_lo + k) as u64]);
            assert(s1.mem_writable[(stack_lo + k) as u64] && s2.mem_writable[(stack_lo + k) as u64]);
        } else {
            let r = choose|r: int|
                0 <= r < m2.regions.len()
                && spec_region_matches_cover_mode(#[trigger] m2.regions[r], w_or_stack)
                && ({
                    let sp = spec_const_span(m2.func_nodes, m2.regions[r]);
                    sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                });
            assert(spec_region_matches_cover_mode(m2.regions[r], SpanCoverMode::Writable));
            assert(spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Writable, a));
            lemma_cover_mode_iff_region_addr(m2.func_nodes, m2.regions, env_m2_1, a);
            lemma_cover_mode_iff_region_addr(m2.func_nodes, m2.regions, env_m2_2, a);
            assert(spec_region_addr_writable(m2.func_nodes, m2.regions, env_m2_1, a));
            assert(spec_region_addr_writable(m2.func_nodes, m2.regions, env_m2_2, a));
        }
    };
    assert forall|a: u64| #[trigger] rel3.mem_readable[a] implies
        sec_byte_matches(rel3.mem[a], param_env2, s2.mem[a])
    by {
        if spec_in_any_handoff_secret_range(secret_ranges, a) {
            let si = choose|si: int|
                0 <= si < secret_ranges.len()
                && spec_region_contains((#[trigger] secret_ranges[si]).base, secret_ranges[si].len, a);
            lemma_handoff_secret_range_is_secret(m3, rdata_base, rdata, env, secret_ranges[si], a);
            assert(rel3.mem[a] == SecByte::Secret);
        } else {
            assert(s2.mem[a] == s1.mem[a]);
            match rel3.mem[a] {
                SecByte::Public(_) | SecByte::Secret => {}
                SecByte::Param(_) | SecByte::CallerXmm(_) => {}
            }
        }
    };
    assert(rel_matches_perm_superset(rel3, param_env1, s1));
    assert(rel_matches_perm_superset(rel3, param_env2, s2));

    // 3. Transfer `RegionValInv` from `m2` to `m3` for both states.
    lemma_handoff_region_invs_transfer(m2, m3, env_m2_1, env, s1);
    lemma_handoff_region_invs_transfer(m2, m3, env_m2_2, env, s2);
    assert(spec_h_boot_1_m3_pair(m3, rdata_base, rdata, s1, s2));
}

/// **End-to-End Boot-to-Serve Handoff Composition Theorem:**
/// Combines `check_boot_to_serve_layout_compatibility` (`spec_boot_to_serve_layout_compatible`),
/// the assumed post-boot handoff precondition `spec_post_boot_handoff_pair` (not machine-checked
/// on `boot_phase`), and `lemma_m3_steady_state_secrecy_modulo_releases` to yield steady-state
/// whole-image non-interference modulo `RP-1..RP-8` for all adversarial `ext_tape` and `fuel: nat`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_boot_to_serve_handoff_soundness(
    m2_boot_layout: SteadyStateLayout,
    m3_serve_layout: SteadyStateLayout,
    serve_bundle: CertBundle<'_>,
    rps: Seq<ReleasePointSpec>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    secret_ranges: Seq<HandoffSecretRange>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
)
    requires
        rdata.len() <= u64::MAX as int,
        spec_boot_to_serve_layout_compatible(
            m2_boot_layout,
            m3_serve_layout,
            rdata_base,
            rdata.len() as u64,
            secret_ranges,
        ),
        spec_m3_bundle_valid(
            serve_bundle,
            m3_serve_layout,
            rps,
            code,
            code_base,
            rdata,
            rdata_base,
        ),
        spec_post_boot_handoff_pair(
            m2_boot_layout,
            m3_serve_layout,
            rdata_base,
            rdata,
            secret_ranges,
            s1,
            s2,
        ),
    ensures
        spec_h_boot_1_m3_pair(m3_serve_layout, rdata_base, rdata, s1, s2),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).is_some(),
        ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).unwrap();
            tr1.released == tr2.released ==> (
                tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
            )
        }),
{
    lemma_boot_to_serve_handoff_establishes_m3_pair(
        m2_boot_layout,
        m3_serve_layout,
        rdata_base,
        rdata,
        secret_ranges,
        s1,
        s2,
    );
    crate::symbolic::theorems::secrecy::lemma_m3_steady_state_secrecy_modulo_releases(
        serve_bundle,
        m3_serve_layout,
        rps,
        code,
        code_base,
        rdata,
        rdata_base,
        ext_tape,
        s1,
        s2,
        fuel,
    );
}

// ============================================================================
// 6. Non-Vacuity Witness (Exercises Real M2 -> M3 Layout Differences)
// ============================================================================

/// Non-vacuity witness exercising:
/// - M2 stack `[non_isr_floor .. stack_top - 8)` (`PubUnknown`) + `[stack_top - 8 .. stack_top)` (`StackRetAddr`)
///   vs M3 stack `[non_isr_floor .. stack_top - 16)` (`Secret`) + `[stack_top - 16 .. stack_top - 8)` (`StackRetAddr`)
///   + `[stack_top - 8 .. stack_top)` (`caller_frame`, `PubUnknown`);
/// - M2 contiguous `.rdata` (`ImageRdata`) vs M3 partitioned `.rdata` (`ImageRdata` + 64 B `SecretRo` + `ImageRdata`);
/// - M2 `is_sink = false` vs M3 `is_sink = true` on a TX sink region;
/// - M2 `PubUnknown` global vs M3 `StridedSecretRanges` with a 32-byte secret key;
/// - Two post-boot states `(s1, s2)` differing in the `SecretRo` byte, the 32-byte secret key, AND `StackFrame`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_boot_to_serve_handoff_non_vacuous()
    ensures
        exists|
            m2: SteadyStateLayout,
            m3: SteadyStateLayout,
            rdata_base: u64,
            rdata: Seq<u8>,
            secret_ranges: Seq<HandoffSecretRange>,
            s1: SpecConcreteState,
            s2: SpecConcreteState,
            sec_ro_addr: u64,
            sec_rw_addr: u64,
            stack_sec_addr: u64,
        |
            #![trigger
                spec_boot_to_serve_layout_compatible(m2, m3, rdata_base, rdata.len() as u64, secret_ranges),
                spec_post_boot_handoff_pair(m2, m3, rdata_base, rdata, secret_ranges, s1, s2),
                spec_h_boot_1_m3_pair(m3, rdata_base, rdata, s1, s2),
                s1.mem[sec_ro_addr],
                s1.mem[sec_rw_addr],
                s1.mem[stack_sec_addr]
            ]
            spec_boot_to_serve_layout_compatible(m2, m3, rdata_base, rdata.len() as u64, secret_ranges)
                && spec_post_boot_handoff_pair(m2, m3, rdata_base, rdata, secret_ranges, s1, s2)
                && spec_h_boot_1_m3_pair(m3, rdata_base, rdata, s1, s2)
                && s1.mem[sec_ro_addr] != s2.mem[sec_ro_addr]
                && s1.mem[sec_rw_addr] != s2.mem[sec_rw_addr]
                && s1.mem[stack_sec_addr] != s2.mem[stack_sec_addr],
{
    let stack_lo: u64 = 0x0008_0000u64;
    let stack_top: u64 = 0x0010_0000u64;
    let frame_base: u64 = 0x0008_0080u64;
    let m2_frame_len: u64 = 0x0007_FF78u64;
    let m2_ret_base: u64 = 0x000F_FFF8u64;
    let m3_frame_len: u64 = 0x0007_FF70u64;
    let m3_ret_base: u64 = 0x000F_FFF0u64;
    let m3_caller_base: u64 = 0x000F_FFF8u64;
    let rdata_base: u64 = 0x1400_5000u64;
    let rdata_len: u64 = 128u64;
    let sec_ro_addr: u64 = 0x1400_5020u64;
    let rdata_suf_base: u64 = 0x1400_5060u64;
    let key_buf_base: u64 = 0x0020_0000u64;
    let sec_rw_addr: u64 = 0x0020_0010u64;
    let tx_sink_base: u64 = 0x0021_0000u64;
    let stack_sec_addr: u64 = 0x0008_0100u64;
    let run_net_rip: u64 = 0x1400_1000u64;
    let serve_rip: u64 = 0x1400_1100u64;
    let isr_rip: u64 = 0x1400_2000u64;
    let m2_sent: u64 = 0x1400_3000u64;
    let m3_sent: u64 = 0x1400_1020u64;

    let sb = AbsByte::Secret;
    let secret_regs = [
        sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
        sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
        sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
        sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
        sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
        sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
        sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
        sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb, sb,
    ];
    let flags_df0 = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Secret,
    };

    let m2_nodes = seq![
        SymNode::Const(frame_base),     // 0
        SymNode::Const(m2_frame_len),   // 1
        SymNode::Const(m2_ret_base),    // 2
        SymNode::Const(8u64),           // 3
        SymNode::Const(m2_sent),        // 4
        SymNode::Const(rdata_base),     // 5
        SymNode::Const(rdata_len),      // 6
        SymNode::Const(key_buf_base),   // 7
        SymNode::Const(64u64),          // 8
        SymNode::Const(tx_sink_base),   // 9
        SymNode::Const(128u64),         // 10
    ];
    let m2_regions = seq![
        MemRegionSpec { kind: RegionKind::StackFrame, base_node: 0u16, len_node: 1u16, default_class: RegionDefault::PubUnknown, is_sink: false, is_dma: false },
        MemRegionSpec { kind: RegionKind::StackRetAddr { ret_node: 4u16 }, base_node: 2u16, len_node: 3u16, default_class: RegionDefault::Secret, is_sink: false, is_dma: false },
        MemRegionSpec { kind: RegionKind::ImageRdata, base_node: 5u16, len_node: 6u16, default_class: RegionDefault::Secret, is_sink: false, is_dma: false },
        MemRegionSpec { kind: RegionKind::BufferRw, base_node: 7u16, len_node: 8u16, default_class: RegionDefault::PubUnknown, is_sink: false, is_dma: false },
        MemRegionSpec { kind: RegionKind::BufferRw, base_node: 9u16, len_node: 10u16, default_class: RegionDefault::PubUnknown, is_sink: false, is_dma: false },
    ];
    let m2 = SteadyStateLayout {
        stack_top,
        run_network_rip: run_net_rip,
        isr_entry_rip: isr_rip,
        sentinel_rip: m2_sent,
        num_func_vars: 0u16,
        func_nodes: m2_nodes,
        preconditions: Seq::empty(),
        regions: m2_regions,
        region_invs: Seq::empty(),
        entry_core: SymCoreState { regs: secret_regs, flags: flags_df0, rip: run_net_rip },
        entry_overrides: Seq::empty(),
    };

    let m3_nodes = seq![
        SymNode::Const(frame_base),     // 0
        SymNode::Const(m3_frame_len),   // 1
        SymNode::Const(m3_ret_base),    // 2
        SymNode::Const(8u64),           // 3
        SymNode::Const(m3_sent),        // 4
        SymNode::Const(rdata_base),     // 5
        SymNode::Const(32u64),          // 6
        SymNode::Const(sec_ro_addr),    // 7
        SymNode::Const(64u64),          // 8
        SymNode::Const(rdata_suf_base), // 9
        SymNode::Const(key_buf_base),   // 10
        SymNode::Const(tx_sink_base),   // 11
        SymNode::Const(128u64),         // 12
        SymNode::Const(m3_caller_base), // 13
    ];
    let key_ranges = SecRangeTable {
        r0: SecRange { start: 16u32, end: 48u32 },
        r1: SecRange { start: 0u32, end: 0u32 },
        r2: SecRange { start: 0u32, end: 0u32 },
        r3: SecRange { start: 0u32, end: 0u32 },
        r4: SecRange { start: 0u32, end: 0u32 },
        r5: SecRange { start: 0u32, end: 0u32 },
        r6: SecRange { start: 0u32, end: 0u32 },
        r7: SecRange { start: 0u32, end: 0u32 },
    };
    let m3_regions = seq![
        MemRegionSpec { kind: RegionKind::StackFrame, base_node: 0u16, len_node: 1u16, default_class: RegionDefault::Secret, is_sink: false, is_dma: false },
        MemRegionSpec { kind: RegionKind::StackRetAddr { ret_node: 4u16 }, base_node: 2u16, len_node: 3u16, default_class: RegionDefault::Secret, is_sink: false, is_dma: false },
        MemRegionSpec { kind: RegionKind::ImageRdata, base_node: 5u16, len_node: 6u16, default_class: RegionDefault::Secret, is_sink: false, is_dma: false },
        MemRegionSpec { kind: RegionKind::SecretRo, base_node: 7u16, len_node: 8u16, default_class: RegionDefault::Secret, is_sink: false, is_dma: false },
        MemRegionSpec { kind: RegionKind::ImageRdata, base_node: 9u16, len_node: 6u16, default_class: RegionDefault::Secret, is_sink: false, is_dma: false },
        MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: 10u16,
            len_node: 8u16,
            default_class: RegionDefault::StridedSecretRanges { stride: 64u32, num_ranges: 1u8, ranges: key_ranges },
            is_sink: false,
            is_dma: false,
        },
        MemRegionSpec { kind: RegionKind::BufferRw, base_node: 11u16, len_node: 12u16, default_class: RegionDefault::PubUnknown, is_sink: true, is_dma: false },
        MemRegionSpec { kind: RegionKind::BufferRw, base_node: 13u16, len_node: 3u16, default_class: RegionDefault::PubUnknown, is_sink: false, is_dma: false },
    ];
    let m3 = SteadyStateLayout {
        stack_top,
        run_network_rip: serve_rip,
        isr_entry_rip: isr_rip,
        sentinel_rip: m3_sent,
        num_func_vars: 0u16,
        func_nodes: m3_nodes,
        preconditions: Seq::empty(),
        regions: m3_regions,
        region_invs: Seq::empty(),
        entry_core: SymCoreState { regs: secret_regs, flags: flags_df0, rip: serve_rip },
        entry_overrides: Seq::empty(),
    };
    let rdata: Seq<u8> = Seq::new(128, |_i: int| 0u8);
    let secret_ranges = seq![
        HandoffSecretRange { base: sec_ro_addr, len: 64u64 },
        HandoffSecretRange { base: sec_rw_addr, len: 32u64 },
        HandoffSecretRange { base: stack_sec_addr, len: 8u64 },
    ];

    let env = PubEnv {
        vars: Seq::empty(),
        pub_mem: Map::new(spec_all_u64_set(), |_a: u64| 0u8),
        rw_pub_mem: Map::new(spec_all_u64_set(), |_a: u64| 0u8),
    };
    let param_env: Seq<u8> = Seq::new(64, |_i: int| 0u8);
    let rel3 = spec_layout_entry_rel(m3, env);
    let arch_flags = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
    let empty_rng: Map<nat, u64> = Map::empty();
    let regs_zero: Seq<u8> = Seq::new(128, |_i: int| 0u8);
    let s1 = SpecConcreteState {
        regs: regs_zero,
        ymm: Seq::new(512, |_i: int| 0u8),
        flags: arch_flags,
        if_flag: false,
        rip: serve_rip,
        irq_handler_rip: isr_rip,
        mem_readable: Map::new(
            spec_all_u64_set(),
            |a: u64| ((stack_lo as int) <= (a as int) && (a as int) < (stack_top as int)) || rel3.mem_readable[a],
        ),
        mem_writable: Map::new(
            spec_all_u64_set(),
            |a: u64| ((stack_lo as int) <= (a as int) && (a as int) < (stack_top as int)) || rel3.mem_writable[a],
        ),
        mem_sink: rel3.mem_sink,
        mem_dma: rel3.mem_dma,
        mem: Map::new(
            spec_all_u64_set(),
            |a: u64| if (m3_ret_base as int) <= (a as int) && (a as int) < (m3_ret_base as int) + 8 {
                spec_extract_byte(m3_sent, (a as int) - (m3_ret_base as int))
            } else {
                0u8
            },
        ),
        rng_tape: empty_rng,
        rng_pos: 0,
    };
    let s2 = SpecConcreteState {
        mem: Map::new(
            spec_all_u64_set(),
            |a: u64| if a == sec_ro_addr || a == sec_rw_addr || a == stack_sec_addr {
                0x5au8
            } else if (m3_ret_base as int) <= (a as int) && (a as int) < (m3_ret_base as int) + 8 {
                spec_extract_byte(m3_sent, (a as int) - (m3_ret_base as int))
            } else {
                0u8
            },
        ),
        ..s1
    };

    assert(spec_regions_wf(m2.regions, m2.func_nodes.len() as int));
    assert(spec_regions_wf(m3.regions, m3.func_nodes.len() as int)) by {
        reveal(spec_secret_ranges_wf);
    };
    assert(spec_all_regions_const_disjoint(m2.func_nodes, m2.regions));
    assert(spec_all_regions_const_disjoint(m3.func_nodes, m3.regions));
    assert(spec_handoff_secret_range_covered(m3, secret_ranges[0]));
    assert(spec_handoff_secret_range_covered(m3, secret_ranges[1])) by {
        reveal(spec_range_inside_one_secret_range);
        assert(spec_const_span(m3.func_nodes, m3.regions[5]) == Some((key_buf_base, 64u64)));
        assert(spec_span_in_range(sec_rw_addr, 32u64, key_buf_base, 64u64));
        assert(sub(sec_rw_addr, key_buf_base) == 16u64);
        assert((16u64 as int) / (64u32 as int) == 0);
        assert(((16u64 as int) + (32u64 as int) - 1) / (64u32 as int) == 0);
        assert((16u64 as int) % (64u32 as int) == 16);
        assert((((16u64 as int) + (32u64 as int) - 1) % (64u32 as int)) + 1 == 48);
        assert(spec_region_uses_overrides(m3.regions[5].kind));
        assert(spec_range_inside_sec_range(1u8, 0, key_ranges.r0, 16, 48));
        assert(spec_range_inside_one_secret_range(1u8, key_ranges, 16, 48));
        assert(spec_region_default_secret_on_slice(m3.regions[5], 16u64, 32u64));
        assert(spec_overrides_preserve_secret(m3.entry_overrides, 5u8, 16u64, 32u64));
    };
    assert(spec_handoff_secret_range_covered(m3, secret_ranges[2]));

    assert(spec_boot_to_serve_layout_compatible(m2, m3, rdata_base, rdata_len, secret_ranges)) by {
        reveal(spec_boot_to_serve_layout_compatible);
        assert forall|a: u64|
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Readable, a)
                == spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::Readable, a)
        by {
            if spec_region_contains(frame_base, m2_frame_len, a) {
                if a < m3_ret_base {
                    assert(spec_region_contains(frame_base, m3_frame_len, a));
                } else {
                    assert(spec_region_contains(m3_ret_base, 8u64, a));
                }
            }
            if spec_region_contains(m2_ret_base, 8u64, a) {
                assert(spec_region_contains(m3_caller_base, 8u64, a));
            }
            if spec_region_contains(rdata_base, rdata_len, a) {
                if a < sec_ro_addr {
                    assert(spec_region_contains(rdata_base, 32u64, a));
                } else if a < rdata_suf_base {
                    assert(spec_region_contains(sec_ro_addr, 64u64, a));
                } else {
                    assert(spec_region_contains(rdata_suf_base, 32u64, a));
                }
            }
            if spec_region_contains(key_buf_base, 64u64, a) {
                assert(spec_region_contains(key_buf_base, 64u64, a));
            }
            if spec_region_contains(tx_sink_base, 128u64, a) {
                assert(spec_region_contains(tx_sink_base, 128u64, a));
            }
            if spec_region_contains(frame_base, m3_frame_len, a) || spec_region_contains(m3_ret_base, 8u64, a) {
                assert(spec_region_contains(frame_base, m2_frame_len, a));
            }
            if spec_region_contains(m3_caller_base, 8u64, a) {
                assert(spec_region_contains(m2_ret_base, 8u64, a));
            }
            if spec_region_contains(rdata_base, 32u64, a) || spec_region_contains(sec_ro_addr, 64u64, a) || spec_region_contains(rdata_suf_base, 32u64, a) {
                assert(spec_region_contains(rdata_base, rdata_len, a));
            }
        };
        assert forall|a: u64| spec_region_contains(rdata_base, rdata_len, a) implies (
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::ReadOnlyData, a)
            && spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::ReadOnlyData, a)
        ) by {
            assert(spec_region_matches_cover_mode(m2.regions[2], SpanCoverMode::ReadOnlyData));
            if a < sec_ro_addr {
                assert(spec_region_matches_cover_mode(m3.regions[2], SpanCoverMode::ReadOnlyData));
                assert(spec_region_contains(rdata_base, 32u64, a));
            } else if a < rdata_suf_base {
                assert(spec_region_matches_cover_mode(m3.regions[3], SpanCoverMode::ReadOnlyData));
                assert(spec_region_contains(sec_ro_addr, 64u64, a));
            } else {
                assert(spec_region_matches_cover_mode(m3.regions[4], SpanCoverMode::ReadOnlyData));
                assert(spec_region_contains(rdata_suf_base, 32u64, a));
            }
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Writable, a)
                implies spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::WritableOrStack { stack_lo, stack_top }, a)
        by {
            let k = choose|k: int|
                0 <= k < m2.regions.len()
                && spec_region_matches_cover_mode(#[trigger] m2.regions[k], SpanCoverMode::Writable)
                && ({
                    let sp = spec_const_span(m2.func_nodes, m2.regions[k]);
                    sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                });
            if k == 3 {
                assert(spec_region_matches_cover_mode(m3.regions[5], SpanCoverMode::WritableOrStack { stack_lo, stack_top }));
            } else if k == 4 {
                assert(spec_region_matches_cover_mode(m3.regions[6], SpanCoverMode::WritableOrStack { stack_lo, stack_top }));
            }
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::Writable, a)
                implies spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::WritableOrStack { stack_lo, stack_top }, a)
        by {
            let k = choose|k: int|
                0 <= k < m3.regions.len()
                && spec_region_matches_cover_mode(#[trigger] m3.regions[k], SpanCoverMode::Writable)
                && ({
                    let sp = spec_const_span(m3.func_nodes, m3.regions[k]);
                    sp.is_some() && spec_region_contains(sp.unwrap().0, sp.unwrap().1, a)
                });
            if k == 5 {
                assert(spec_region_matches_cover_mode(m2.regions[3], SpanCoverMode::WritableOrStack { stack_lo, stack_top }));
            } else if k == 6 {
                assert(spec_region_matches_cover_mode(m2.regions[4], SpanCoverMode::WritableOrStack { stack_lo, stack_top }));
            }
        };
        assert forall|a: u64|
            spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::PubRo, a)
                implies spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::PubRo, a)
        by {
            assert(spec_region_matches_cover_mode(m2.regions[2], SpanCoverMode::PubRo));
        };
        assert(forall|a: u64| !spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Sink, a));
        assert(forall|a: u64| !spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::Dma, a));
        assert(forall|a: u64| !spec_addr_covered_by_mode(m3.func_nodes, m3.regions, SpanCoverMode::Dma, a));
        assert(forall|a: u64| !spec_addr_covered_by_mode(m2.func_nodes, m2.regions, SpanCoverMode::SecretRo, a));
    };

    assert(spec_post_boot_handoff_pair(m2, m3, rdata_base, rdata, secret_ranges, s1, s2)) by {
        assert forall|r: int| 0 <= r < m3.regions.len() implies ({
            let sp = spec_const_span(m3.func_nodes, #[trigger] m3.regions[r]).unwrap();
            spec_region_base(m3.func_nodes, m3.regions[r], env) == sp.0
                && spec_region_len(m3.func_nodes, m3.regions[r], env) == sp.1
        }) by {
            let sp = spec_const_span(m3.func_nodes, m3.regions[r]).unwrap();
            lemma_const_span_eval(m3.func_nodes, m3.regions[r], sp.0, sp.1, env);
        };
        assert forall|k: int| 0 <= k < rdata.len() implies
            env.pub_mem[(rdata_base + k) as u64] == #[trigger] rdata[k]
        by {
            lemma_all_u64_contains((rdata_base + k) as u64);
        };
        assert forall|r1: int, r2: int|
            0 <= r1 < m3.regions.len() && 0 <= r2 < m3.regions.len() && r1 != r2
                && !spec_regions_may_overlap((#[trigger] m3.regions[r1]).kind, (#[trigger] m3.regions[r2]).kind)
        implies spec_ranges_disjoint(
            spec_region_base(m3.func_nodes, m3.regions[r1], env),
            spec_region_len(m3.func_nodes, m3.regions[r1], env) as nat,
            spec_region_base(m3.func_nodes, m3.regions[r2], env),
            spec_region_len(m3.func_nodes, m3.regions[r2], env) as nat,
        ) by {
            let s_r1 = spec_const_span(m3.func_nodes, m3.regions[r1]).unwrap();
            let s_r2 = spec_const_span(m3.func_nodes, m3.regions[r2]).unwrap();
            lemma_const_span_eval(m3.func_nodes, m3.regions[r1], s_r1.0, s_r1.1, env);
            lemma_const_span_eval(m3.func_nodes, m3.regions[r2], s_r2.0, s_r2.1, env);
        };
        assert(spec_regions_env_valid(m3.func_nodes, m3.regions, rdata_base, rdata, env));
        assert forall|a: u64| #[trigger] spec_region_addr_readable(m2.func_nodes, m2.regions, env, a) implies (
            s1.mem_readable[a]
            && s1.mem_dma[a] == spec_region_addr_dma(m2.func_nodes, m2.regions, env, a)
            && s2.mem_readable[a]
            && s2.mem_dma[a] == spec_region_addr_dma(m2.func_nodes, m2.regions, env, a)
        ) by {
            lemma_all_u64_contains(a);
            lemma_cover_mode_iff_region_addr(m2.func_nodes, m2.regions, env, a);
            lemma_cover_mode_iff_region_addr(m3.func_nodes, m3.regions, env, a);
            reveal(spec_boot_to_serve_layout_compatible);
        };
        assert forall|a: u64| #[trigger] spec_region_addr_writable(m2.func_nodes, m2.regions, env, a) implies (
            s1.mem_writable[a] && s2.mem_writable[a]
        ) by {
            lemma_all_u64_contains(a);
            lemma_cover_mode_iff_region_addr(m2.func_nodes, m2.regions, env, a);
            lemma_cover_mode_iff_region_addr(m3.func_nodes, m3.regions, env, a);
            reveal(spec_boot_to_serve_layout_compatible);
            if (stack_lo as int) <= (a as int) && (a as int) < (stack_top as int) {
                let k = (a - stack_lo) as int;
                assert((stack_lo + k) as u64 == a);
            }
        };
        assert forall|a: u64| #[trigger] spec_region_addr_readable(m3.func_nodes, m3.regions, env, a) implies (
            s1.mem_sink[a] == spec_region_addr_sink(m3.func_nodes, m3.regions, env, a)
            && s2.mem_sink[a] == spec_region_addr_sink(m3.func_nodes, m3.regions, env, a)
        ) by {
            lemma_all_u64_contains(a);
        };
        assert forall|a: u64| #[trigger] rel3.mem_readable[a] implies (
            sec_byte_matches(rel3.mem[a], param_env, s1.mem[a])
            && (!spec_in_any_handoff_secret_range(secret_ranges, a) ==> s2.mem[a] == s1.mem[a])
            && (match rel3.mem[a] {
                SecByte::Param(_) | SecByte::CallerXmm(_) => sec_byte_matches(rel3.mem[a], param_env, s2.mem[a]),
                _ => true,
            })
        ) by {
            lemma_all_u64_contains(a);
            lemma_cover_mode_iff_region_addr(m3.func_nodes, m3.regions, env, a);
            if spec_region_contains(frame_base, m3_frame_len, a) {
                lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, 0, a, 0);
                assert(rel3.mem[a] == SecByte::Secret);
            } else if spec_region_contains(m3_ret_base, 8u64, a) {
                lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, 1, a, 0);
                lemma_eval_const_node(m3.func_nodes, 4, m3_sent, env);
                assert(rel3.mem[a] == SecByte::Public(spec_extract_byte(m3_sent, (a as int) - (m3_ret_base as int))));
                assert(s1.mem[a] == spec_extract_byte(m3_sent, (a as int) - (m3_ret_base as int)));
                assert(s2.mem[a] == s1.mem[a]);
            } else if spec_region_contains(rdata_base, 32u64, a) {
                lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, 2, a, 0);
                assert(rel3.mem[a] == SecByte::Public(0u8));
                assert(s1.mem[a] == 0u8 && s2.mem[a] == 0u8);
            } else if spec_region_contains(sec_ro_addr, 64u64, a) {
                lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, 3, a, 0);
                assert(rel3.mem[a] == SecByte::Secret);
            } else if spec_region_contains(rdata_suf_base, 32u64, a) {
                lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, 4, a, 0);
                assert(rel3.mem[a] == SecByte::Public(0u8));
                assert(s1.mem[a] == 0u8 && s2.mem[a] == 0u8);
            } else if spec_region_contains(key_buf_base, 64u64, a) {
                lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, 5, a, 0);
                if spec_region_contains(sec_rw_addr, 32u64, a) {
                    assert(spec_in_any_handoff_secret_range(secret_ranges, a)) by {
                        assert(spec_region_contains(secret_ranges[1].base, secret_ranges[1].len, a));
                    };
                    reveal(spec_in_secret_ranges);
                    assert(rel3.mem[a] == SecByte::Secret);
                } else {
                    reveal(spec_in_secret_ranges);
                    assert(rel3.mem[a] == SecByte::Public(0u8));
                    assert(s1.mem[a] == 0u8 && s2.mem[a] == 0u8);
                }
            } else if spec_region_contains(tx_sink_base, 128u64, a) {
                lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, 6, a, 0);
                assert(rel3.mem[a] == SecByte::Public(0u8));
                assert(s1.mem[a] == 0u8 && s2.mem[a] == 0u8);
            } else {
                assert(spec_region_contains(m3_caller_base, 8u64, a));
                lemma_scan_region_byte_exact(m3.func_nodes, m3.regions, rdata_base, rdata, m3.entry_overrides, env, 7, a, 0);
                assert(rel3.mem[a] == SecByte::Public(0u8));
                assert(s1.mem[a] == 0u8 && s2.mem[a] == 0u8);
            }
        };
        assert(spec_layout_entry_rel(m3, env) == rel3);
        assert(spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env, s1));
        assert(spec_region_invs_hold(m2.func_nodes, m2.regions, m2.region_invs, env, s2));
        assert(param_env.len() == 64);
        assert(env.vars.len() >= (m3.num_func_vars as nat));
        assert(spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem));
        assert(spec_all_constraints_hold(m3.func_nodes, m3.preconditions, env));
        assert(rel3.regs.len() == 128 && s1.regs.len() == 128 && s2.regs.len() == 128);
        assert(m2.stack_top >= 512u64 * 1024u64);
        assert(s1.rip == m3.run_network_rip && s2.rip == m3.run_network_rip);
        assert(s1.irq_handler_rip == m2.isr_entry_rip && s2.irq_handler_rip == m2.isr_entry_rip);
        assert(!s1.flags.df && !s2.flags.df);
        assert(s1.rip == rel3.rip && s2.rip == rel3.rip);
        assert(flags_match(rel3.flags, s1.flags) && flags_match(rel3.flags, s2.flags));
        assert(sec_bit_matches(rel3.if_flag, s1.if_flag) && sec_bit_matches(rel3.if_flag, s2.if_flag));
        assert forall|i: int| 0 <= i < 128 implies
            sec_byte_matches(#[trigger] rel3.regs[i], param_env, s1.regs[i])
            && sec_byte_matches(rel3.regs[i], param_env, s2.regs[i])
        by {
            assert(m3.entry_core.regs@[i] == AbsByte::Secret);
            assert(rel3.regs[i] == SecByte::Secret);
        };
        assert forall|k: int| 0 <= k < 512 * 1024 implies
            #[trigger] s1.mem_readable[(stack_lo + k) as u64]
            && s1.mem_writable[(stack_lo + k) as u64]
            && !s1.mem_sink[(stack_lo + k) as u64]
            && s2.mem_readable[(stack_lo + k) as u64]
            && s2.mem_writable[(stack_lo + k) as u64]
            && !s2.mem_sink[(stack_lo + k) as u64]
        by {
            let ak = (stack_lo + k) as u64;
            lemma_all_u64_contains(ak);
            assert(!spec_region_addr_sink(m3.func_nodes, m3.regions, env, ak));
        };
        lemma_post_boot_handoff_pair_intro(m2, m3, rdata_base, rdata, secret_ranges, s1, s2, env, param_env);
    };

    lemma_boot_to_serve_handoff_establishes_m3_pair(m2, m3, rdata_base, rdata, secret_ranges, s1, s2);
    lemma_all_u64_contains(sec_ro_addr);
    lemma_all_u64_contains(sec_rw_addr);
    lemma_all_u64_contains(stack_sec_addr);
    assert(s1.mem[sec_ro_addr] == 0u8 && s2.mem[sec_ro_addr] == 0x5au8);
    assert(s1.mem[sec_rw_addr] == 0u8 && s2.mem[sec_rw_addr] == 0x5au8);
    assert(s1.mem[stack_sec_addr] == 0u8 && s2.mem[stack_sec_addr] == 0x5au8);
}

} // verus!
