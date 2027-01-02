//! Verified same-VMA `CR3` SMP page-table cloning, read-only locking, and
//! multi-core isolation theorem (`1..=64` cores).
//!
//! Zero heap, zero `unsafe`, zero `assume`/`admit`, zero `external_body`, zero
//! `broadcast use`. Every core `c in 0..num_cores` executes the exact same
//! `BOOTX64.EFI` machine code at the exact same fixed VMAs so post-link binary
//! verification (`verify-ct`, `verify-safety`, `verify-secrecy`) stays `O(1)`
//! in core count while hardware page tables enforce strong cross-core isolation:
//!
//! - `(I-1)` Per-core `arena.wf()` (`W^X`, supervisor-only, non-huge,
//!   `MAXPHYADDR`) plus `PTE_ACCESSED` / writable `PTE_DIRTY` pre-set.
//! - `(I-2)` Global page-table self-immutability: no core maps any core's
//!   `pml4_base` or `pool[0..PT_POOL_PAGES]` writable.
//! - `(I-3)` Shared read-only frames (`.text`, `.rdata`, PE headers,
//!   `BOOT_SEED_PAGE`) are never writable on any core.
//! - `(I-4)` Single-writer shared frames (`core0_ctrl_pa`, plus Stage 2 buddy
//!   slabs `(c, slab_phys[c] + p * 4096)`) are non-executable everywhere and
//!   writable only by their unique `owner_core`.
//! - `(I-5)` Cross-core private RAM non-interference: if two distinct cores
//!   `c1 < c2` map the same 4 KiB physical frame `pa`, then `pa` is in
//!   `shared_ro_frames`, `single_writer_frames`, or uncacheable non-executable
//!   `mmio_frames`.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::builder::spec_translate_4level_arena;
use crate::builder::{
    BuildSummary, KernelMemoryLayout, MAX_PE_SECTIONS, PageTableArena, PeSectionSpec,
};
use crate::walk::*;

verus! {

/// Maximum number of symmetric CPU cores supported by the fixed-VMA SMP model.
pub const MAX_SMP_CORES: usize = 64;

/// Maximum number of non-overlapping mapped PE ranges tracked during AP table construction.
const MAX_AP_MAPPED_RANGES: usize = MAX_PE_SECTIONS + 1;

/// Architectural classification of a fixed VMA page in the same-VMA SMP memory map.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SmpVmaKind {
    Unmapped,
    SharedReadOnlyRam { phys: u64, executable: bool },
    SingleWriterSharedRam { phys: u64, writer_core: usize },
    CorePrivateRam,
    DeviceMmio,
}

/// One 4 KiB virtual-to-physical private remap entry for an AP's `.data`/`.bss`/stack page.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ApRemapEntry {
    pub vaddr: u64,
    pub phys: u64,
    pub flags: u64,
}

/// One 4 KiB physical page owned by a single writer core (`owner_core`) and optionally
/// readable (`R-- | NX`) by peer cores (e.g., `core0_ctrl_pa`).
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SingleWriterPage {
    pub owner_core: usize,
    pub phys_page: u64,
}

impl SingleWriterPage {
    /// Convert a single-page descriptor into a 1-page [`SingleWriterRange`].
    pub const fn as_range(self) -> SingleWriterRange {
        SingleWriterRange {
            owner_core: self.owner_core,
            start_phys: self.phys_page,
            num_pages: 1,
        }
    }
}

/// Contiguous range of `num_pages` 4 KiB physical frames starting at `start_phys`.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PhysRange {
    pub start_phys: u64,
    pub num_pages: usize,
}

/// Contiguous range of `num_pages` single-writer 4 KiB physical frames owned by `owner_core`
/// (supports both 1-page `core0_ctrl_pa` and Stage 2 70-page `slab_phys[c]` ranges without
/// rewriting the isolation theorem).
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SingleWriterRange {
    pub owner_core: usize,
    pub start_phys: u64,
    pub num_pages: usize,
}

/// Fixed VMA backing physical addresses and unmapped BSP-only boot ranges for AP `PageTableArena`
/// construction via [`build_ap_page_tables`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ApFixedMappings {
    /// Physical address of `BOOT_SEED_PAGE` (`R-- | NX` at [`BOOT_SEED_BASE`]).
    pub boot_seed_pa: u64,
    /// Physical address of `CORE0_CTRL_PAGE` (`R-- | NX` at [`CORE0_CTRL_READ_BASE`]).
    pub core0_ctrl_read_pa: u64,
    /// Optional physical address of AP's isolated writable dummy control page
    /// (`RW- | NX` at [`CORE0_CTRL_WRITE_BASE`]); `0` leaves [`CORE0_CTRL_WRITE_BASE`] unmapped.
    pub core0_ctrl_write_dummy_pa: u64,
    /// Optional physical address of AP's Virtio notify page at [`MMIO_NOTIFY_BASE`];
    /// `0` leaves [`MMIO_NOTIFY_BASE`] unmapped (e.g., Stage 2 1-queue buddy helper).
    pub notify_pa: u64,
    pub notify_uncacheable: bool,
    /// Optional physical address of AP's Virtio ISR page at [`MMIO_ISR_BASE`];
    /// `0` leaves [`MMIO_ISR_BASE`] unmapped.
    pub isr_pa: u64,
    pub isr_uncacheable: bool,
    /// Physical address of the Local APIC MMIO page (`RW- | UC | NX` at [`MMIO_LAPIC_BASE`]).
    pub lapic_pa: u64,
    /// BSP `ARENA` VMA base + page count guaranteed unmapped in the AP's `CR3`.
    pub bsp_arena_va: u64,
    pub bsp_arena_pages: usize,
    /// Boot `MMAP_BUF` VMA base + page count guaranteed unmapped in the AP's `CR3`.
    pub mmap_buf_va: u64,
    pub mmap_buf_pages: usize,
    /// Optional physical base of AP's 70-page (`280 KiB`) writable TX buddy slab
    /// (`RW- | NX` at [`BUDDY_TX_PUB_VMA`]); `0` leaves TX/RX buddy slabs unmapped.
    pub buddy_tx_slab_pa: u64,
    /// Optional physical base of AP's 70-page (`280 KiB`) read-only RX buddy slab
    /// (`R-- | NX` at [`BUDDY_RX_PUB_VMA`]: `slab_phys[c ^ 1]` when paired, or a
    /// disjoint zeroed 70-page dummy slab when odd standalone). Must be non-zero iff
    /// `buddy_tx_slab_pa != 0`.
    pub buddy_rx_slab_pa: u64,
}

/// Stage 2 Buddy Pod physical slab configuration across `num_cores` online cores (`1..=64`).
///
/// Cores are paired into two-core buddy pods `(2p, 2p + 1)` for `p in 0..(num_cores / 2)`:
/// - Each core `c` owns `slab_phys[c]..+BUDDY_SLAB_BYTES` (`70` pages = `280 KiB`), mapped
///   strictly `RW- | NX` at [`BUDDY_TX_PUB_VMA`] in `CR3[c]`.
/// - If `c` is paired (`(c ^ 1) < num_cores`), its pod buddy `b = c ^ 1` maps `slab_phys[c]`
///   strictly `R-- | NX` at [`BUDDY_RX_PUB_VMA`] in `CR3[b]`.
/// - If `num_cores` is odd, standalone core `num_cores - 1` maps a disjoint 70-page zeroed
///   `standalone_rx_dummy_pa` strictly `R-- | NX` at [`BUDDY_RX_PUB_VMA`].
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BuddyPodConfig {
    pub num_cores: usize,
    pub slab_phys: [u64; MAX_SMP_CORES],
    pub standalone_rx_dummy_pa: u64,
}

/// Internal bounding box tracking the minimum and maximum private physical page frame
/// mapped by a single core, enabling `O(1)` pairwise disjointness fast paths.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PrivBounds {
    has_priv: bool,
    min_pa: u64,
    max_pa: u64,
}

// ============================================================================
// Pure Specifications & Bit-Vector Lemmas
// ============================================================================

/// True iff `pa` is a 4 KiB physical frame belonging to `arena`'s PML4 or PT pool.
pub open spec fn spec_is_arena_pt_frame(arena: &PageTableArena, pa: u64) -> bool {
    pa == arena.pml4_base
        || (arena.pool_base <= pa
            && (pa as int) < (arena.pool_base as int) + (PT_POOL_PAGES as int) * 4096
            && (pa & 0xfffu64) == 0)
}

/// True iff `pa` is a 4 KiB physical frame belonging to ANY core's PML4 or PT pool.
pub open spec fn spec_is_any_arena_pt_frame(arenas: Seq<&PageTableArena>, pa: u64) -> bool {
    exists|k: int| 0 <= k < arenas.len() && spec_is_arena_pt_frame(#[trigger] arenas[k], pa)
}

/// True iff 4 KiB-aligned `pa` lies inside a [`PhysRange`].
pub open spec fn spec_pa_in_phys_range(r: PhysRange, pa: u64) -> bool {
    (pa & 0xfffu64) == 0
        && r.start_phys <= pa
        && (pa as int) < (r.start_phys as int) + (r.num_pages as int) * 4096
}

/// True iff `(owner, pa)` lies inside a [`SingleWriterRange`].
pub open spec fn spec_sw_range_contains(r: SingleWriterRange, owner: nat, pa: u64) -> bool {
    r.owner_core as nat == owner
        && (pa & 0xfffu64) == 0
        && r.start_phys <= pa
        && (pa as int) < (r.start_phys as int) + (r.num_pages as int) * 4096
}

/// Physical 4 KiB frame set denoted by a slice of [`PhysRange`]s.
pub open spec fn spec_phys_ranges_to_set(ranges: Seq<PhysRange>) -> ISet<u64> {
    ISet::new(|pa: u64|
        exists|i: int| 0 <= i < ranges.len() && spec_pa_in_phys_range(#[trigger] ranges[i], pa)
    )
}

/// Single-writer `(owner_core, phys_page)` sequence expanded from one [`SingleWriterRange`].
pub open spec fn spec_sw_one_range(r: SingleWriterRange) -> Seq<(nat, u64)> {
    Seq::new(r.num_pages as nat, |p: int| (r.owner_core as nat, (r.start_phys as int + p * 4096) as u64))
}

/// Single-writer `(owner_core, phys_page)` sequence expanded from a slice of [`SingleWriterRange`]s.
pub open spec fn spec_sw_ranges_to_seq(ranges: Seq<SingleWriterRange>) -> Seq<(nat, u64)>
    decreases ranges.len(),
{
    if ranges.len() == 0 {
        Seq::empty()
    } else {
        spec_sw_ranges_to_seq(ranges.drop_last()) + spec_sw_one_range(ranges.last())
    }
}

/// Valid 4 KiB-aligned physical range with no `u64` overflow.
pub open spec fn spec_phys_range_valid(r: PhysRange) -> bool {
    (r.start_phys & 0xfffu64) == 0
        && (r.start_phys as int) + (r.num_pages as int) * 4096 <= (u64::MAX as int) + 1
}

/// Valid 4 KiB-aligned single-writer range with `owner_core < num_cores` and no `u64` overflow.
pub open spec fn spec_sw_range_valid(r: SingleWriterRange, num_cores: int) -> bool {
    (r.owner_core as int) < num_cores
        && (r.start_phys & 0xfffu64) == 0
        && (r.start_phys as int) + (r.num_pages as int) * 4096 <= (u64::MAX as int) + 1
}

/// Leaf PTE reached from PD `pd_idx` along `(i2, i1)`.
pub open spec fn spec_pd_leaf(arena: &PageTableArena, pd_idx: int, i2: int, i1: int) -> Option<u64> {
    if !(0 <= pd_idx < arena.pool_used as int && 0 <= i2 < PT_ENTRIES && 0 <= i1 < PT_ENTRIES) {
        None
    } else {
        let e2 = arena.pool@[pd_idx].entries@[i2];
        if (e2 & PTE_PRESENT) == 0 {
            None
        } else {
            let pt_idx = spec_phys_to_idx(arena.pool_base, e2 & PAGE_MASK);
            if !(0 <= pt_idx < arena.pool_used as int) {
                None
            } else {
                let pte = arena.pool@[pt_idx].entries@[i1];
                if (pte & PTE_PRESENT) == 0 {
                    None
                } else {
                    Some(pte)
                }
            }
        }
    }
}

/// Leaf PTE reached from PDPT `pdpt_idx` along `(i3, i2, i1)`.
pub open spec fn spec_pdpt_leaf(
    arena: &PageTableArena,
    pdpt_idx: int,
    i3: int,
    i2: int,
    i1: int,
) -> Option<u64> {
    if !(0 <= pdpt_idx < arena.pool_used as int && 0 <= i3 < PT_ENTRIES) {
        None
    } else {
        let e3 = arena.pool@[pdpt_idx].entries@[i3];
        if (e3 & PTE_PRESENT) == 0 {
            None
        } else {
            let pd_idx = spec_phys_to_idx(arena.pool_base, e3 & PAGE_MASK);
            spec_pd_leaf(arena, pd_idx, i2, i1)
        }
    }
}

/// Leaf PTE reached along the 4-level path `(i4, i3, i2, i1)` in `arena`, if all 4 entries are present.
pub open spec fn spec_leaf_entry_at(
    arena: &PageTableArena,
    i4: int,
    i3: int,
    i2: int,
    i1: int,
) -> Option<u64> {
    if !(0 <= i4 < 256) {
        None
    } else {
        let e4 = arena.pml4.entries@[i4];
        if (e4 & PTE_PRESENT) == 0 {
            None
        } else {
            let pdpt_idx = spec_phys_to_idx(arena.pool_base, e4 & PAGE_MASK);
            spec_pdpt_leaf(arena, pdpt_idx, i3, i2, i1)
        }
    }
}

/// Every present entry in leaf PT `pt_idx` has `A` preset and writable `D` preset.
pub open spec fn spec_pt_ad_preset(arena: &PageTableArena, pt_idx: int) -> bool {
    forall|i1: int| 0 <= i1 < PT_ENTRIES && (#[trigger] arena.pool@[pt_idx].entries@[i1] & PTE_PRESENT) != 0 ==> {
        let pte = arena.pool@[pt_idx].entries@[i1];
        (pte & PTE_ACCESSED) != 0 && ((pte & PTE_WRITABLE) != 0 ==> (pte & PTE_DIRTY) != 0)
    }
}

/// Every present PDE in `pd_idx` has `A` preset and its child PT satisfies [`spec_pt_ad_preset`].
pub open spec fn spec_pd_ad_preset(arena: &PageTableArena, pd_idx: int) -> bool {
    forall|i2: int| 0 <= i2 < PT_ENTRIES && (#[trigger] arena.pool@[pd_idx].entries@[i2] & PTE_PRESENT) != 0 ==> {
        let e2 = arena.pool@[pd_idx].entries@[i2];
        let pt_idx = spec_phys_to_idx(arena.pool_base, e2 & PAGE_MASK);
        (e2 & PTE_ACCESSED) != 0
            && (0 <= pt_idx < arena.pool_used as int ==> spec_pt_ad_preset(arena, pt_idx))
    }
}

/// Every present PDPTE in `pdpt_idx` has `A` preset and its child PD satisfies [`spec_pd_ad_preset`].
pub open spec fn spec_pdpt_ad_preset(arena: &PageTableArena, pdpt_idx: int) -> bool {
    forall|i3: int| 0 <= i3 < PT_ENTRIES && (#[trigger] arena.pool@[pdpt_idx].entries@[i3] & PTE_PRESENT) != 0 ==> {
        let e3 = arena.pool@[pdpt_idx].entries@[i3];
        let pd_idx = spec_phys_to_idx(arena.pool_base, e3 & PAGE_MASK);
        (e3 & PTE_ACCESSED) != 0
            && (0 <= pd_idx < arena.pool_used as int ==> spec_pd_ad_preset(arena, pd_idx))
    }
}

/// True iff every reachable present entry in `arena` has `PTE_ACCESSED` pre-set and
/// every reachable writable leaf entry has `PTE_DIRTY` pre-set (preventing hardware
/// A/D writeback faults against read-only page tables).
pub open spec fn spec_arena_ad_preset(arena: &PageTableArena) -> bool {
    forall|i4: int| 0 <= i4 < 256 && (#[trigger] arena.pml4.entries@[i4] & PTE_PRESENT) != 0 ==> {
        let e4 = arena.pml4.entries@[i4];
        let pdpt_idx = spec_phys_to_idx(arena.pool_base, e4 & PAGE_MASK);
        (e4 & PTE_ACCESSED) != 0
            && (0 <= pdpt_idx < arena.pool_used as int ==> spec_pdpt_ad_preset(arena, pdpt_idx))
    }
}

/// True iff `pa` is a core-private RAM frame (not shared-RO, not single-writer, not MMIO).
pub open spec fn spec_is_private_frame(
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
    pa: u64,
) -> bool {
    !shared_ro_frames.contains(pa)
        && !(exists|k: int|
            0 <= k < single_writer_frames.len() && (#[trigger] single_writer_frames[k]).1 == pa)
        && !mmio_frames.contains(pa)
}

/// Per-leaf isolation predicate checked during the 4-level walk of core `c`.
spec fn spec_leaf_isolated_for_core(
    arenas: Seq<&PageTableArena>,
    c: int,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
    pte: u64,
) -> bool {
    let pa = pte & PAGE_MASK;
    let w = (pte & PTE_WRITABLE) != 0;
    let x = (pte & PTE_NX) == 0;
    let pwt = (pte & PTE_PWT) != 0;
    let pcd = (pte & PTE_PCD) != 0;
    &&& (pte & PTE_ACCESSED) != 0
    &&& (w ==> (pte & PTE_DIRTY) != 0)
    &&& (w ==> !spec_is_any_arena_pt_frame(arenas, pa))
    &&& (shared_ro_frames.contains(pa) ==> !w)
    &&& (forall|k: int|
        0 <= k < single_writer_frames.len() && (#[trigger] single_writer_frames[k]).1 == pa ==> (
            !x && (w ==> (c as nat) == single_writer_frames[k].0)
        ))
    &&& (mmio_frames.contains(pa) ==> (pwt && pcd && !x))
}

/// `bounds` encloses every private physical frame mapped by `arena`.
spec fn spec_priv_bounds_cover(
    arena: &PageTableArena,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
    bounds: PrivBounds,
) -> bool {
    forall|i4: int, i3: int, i2: int, i1: int|
        match #[trigger] spec_leaf_entry_at(arena, i4, i3, i2, i1) {
            Some(pte) => {
                let pa = pte & PAGE_MASK;
                spec_is_private_frame(shared_ro_frames, single_writer_frames, mmio_frames, pa) ==> (
                    bounds.has_priv && bounds.min_pa <= pa && pa <= bounds.max_pa
                )
            },
            None => true,
        }
}

/// Master same-VMA `CR3` SMP isolation invariant `(I-1)..(I-5)` across `1..=64` cores.
pub open spec fn spec_smp_arenas_isolated(
    arenas: Seq<&PageTableArena>,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
) -> bool {
    &&& 1 <= arenas.len() <= MAX_SMP_CORES as int
    // (I-1) Per-core structural well-formedness & A/D pre-set
    &&& forall|c: int| 0 <= c < arenas.len() ==>
        (#[trigger] arenas[c]).wf() && spec_arena_ad_preset(arenas[c])
    // (I-2) Global Page-Table Self-Immutability
    &&& forall|c: int, va: u64| 0 <= c < arenas.len() && spec_is_canonical_48(va) ==>
        match #[trigger] spec_translate_4level_arena(arenas[c], va) {
            Some(tr) => tr.writable ==> !spec_is_any_arena_pt_frame(arenas, tr.phys & PAGE_MASK),
            None => true,
        }
    // (I-3) Shared-RO frames are never writable on any core
    &&& forall|c: int, va: u64| 0 <= c < arenas.len() && spec_is_canonical_48(va) ==>
        match #[trigger] spec_translate_4level_arena(arenas[c], va) {
            Some(tr) => shared_ro_frames.contains(tr.phys & PAGE_MASK) ==> !tr.writable,
            None => true,
        }
    // (I-4) Single-writer shared frames have a unique owner, are !executable everywhere,
    //       and are writable ONLY by their owner_core
    &&& forall|k1: int, k2: int|
        0 <= k1 < single_writer_frames.len()
            && 0 <= k2 < single_writer_frames.len()
            && (#[trigger] single_writer_frames[k1]).1 == (#[trigger] single_writer_frames[k2]).1 ==>
            single_writer_frames[k1].0 == single_writer_frames[k2].0
    &&& forall|c: int, va: u64, k: int|
        0 <= c < arenas.len()
            && spec_is_canonical_48(va)
            && 0 <= k < single_writer_frames.len() ==>
            match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => (tr.phys & PAGE_MASK) == (#[trigger] single_writer_frames[k]).1 ==> (
                    !tr.executable && (tr.writable ==> (c as nat) == single_writer_frames[k].0)
                ),
                None => true,
            }
    // MMIO frames are always UC (PWT && PCD) and !executable on any core
    &&& forall|c: int, va: u64| 0 <= c < arenas.len() && spec_is_canonical_48(va) ==>
        match #[trigger] spec_translate_4level_arena(arenas[c], va) {
            Some(tr) => mmio_frames.contains(tr.phys & PAGE_MASK) ==> (tr.pwt && tr.pcd && !tr.executable),
            None => true,
        }
    // (I-5) Cross-core private RAM non-interference
    &&& forall|c1: int, c2: int, va1: u64, va2: u64|
        0 <= c1 < c2 < arenas.len()
            && spec_is_canonical_48(va1)
            && spec_is_canonical_48(va2) ==>
            match (
                #[trigger] spec_translate_4level_arena(arenas[c1], va1),
                #[trigger] spec_translate_4level_arena(arenas[c2], va2),
            ) {
                (Some(tr1), Some(tr2)) =>
                    (tr1.phys & PAGE_MASK) == (tr2.phys & PAGE_MASK) ==> {
                        let pa = tr1.phys & PAGE_MASK;
                        ||| shared_ro_frames.contains(pa)
                        ||| (exists|k: int|
                                0 <= k < single_writer_frames.len()
                                    && (#[trigger] single_writer_frames[k]).1 == pa)
                        ||| (mmio_frames.contains(pa)
                                && tr1.pwt && tr1.pcd && !tr1.executable
                                && tr2.pwt && tr2.pcd && !tr2.executable)
                    },
                _ => true,
            }
}

/// Master Theorem: same-VMA `CR3` SMP isolation across `1..=64` cores.
///
/// Packages `(I-1)` per-core `W^X` / supervisor-only / non-huge / `MAXPHYADDR` / `A`-`D` preset,
/// `(I-2)` global page-table self-immutability, `(I-3)` read-only immutability of shared-RO frames,
/// `(I-4)` strict single-writer exclusivity & non-executability of shared single-writer frames
/// (never writable on two distinct cores!), and `(I-5)` cross-core private RAM non-interference.
pub proof fn theorem_smp_same_vma_cr3_isolation(
    arenas: Seq<&PageTableArena>,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
)
    requires
        spec_smp_arenas_isolated(arenas, shared_ro_frames, single_writer_frames, mmio_frames),
    ensures
        // (I-1) Per-core global W^X, supervisor-only, non-huge, non-null, MAXPHYADDR, A/D preset
        forall|c: int, va: u64| 0 <= c < arenas.len() ==> {
            &&& spec_arena_ad_preset(arenas[c])
            &&& match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => {
                    &&& !(tr.writable && tr.executable)
                    &&& !tr.user
                    &&& !tr.global
                    &&& !tr.is_huge
                    &&& tr.phys != 0
                    &&& (tr.phys as int) < spec_phys_limit(arenas[c].max_phys_bits)
                },
                None => true,
            }
        },
        // (I-2) Global page-table self-immutability
        forall|c: int, va: u64| 0 <= c < arenas.len() && spec_is_canonical_48(va) ==>
            match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => tr.writable ==> !spec_is_any_arena_pt_frame(arenas, tr.phys & PAGE_MASK),
                None => true,
            },
        // (I-3) Shared-RO frames never writable on any core
        forall|c: int, va: u64| 0 <= c < arenas.len() && spec_is_canonical_48(va) ==>
            match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => shared_ro_frames.contains(tr.phys & PAGE_MASK) ==> !tr.writable,
                None => true,
            },
        // (I-4) Single-writer frames: !executable everywhere, writable ONLY by owner_core,
        //       and never writable by two distinct cores simultaneously
        forall|c1: int, c2: int, va1: u64, va2: u64, k: int|
            0 <= c1 < arenas.len()
                && 0 <= c2 < arenas.len()
                && c1 != c2
                && spec_is_canonical_48(va1)
                && spec_is_canonical_48(va2)
                && 0 <= k < single_writer_frames.len() ==>
                match (
                    #[trigger] spec_translate_4level_arena(arenas[c1], va1),
                    #[trigger] spec_translate_4level_arena(arenas[c2], va2),
                ) {
                    (Some(tr1), Some(tr2)) =>
                        (tr1.phys & PAGE_MASK) == (#[trigger] single_writer_frames[k]).1
                            && (tr2.phys & PAGE_MASK) == single_writer_frames[k].1 ==> (
                            !tr1.executable
                                && !tr2.executable
                                && !(tr1.writable && tr2.writable)
                        ),
                    _ => true,
                },
        // (I-5) Cross-core non-interference: any frame mapped by two distinct cores c1 < c2
        //       is either shared-RO (non-writable on both), single-writer (non-executable on
        //       both and writable on at most one), or uncacheable non-executable MMIO
        forall|c1: int, c2: int, va1: u64, va2: u64|
            0 <= c1 < c2 < arenas.len()
                && spec_is_canonical_48(va1)
                && spec_is_canonical_48(va2) ==>
                match (
                    #[trigger] spec_translate_4level_arena(arenas[c1], va1),
                    #[trigger] spec_translate_4level_arena(arenas[c2], va2),
                ) {
                    (Some(tr1), Some(tr2)) =>
                        (tr1.phys & PAGE_MASK) == (tr2.phys & PAGE_MASK) ==> {
                            let pa = tr1.phys & PAGE_MASK;
                            ||| (shared_ro_frames.contains(pa) && !tr1.writable && !tr2.writable)
                            ||| (exists|k: int|
                                    0 <= k < single_writer_frames.len()
                                        && (#[trigger] single_writer_frames[k]).1 == pa
                                        && !tr1.executable
                                        && !tr2.executable
                                        && !(tr1.writable && tr2.writable))
                            ||| (mmio_frames.contains(pa)
                                    && tr1.pwt && tr1.pcd && !tr1.executable
                                    && tr2.pwt && tr2.pcd && !tr2.executable)
                        },
                    _ => true,
                },
{
    assert forall|c: int, va: u64| 0 <= c < arenas.len() implies {
        &&& spec_arena_ad_preset(arenas[c])
        &&& match #[trigger] spec_translate_4level_arena(arenas[c], va) {
            Some(tr) => {
                &&& !(tr.writable && tr.executable)
                &&& !tr.user
                &&& !tr.global
                &&& !tr.is_huge
                &&& tr.phys != 0
                &&& (tr.phys as int) < spec_phys_limit(arenas[c].max_phys_bits)
            },
            None => true,
        }
    } by {
        crate::builder::lemma_wf_implies_global_wx(arenas[c], va);
        crate::builder::lemma_wf_implies_supervisor_only(arenas[c], va);
    }

    assert forall|c1: int, c2: int, va1: u64, va2: u64, k: int|
        0 <= c1 < arenas.len()
            && 0 <= c2 < arenas.len()
            && c1 != c2
            && spec_is_canonical_48(va1)
            && spec_is_canonical_48(va2)
            && 0 <= k < single_writer_frames.len() implies
            match (
                #[trigger] spec_translate_4level_arena(arenas[c1], va1),
                #[trigger] spec_translate_4level_arena(arenas[c2], va2),
            ) {
                (Some(tr1), Some(tr2)) =>
                    (tr1.phys & PAGE_MASK) == (#[trigger] single_writer_frames[k]).1
                        && (tr2.phys & PAGE_MASK) == single_writer_frames[k].1 ==> (
                        !tr1.executable
                            && !tr2.executable
                            && !(tr1.writable && tr2.writable)
                    ),
                _ => true,
            } by {
        match (
            spec_translate_4level_arena(arenas[c1], va1),
            spec_translate_4level_arena(arenas[c2], va2),
        ) {
            (Some(tr1), Some(tr2)) => {
                if (tr1.phys & PAGE_MASK) == single_writer_frames[k].1
                    && (tr2.phys & PAGE_MASK) == single_writer_frames[k].1
                {
                    assert(!tr1.executable);
                    assert(!tr2.executable);
                    if tr1.writable && tr2.writable {
                        assert((c1 as nat) == single_writer_frames[k].0);
                        assert((c2 as nat) == single_writer_frames[k].0);
                    }
                }
            },
            _ => {},
        }
    }

    assert forall|c1: int, c2: int, va1: u64, va2: u64|
        0 <= c1 < c2 < arenas.len()
            && spec_is_canonical_48(va1)
            && spec_is_canonical_48(va2) implies
            match (
                #[trigger] spec_translate_4level_arena(arenas[c1], va1),
                #[trigger] spec_translate_4level_arena(arenas[c2], va2),
            ) {
                (Some(tr1), Some(tr2)) =>
                    (tr1.phys & PAGE_MASK) == (tr2.phys & PAGE_MASK) ==> {
                        let pa = tr1.phys & PAGE_MASK;
                        ||| (shared_ro_frames.contains(pa) && !tr1.writable && !tr2.writable)
                        ||| (exists|k: int|
                                0 <= k < single_writer_frames.len()
                                    && (#[trigger] single_writer_frames[k]).1 == pa
                                    && !tr1.executable
                                    && !tr2.executable
                                    && !(tr1.writable && tr2.writable))
                        ||| (mmio_frames.contains(pa)
                                && tr1.pwt && tr1.pcd && !tr1.executable
                                && tr2.pwt && tr2.pcd && !tr2.executable)
                    },
                _ => true,
            } by {
        match (
            spec_translate_4level_arena(arenas[c1], va1),
            spec_translate_4level_arena(arenas[c2], va2),
        ) {
            (Some(tr1), Some(tr2)) => {
                if (tr1.phys & PAGE_MASK) == (tr2.phys & PAGE_MASK) {
                    let pa = tr1.phys & PAGE_MASK;
                    if shared_ro_frames.contains(pa) {
                        assert(!tr1.writable && !tr2.writable);
                    } else if exists|k: int|
                        0 <= k < single_writer_frames.len()
                            && (#[trigger] single_writer_frames[k]).1 == pa
                    {
                        let k = choose|k: int|
                            0 <= k < single_writer_frames.len()
                                && (#[trigger] single_writer_frames[k]).1 == pa;
                        assert(!tr1.executable && !tr2.executable);
                        if tr1.writable && tr2.writable {
                            assert((c1 as nat) == single_writer_frames[k].0);
                            assert((c2 as nat) == single_writer_frames[k].0);
                        }
                    } else {
                        assert(mmio_frames.contains(pa));
                    }
                }
            },
            _ => {},
        }
    }
}

// ============================================================================
// Bit-Vector & Translation Bridge Lemmas
// ============================================================================

proof fn lemma_phys_or_off_mask(pte_phys: u64, off: u64)
    requires
        (pte_phys & 0xfffu64) == 0,
        pte_phys < (1u64 << 52u64),
        off < 4096,
    ensures
        ((pte_phys | off) & PAGE_MASK) == pte_phys,
{
    assert((1u64 << 52u64) == 0x0010_0000_0000_0000u64) by (bit_vector);
    assert((pte_phys & 0xfffu64) == 0
        && pte_phys < 0x0010_0000_0000_0000u64
        && off < 4096u64
        ==> ((pte_phys | off) & 0x000f_ffff_ffff_f000u64) == pte_phys) by (bit_vector);
}

proof fn lemma_pte_mask_aligned(pte: u64)
    ensures
        ((pte & PAGE_MASK) & 0xfffu64) == 0,
{
    assert(((pte & 0x000f_ffff_ffff_f000u64) & 0xfffu64) == 0u64) by (bit_vector);
}

proof fn lemma_u64_div_mul_aligned(a: u64, b: u64)
    requires
        (a & 0xfffu64) == 0,
        (b & 0xfffu64) == 0,
        a <= b,
    ensures
        a as int + (((b as int) - (a as int)) / 4096) * 4096 == b as int,
{
    lemma_aligned_mod_4k(a);
    lemma_aligned_mod_4k(b);
}

proof fn lemma_phys_in_range_iff(r: PhysRange, pa: u64)
    requires
        spec_phys_range_valid(r),
        (pa & 0xfffu64) == 0,
    ensures
        spec_pa_in_phys_range(r, pa) <==> (
            r.start_phys <= pa
                && (pa as int) < (r.start_phys as int) + (r.num_pages as int) * 4096
        ),
{
}

proof fn lemma_sw_ranges_to_seq_mem(ranges: Seq<SingleWriterRange>, owner: nat, pa: u64)
    requires
        forall|i: int| 0 <= i < ranges.len() ==>
            (#[trigger] ranges[i].start_phys & 0xfffu64) == 0
                && (ranges[i].start_phys as int) + (ranges[i].num_pages as int) * 4096
                    <= (u64::MAX as int) + 1,
    ensures
        (exists|k: int|
            0 <= k < spec_sw_ranges_to_seq(ranges).len()
                && (#[trigger] spec_sw_ranges_to_seq(ranges)[k]) == (owner, pa))
        <==>
        (exists|i: int|
            0 <= i < ranges.len() && spec_sw_range_contains(#[trigger] ranges[i], owner, pa)),
    decreases ranges.len(),
{
    if ranges.len() == 0 {
    } else {
        let prefix = ranges.drop_last();
        let last = ranges.last();
        let s_pre = spec_sw_ranges_to_seq(prefix);
        let s_last = spec_sw_one_range(last);
        let s_all = spec_sw_ranges_to_seq(ranges);
        assert(s_all =~= s_pre + s_last);
        lemma_sw_ranges_to_seq_mem(prefix, owner, pa);

        if exists|k: int| 0 <= k < s_all.len() && (#[trigger] s_all[k]) == (owner, pa) {
            let k = choose|k: int| 0 <= k < s_all.len() && (#[trigger] s_all[k]) == (owner, pa);
            if k < s_pre.len() {
                assert(s_pre[k] == (owner, pa));
                let i = choose|i: int|
                    0 <= i < prefix.len() && spec_sw_range_contains(#[trigger] prefix[i], owner, pa);
                assert(ranges[i] == prefix[i]);
            } else {
                let p = k - s_pre.len();
                assert(0 <= p < last.num_pages as int);
                assert(s_last[p] == (owner, pa));
                let pa_val = (last.start_phys as int + p * 4096) as u64;
                assert(pa == pa_val);
                lemma_aligned_mod_4k(last.start_phys);
                assert((pa_val as int) % 4096 == 0);
                assert((pa_val & 0xfffu64) == 0u64) by (bit_vector)
                    requires pa_val % 4096u64 == 0u64;
                let i = ranges.len() - 1;
                assert(ranges[i] == last);
                assert(spec_sw_range_contains(ranges[i], owner, pa));
            }
        }
        if exists|i: int|
            0 <= i < ranges.len() && spec_sw_range_contains(#[trigger] ranges[i], owner, pa)
        {
            let i = choose|i: int|
                0 <= i < ranges.len() && spec_sw_range_contains(#[trigger] ranges[i], owner, pa);
            if i < prefix.len() {
                assert(prefix[i] == ranges[i]);
                let k = choose|k: int| 0 <= k < s_pre.len() && (#[trigger] s_pre[k]) == (owner, pa);
                assert(s_all[k] == (owner, pa));
            } else {
                assert(i == ranges.len() - 1);
                lemma_u64_div_mul_aligned(last.start_phys, pa);
                let p = ((pa as int) - (last.start_phys as int)) / 4096;
                assert(0 <= p < last.num_pages as int);
                assert(s_last[p] == (owner, pa));
                let k = s_pre.len() + p;
                assert(0 <= k < s_all.len());
                assert(s_all[k] == (owner, pa));
            }
        }
    }
}

proof fn lemma_sw_ranges_to_seq_elem(ranges: Seq<SingleWriterRange>, k: int)
    requires
        0 <= k < spec_sw_ranges_to_seq(ranges).len(),
        forall|i: int| 0 <= i < ranges.len() ==>
            (#[trigger] ranges[i].start_phys & 0xfffu64) == 0
                && (ranges[i].start_phys as int) + (ranges[i].num_pages as int) * 4096
                    <= (u64::MAX as int) + 1,
    ensures
        exists|i: int|
            0 <= i < ranges.len()
                && spec_sw_range_contains(
                    #[trigger] ranges[i],
                    spec_sw_ranges_to_seq(ranges)[k].0,
                    spec_sw_ranges_to_seq(ranges)[k].1,
                ),
{
    let pair = spec_sw_ranges_to_seq(ranges)[k];
    lemma_sw_ranges_to_seq_mem(ranges, pair.0, pair.1);
}

proof fn lemma_translate_to_leaf_entry(arena: &PageTableArena, va: u64)
    requires
        arena.wf(),
        spec_translate_4level_arena(arena, va).is_some(),
    ensures
        ({
            let tr = spec_translate_4level_arena(arena, va).unwrap();
            let i4 = spec_pml4_idx(va);
            let i3 = spec_pdpt_idx(va);
            let i2 = spec_pd_idx(va);
            let i1 = spec_pt_idx(va);
            &&& 0 <= i4 < 256
            &&& 0 <= i3 < PT_ENTRIES
            &&& 0 <= i2 < PT_ENTRIES
            &&& 0 <= i1 < PT_ENTRIES
            &&& spec_leaf_entry_at(arena, i4, i3, i2, i1).is_some()
            &&& ({
                let pte = spec_leaf_entry_at(arena, i4, i3, i2, i1).unwrap();
                &&& (tr.phys & PAGE_MASK) == (pte & PAGE_MASK)
                &&& ((pte & PAGE_MASK) & 0xfffu64) == 0
                &&& tr.writable == ((pte & PTE_WRITABLE) != 0)
                &&& tr.executable == ((pte & PTE_NX) == 0)
                &&& tr.pwt == ((pte & PTE_PWT) != 0)
                &&& tr.pcd == ((pte & PTE_PCD) != 0)
                &&& !tr.user
                &&& !tr.global
                &&& !tr.is_huge
            })
        }),
{
    lemma_indices_in_bounds(va);
    let i4 = spec_pml4_idx(va);
    let i3 = spec_pdpt_idx(va);
    let i2 = spec_pd_idx(va);
    let i1 = spec_pt_idx(va);
    let e4 = arena.pml4.entries@[i4];
    lemma_present_nonzero(e4);
    assert(i4 < 256);
    let pdpt_idx = spec_phys_to_idx(arena.pool_base, e4 & PAGE_MASK);
    let e3 = arena.pool@[pdpt_idx].entries@[i3];
    lemma_present_nonzero(e3);
    let pd_idx = spec_phys_to_idx(arena.pool_base, e3 & PAGE_MASK);
    let e2 = arena.pool@[pd_idx].entries@[i2];
    lemma_present_nonzero(e2);
    let pt_idx = spec_phys_to_idx(arena.pool_base, e2 & PAGE_MASK);
    let pte = arena.pool@[pt_idx].entries@[i1];
    lemma_present_nonzero(pte);
    assert(spec_leaf_entry_at(arena, i4, i3, i2, i1) == Some(pte));
    lemma_phys_limit_bounds(arena.max_phys_bits);
    lemma_phys_or_off_mask(pte & PAGE_MASK, spec_page_off_4k(va));
}

proof fn lemma_same_page_translation_offset(arena: &PageTableArena, base_va: u64, va: u64)
    requires
        arena.wf(),
        spec_is_canonical_lower(base_va),
        (base_va & 0xfffu64) == 0,
        base_va <= va,
        (va as int) < (base_va as int) + 4096,
    ensures
        (va >> 12u64) == (base_va >> 12u64),
        spec_is_canonical_lower(va),
        spec_page_off_4k(va) == (va - base_va) as u64,
        match spec_translate_4level_arena(arena, base_va) {
            Some(tr0) => {
                &&& (tr0.phys & 0xfffu64) == 0
                &&& tr0.phys != 0
                &&& (tr0.phys as int) < spec_phys_limit(arena.max_phys_bits)
                &&& spec_translate_4level_arena(arena, va) == Some(Translation {
                    phys: (tr0.phys + spec_page_off_4k(va)) as u64,
                    ..tr0
                })
            },
            None => spec_translate_4level_arena(arena, va) == None::<Translation>,
        },
{
    let off = (va - base_va) as u64;
    lemma_add_off_same_page(base_va, off);
    lemma_same_page_same_indices(va, base_va);
    lemma_indices_in_bounds(base_va);
    assert(va < CANONICAL_LOWER_LIMIT) by (bit_vector)
        requires
            (va >> 12u64) == (base_va >> 12u64),
            base_va < 0x0000_8000_0000_0000u64;
    if let Some(tr0) = spec_translate_4level_arena(arena, base_va) {
        lemma_translate_to_leaf_entry(arena, base_va);
        crate::builder::lemma_wf_implies_supervisor_only(arena, base_va);
        let pte = spec_leaf_entry_at(
            arena,
            spec_pml4_idx(base_va),
            spec_pdpt_idx(base_va),
            spec_pd_idx(base_va),
            spec_pt_idx(base_va),
        ).unwrap();
        let pa = pte & PAGE_MASK;
        assert(spec_page_off_4k(base_va) == 0u64) by (bit_vector)
            requires (base_va & 0xfffu64) == 0u64;
        lemma_or_eq_add_4k(pa, 0u64);
        assert(tr0.phys == pa);
        lemma_or_eq_add_4k(pa, off);
        assert(spec_translate_4level_arena(arena, va) == Some(Translation {
            phys: (tr0.phys + off) as u64,
            ..tr0
        }));
    }
}

// ============================================================================
// Range Mutators: `lock_vma_range_ro` & `unmap_vma_range`
// ============================================================================

/// Remap an existing contiguous range `[base_va, base_va + num_pages * 4096)` in-place
/// to strictly read-only, non-executable (`PTE_PRESENT | PTE_ACCESSED | PTE_NX`),
/// preserving each page's physical backing frame, `arena.wf()`, and every translation
/// outside `[base_va, base_va + num_pages * 4096)`.
///
/// Used on Core 0 right before entering `serve_loop` to lock `ARENA` (`129` pages:
/// `PML4 + PT_POOL`) read-only, discharging `(I-2)` Global Page-Table Self-Immutability.
pub fn lock_vma_range_ro(
    arena: &mut PageTableArena,
    base_va: u64,
    num_pages: usize,
) -> (res: Result<(), MmuError>)
    requires
        old(arena).wf(),
    ensures
        final(arena).wf(),
        final(arena).pml4_base == old(arena).pml4_base,
        final(arena).pool_base == old(arena).pool_base,
        final(arena).max_phys_bits == old(arena).max_phys_bits,
        match res {
            Ok(()) => {
                &&& (base_va & 0xfffu64) == 0
                &&& (base_va as int) + (num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int
                &&& forall|va: u64|
                    base_va <= va && (va as int) < (base_va as int) + (num_pages as int) * 4096 ==> (
                        spec_translate_4level_arena(old(arena), va).is_some()
                        && #[trigger] spec_translate_4level_arena(final(arena), va) == Some(Translation {
                            phys: spec_translate_4level_arena(old(arena), va).unwrap().phys,
                            writable: false,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                    )
                &&& forall|va: u64|
                    va < base_va || (va as int) >= (base_va as int) + (num_pages as int) * 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va)
                            == spec_translate_4level_arena(old(arena), va)
            },
            Err(_) => true,
        },
{
    if (base_va & 0xfffu64) != 0 {
        return Err(MmuError::UnalignedAddress);
    }
    let Some(span_bytes) = (num_pages as u64).checked_mul(PAGE_SIZE as u64) else {
        return Err(MmuError::AddressOverflow);
    };
    let Some(end_va) = base_va.checked_add(span_bytes) else {
        return Err(MmuError::AddressOverflow);
    };
    if end_va > CANONICAL_LOWER_LIMIT {
        return Err(MmuError::NonCanonicalAddress);
    }
    if num_pages == 0 {
        return Ok(());
    }

    // Pass 1: verify every target page is currently mapped so we fail atomically without
    // partial page-table mutations.
    let mut chk: usize = 0;
    while chk < num_pages
        invariant
            arena.wf(),
            *arena == *old(arena),
            (base_va & 0xfffu64) == 0,
            end_va as int == (base_va as int) + (num_pages as int) * 4096,
            end_va <= CANONICAL_LOWER_LIMIT,
            0 <= chk <= num_pages,
            forall|q: int| 0 <= q < chk as int ==>
                #[trigger] spec_translate_4level_arena(old(arena), (base_va as int + q * 4096) as u64).is_some(),
        decreases num_pages - chk,
    {
        let page_va = base_va + (chk as u64) * 4096u64;
        if arena.lookup_effective(page_va).is_none() {
            return Err(MmuError::OverlapsUnexpectedMapping);
        }
        chk += 1;
    }

    let ro_flags = PTE_PRESENT | PTE_ACCESSED | PTE_NX;
    proof { lemma_fixed_leaf_flags(); }

    let mut p: usize = 0;
    while p < num_pages
        invariant
            old(arena).wf(),
            arena.wf(),
            arena.pml4_base == old(arena).pml4_base,
            arena.pool_base == old(arena).pool_base,
            arena.max_phys_bits == old(arena).max_phys_bits,
            ro_flags == (PTE_PRESENT | PTE_ACCESSED | PTE_NX),
            spec_valid_leaf_flags(ro_flags),
            (ro_flags & PTE_WRITABLE) == 0,
            (ro_flags & PTE_NX) != 0,
            (ro_flags & PTE_PWT) == 0,
            (ro_flags & PTE_PCD) == 0,
            (base_va & 0xfffu64) == 0,
            end_va as int == (base_va as int) + (num_pages as int) * 4096,
            end_va <= CANONICAL_LOWER_LIMIT,
            0 <= p <= num_pages,
            forall|q: int| 0 <= q < num_pages as int ==>
                #[trigger] spec_translate_4level_arena(old(arena), (base_va as int + q * 4096) as u64).is_some(),
            forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + (p as int) * 4096 ==> (
                    spec_translate_4level_arena(old(arena), va).is_some()
                    && #[trigger] spec_translate_4level_arena(arena, va) == Some(Translation {
                        phys: spec_translate_4level_arena(old(arena), va).unwrap().phys,
                        writable: false,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    })
                ),
            forall|va: u64|
                va < base_va || (va as int) >= (base_va as int) + (p as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(arena, va)
                        == spec_translate_4level_arena(old(arena), va),
        decreases num_pages - p,
    {
        let page_va = base_va + (p as u64) * 4096u64;
        let ghost pre_arena = *arena;
        let Some(cur_tr) = arena.lookup_effective(page_va) else {
            return Err(MmuError::VerificationFailed);
        };
        if let Err(e) = arena.map_page_4k(page_va, cur_tr.phys, ro_flags) {
            return Err(e);
        }
        proof {
            lemma_aligned_mod_4k(base_va);
            assert(page_va % 4096u64 == 0u64);
            assert((page_va & 0xfffu64) == 0u64) by (bit_vector)
                requires page_va % 4096u64 == 0u64;
            assert(spec_translate_4level_arena(&pre_arena, page_va)
                == spec_translate_4level_arena(old(arena), page_va));
            assert forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + ((p as int) + 1) * 4096 implies (
                    spec_translate_4level_arena(old(arena), va).is_some()
                    && #[trigger] spec_translate_4level_arena(arena, va) == Some(Translation {
                        phys: spec_translate_4level_arena(old(arena), va).unwrap().phys,
                        writable: false,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    })
                ) by {
                if (va as int) < (page_va as int) {
                    PageTableArena::lemma_outside_aligned_page_shift(va, page_va);
                    assert(spec_translate_4level_arena(arena, va)
                        == spec_translate_4level_arena(&pre_arena, va));
                } else {
                    lemma_same_page_translation_offset(old(arena), page_va, va);
                    lemma_indices_in_bounds(va);
                    lemma_phys_limit_bounds(old(arena).max_phys_bits);
                    assert((1u64 << 52u64) == 0x0010_0000_0000_0000u64) by (bit_vector);
                    assert((cur_tr.phys as int) + (spec_page_off_4k(va) as int) <= u64::MAX as int);
                    assert(spec_translate_4level_arena(old(arena), va).is_some());
                    assert(spec_translate_4level_arena(old(arena), va).unwrap().phys
                        == (cur_tr.phys + spec_page_off_4k(va)) as u64);
                    assert((va >> 12u64) == (page_va >> 12u64));
                }
            }
            assert forall|va: u64|
                va < base_va || (va as int) >= (base_va as int) + ((p as int) + 1) * 4096 implies
                #[trigger] spec_translate_4level_arena(arena, va)
                    == spec_translate_4level_arena(old(arena), va) by {
                PageTableArena::lemma_outside_aligned_page_shift(va, page_va);
                assert(spec_translate_4level_arena(arena, va)
                    == spec_translate_4level_arena(&pre_arena, va));
            }
        }
        p += 1;
    }
    Ok(())
}

/// Unmap a contiguous range `[base_va, base_va + num_pages * 4096)`, preserving `arena.wf()`
/// and every translation outside that range identically.
pub fn unmap_vma_range(
    arena: &mut PageTableArena,
    base_va: u64,
    num_pages: usize,
) -> (res: Result<(), MmuError>)
    requires
        old(arena).wf(),
    ensures
        final(arena).wf(),
        final(arena).pml4_base == old(arena).pml4_base,
        final(arena).pool_base == old(arena).pool_base,
        final(arena).max_phys_bits == old(arena).max_phys_bits,
        final(arena).pool_used == old(arena).pool_used,
        match res {
            Ok(()) => {
                &&& (base_va & 0xfffu64) == 0
                &&& (base_va as int) + (num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int
                &&& forall|va: u64|
                    base_va <= va && (va as int) < (base_va as int) + (num_pages as int) * 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va) == None::<Translation>
                &&& forall|va: u64|
                    va < base_va || (va as int) >= (base_va as int) + (num_pages as int) * 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va)
                            == spec_translate_4level_arena(old(arena), va)
            },
            Err(_) => true,
        },
{
    if (base_va & 0xfffu64) != 0 {
        return Err(MmuError::UnalignedAddress);
    }
    let Some(span_bytes) = (num_pages as u64).checked_mul(PAGE_SIZE as u64) else {
        return Err(MmuError::AddressOverflow);
    };
    let Some(end_va) = base_va.checked_add(span_bytes) else {
        return Err(MmuError::AddressOverflow);
    };
    if end_va > CANONICAL_LOWER_LIMIT {
        return Err(MmuError::NonCanonicalAddress);
    }
    let mut p: usize = 0;
    while p < num_pages
        invariant
            arena.wf(),
            arena.pml4_base == old(arena).pml4_base,
            arena.pool_base == old(arena).pool_base,
            arena.max_phys_bits == old(arena).max_phys_bits,
            arena.pool_used == old(arena).pool_used,
            (base_va & 0xfffu64) == 0,
            end_va as int == (base_va as int) + (num_pages as int) * 4096,
            end_va <= CANONICAL_LOWER_LIMIT,
            0 <= p <= num_pages,
            forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + (p as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(arena, va) == None::<Translation>,
            forall|va: u64|
                va < base_va || (va as int) >= (base_va as int) + (p as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(arena, va)
                        == spec_translate_4level_arena(old(arena), va),
        decreases num_pages - p,
    {
        let page_va = base_va + (p as u64) * 4096u64;
        let ghost pre_arena = *arena;
        if let Err(e) = arena.unmap_page_4k(page_va) {
            return Err(e);
        }
        proof {
            lemma_aligned_mod_4k(base_va);
            assert(page_va % 4096u64 == 0u64);
            assert((page_va & 0xfffu64) == 0u64) by (bit_vector)
                requires page_va % 4096u64 == 0u64;
            assert forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + ((p as int) + 1) * 4096 implies
                #[trigger] spec_translate_4level_arena(arena, va) == None::<Translation> by {
                if (va as int) < (page_va as int) {
                    PageTableArena::lemma_outside_aligned_page_shift(va, page_va);
                    assert(spec_translate_4level_arena(arena, va)
                        == spec_translate_4level_arena(&pre_arena, va));
                } else {
                    let off = (va - page_va) as u64;
                    lemma_add_off_same_page(page_va, off);
                }
            }
            assert forall|va: u64|
                va < base_va || (va as int) >= (base_va as int) + ((p as int) + 1) * 4096 implies
                #[trigger] spec_translate_4level_arena(arena, va)
                    == spec_translate_4level_arena(old(arena), va) by {
                PageTableArena::lemma_outside_aligned_page_shift(va, page_va);
                assert(spec_translate_4level_arena(arena, va)
                    == spec_translate_4level_arena(&pre_arena, va));
            }
        }
        p += 1;
    }
    Ok(())
}

// ============================================================================
// AP Same-VMA Page-Table Constructor: `build_ap_page_tables`
// ============================================================================

/// Helper: check whether `va` matches one of the reserved SMP fixed VMAs (including buddy slabs & guard).
fn is_fixed_smp_vma(va: u64) -> (hit: bool)
    ensures
        hit == (va == MMIO_NOTIFY_BASE as u64
            || va == (MMIO_NOTIFY_BASE + PAGE_SIZE) as u64
            || va == MMIO_ISR_BASE as u64
            || va == MMIO_LAPIC_BASE as u64
            || va == BOOT_SEED_BASE as u64
            || va == CORE0_CTRL_READ_BASE as u64
            || va == CORE0_CTRL_WRITE_BASE as u64
            || (va >= BUDDY_TX_PUB_VMA as u64 && va < (BUDDY_RX_PUB_VMA + BUDDY_SLAB_BYTES) as u64)),
{
    va == MMIO_NOTIFY_BASE as u64
        || va == (MMIO_NOTIFY_BASE + PAGE_SIZE) as u64
        || va == MMIO_ISR_BASE as u64
        || va == MMIO_LAPIC_BASE as u64
        || va == BOOT_SEED_BASE as u64
        || va == CORE0_CTRL_READ_BASE as u64
        || va == CORE0_CTRL_WRITE_BASE as u64
        || (va >= BUDDY_TX_PUB_VMA as u64 && va < (BUDDY_RX_PUB_VMA + BUDDY_SLAB_BYTES) as u64)
}

/// Helper: verify `pages` contiguous 4 KiB pages starting at `start` translate `RW- | NX`
/// (supervisor-only, write-back, non-global, non-huge — allowing non-identity private PAs).
fn verify_ap_rw_nx_pages(arena: &PageTableArena, start: usize, pages: usize) -> (ok: bool)
    requires
        arena.wf(),
    ensures
        ok ==> (
            (start & 0xfffusize) == 0
            && forall|p: int| 0 <= p < pages as int ==>
                match #[trigger] spec_translate_4level_arena(arena, (start as int + p * 4096) as u64) {
                    Some(tr) => tr.writable && !tr.executable && !tr.user && !tr.pwt && !tr.pcd && !tr.global && !tr.is_huge,
                    None => false,
                }
        ),
{
    if (start & (PAGE_SIZE - 1)) != 0 {
        return false;
    }
    let mut p: usize = 0;
    while p < pages
        invariant
            arena.wf(),
            (start & 0xfffusize) == 0,
            0 <= p <= pages,
            forall|q: int| 0 <= q < p as int ==>
                match #[trigger] spec_translate_4level_arena(arena, (start as int + q * 4096) as u64) {
                    Some(tr) => tr.writable && !tr.executable && !tr.user && !tr.pwt && !tr.pcd && !tr.global && !tr.is_huge,
                    None => false,
                },
        decreases pages - p,
    {
        let Some(off) = p.checked_mul(PAGE_SIZE) else {
            return false;
        };
        let Some(addr) = start.checked_add(off) else {
            return false;
        };
        let Some(tr) = arena.lookup_effective(addr as u64) else {
            return false;
        };
        if !tr.writable || tr.executable || tr.user || tr.pwt || tr.pcd || tr.global || tr.is_huge {
            return false;
        }
        p += 1;
    }
    true
}

/// Helper: map PE headers (`R--`) and non-writable PE sections (`R-X` / `R--`), recording
/// all section spans so private remaps cannot overlap RO/exec PE sections.
fn ap_map_ro_pe_sections(
    ap_arena: &mut PageTableArena,
    layout: &KernelMemoryLayout,
    sections: &[PeSectionSpec],
    mapped_starts: &mut [usize; MAX_AP_MAPPED_RANGES],
    mapped_ends: &mut [usize; MAX_AP_MAPPED_RANGES],
    mapped_is_ro: &mut [bool; MAX_AP_MAPPED_RANGES],
) -> (res: Result<(usize, usize, usize, usize), MmuError>)
    requires
        old(ap_arena).wf(),
        sections@.len() > 0 && sections@.len() <= MAX_PE_SECTIONS,
        layout.image_base >= 4096,
        (layout.image_base & 0xfffusize) == 0,
        layout.headers_len > 0,
    ensures
        final(ap_arena).wf(),
        final(ap_arena).pml4_base == old(ap_arena).pml4_base,
        final(ap_arena).pool_base == old(ap_arena).pool_base,
        final(ap_arena).max_phys_bits == old(ap_arena).max_phys_bits,
        match res {
            Ok((mapped_count, img_end, _rx, _ro)) => {
                1 <= mapped_count <= MAX_AP_MAPPED_RANGES && layout.image_base < img_end
            },
            Err(_) => true,
        },
{
    let ro_flags = PTE_PRESENT | PTE_ACCESSED | PTE_NX;
    let (hdr_start, hdr_end) = match ap_arena.map_range_identity(
        layout.image_base,
        layout.headers_len,
        ro_flags,
    ) {
        Ok(span) => span,
        Err(e) => return Err(e),
    };
    if hdr_end <= hdr_start {
        return Err(MmuError::InvalidPeLayout);
    }
    proof {
        let ib = layout.image_base as u64;
        assert((ib & !0xfffu64) == ib) by (bit_vector)
            requires (ib & 0xfffu64) == 0u64;
        assert(hdr_start == layout.image_base);
    }

    mapped_starts[0] = hdr_start;
    mapped_ends[0] = hdr_end;
    mapped_is_ro[0] = true;
    let mut mapped_count: usize = 1;
    let mut rx_pages: usize = 0;
    let mut ro_pages: usize = (hdr_end - hdr_start) / PAGE_SIZE;
    let mut img_end: usize = hdr_end;

    let mut i: usize = 0;
    while i < sections.len()
        invariant
            ap_arena.wf(),
            ap_arena.pml4_base == old(ap_arena).pml4_base,
            ap_arena.pool_base == old(ap_arena).pool_base,
            ap_arena.max_phys_bits == old(ap_arena).max_phys_bits,
            0 <= i <= sections.len(),
            sections.len() <= MAX_PE_SECTIONS,
            1 <= mapped_count <= i + 1,
            mapped_count <= MAX_AP_MAPPED_RANGES,
            layout.image_base >= 4096,
            (layout.image_base & 0xfffusize) == 0,
            hdr_start == layout.image_base,
            hdr_start < hdr_end <= img_end,
        decreases sections.len() - i,
    {
        let sec = sections[i];
        if sec.len > 0 {
            if sec.is_exec && sec.is_write {
                return Err(MmuError::RwxSection);
            }
            if sec.start == 0 || (sec.start & (PAGE_SIZE - 1)) != 0 || sec.start < layout.image_base {
                return Err(MmuError::InvalidPeLayout);
            }
            let Some(sec_end_raw) = sec.start.checked_add(sec.len) else {
                return Err(MmuError::AddressOverflow);
            };
            let Some(sec_end_plus) = sec_end_raw.checked_add(PAGE_SIZE - 1) else {
                return Err(MmuError::AddressOverflow);
            };
            let sec_end = sec_end_plus & !(PAGE_SIZE - 1);
            if sec_end <= sec.start {
                return Err(MmuError::InvalidPeLayout);
            }
            let mut j: usize = 0;
            while j < mapped_count
                invariant
                    ap_arena.wf(),
                    ap_arena.pml4_base == old(ap_arena).pml4_base,
                    ap_arena.pool_base == old(ap_arena).pool_base,
                    ap_arena.max_phys_bits == old(ap_arena).max_phys_bits,
                    0 <= j <= mapped_count,
                    mapped_count <= MAX_AP_MAPPED_RANGES,
                decreases mapped_count - j,
            {
                if !(sec_end <= mapped_starts[j] || sec.start >= mapped_ends[j]) {
                    return Err(MmuError::OverlappingSections);
                }
                j += 1;
            }
            if !sec.is_write {
                if (layout.k_guard >= sec.start && layout.k_guard < sec_end)
                    || (layout.k_top_guard >= sec.start && layout.k_top_guard < sec_end)
                    || (layout.df_guard >= sec.start && layout.df_guard < sec_end)
                {
                    return Err(MmuError::OverlapsGuardPage);
                }
                let flags = if sec.is_exec {
                    PTE_PRESENT | PTE_ACCESSED
                } else {
                    PTE_PRESENT | PTE_ACCESSED | PTE_NX
                };
                let (ms, me) = match ap_arena.map_range_identity(sec.start, sec.len, flags) {
                    Ok(span) => span,
                    Err(e) => return Err(e),
                };
                let pages = (me - ms) / PAGE_SIZE;
                if sec.is_exec {
                    rx_pages = match rx_pages.checked_add(pages) {
                        Some(v) => v,
                        None => return Err(MmuError::AddressOverflow),
                    };
                } else {
                    ro_pages = match ro_pages.checked_add(pages) {
                        Some(v) => v,
                        None => return Err(MmuError::AddressOverflow),
                    };
                }
                mapped_is_ro[mapped_count] = true;
            } else {
                mapped_is_ro[mapped_count] = false;
            }
            mapped_starts[mapped_count] = sec.start;
            mapped_ends[mapped_count] = sec_end;
            mapped_count += 1;
            if sec_end > img_end {
                img_end = sec_end;
            }
        }
        i += 1;
    }
    Ok((mapped_count, img_end, rx_pages, ro_pages))
}

/// Helper: validate and apply AP private `.data`/`.bss`/stack remaps.
fn ap_apply_private_remaps(
    ap_arena: &mut PageTableArena,
    private_remaps: &[ApRemapEntry],
    mapped_starts: &[usize; MAX_AP_MAPPED_RANGES],
    mapped_ends: &[usize; MAX_AP_MAPPED_RANGES],
    mapped_is_ro: &[bool; MAX_AP_MAPPED_RANGES],
    mapped_count: usize,
) -> (res: Result<(usize, usize), MmuError>)
    requires
        old(ap_arena).wf(),
        mapped_count <= MAX_AP_MAPPED_RANGES,
    ensures
        final(ap_arena).wf(),
        final(ap_arena).pml4_base == old(ap_arena).pml4_base,
        final(ap_arena).pool_base == old(ap_arena).pool_base,
        final(ap_arena).max_phys_bits == old(ap_arena).max_phys_bits,
{
    let ap_pml4_pa = ap_arena.pml4_base;
    let ap_pool_pa = ap_arena.pool_base;
    let ap_pool_end = ap_pool_pa + (PT_POOL_PAGES as u64) * 4096u64;
    let mut extra_ro: usize = 0;
    let mut rw_pages: usize = 0;
    let mut r_idx: usize = 0;
    while r_idx < private_remaps.len()
        invariant
            ap_arena.wf(),
            ap_arena.pml4_base == old(ap_arena).pml4_base,
            ap_arena.pool_base == old(ap_arena).pool_base,
            ap_arena.max_phys_bits == old(ap_arena).max_phys_bits,
            mapped_count <= MAX_AP_MAPPED_RANGES,
            0 <= r_idx <= private_remaps.len(),
        decreases private_remaps.len() - r_idx,
    {
        let entry = private_remaps[r_idx];
        if entry.vaddr == 0 || entry.phys == 0 {
            return Err(MmuError::OverlapsNullPage);
        }
        if (entry.vaddr & 0xfffu64) != 0 || (entry.phys & 0xfffu64) != 0 {
            return Err(MmuError::UnalignedAddress);
        }
        if (entry.flags & PTE_NX) == 0 || (entry.flags & PTE_ACCESSED) == 0 {
            return Err(MmuError::InvalidFlags);
        }
        if (entry.flags & PTE_WRITABLE) != 0 && (entry.flags & PTE_DIRTY) == 0 {
            return Err(MmuError::InvalidFlags);
        }
        if is_fixed_smp_vma(entry.vaddr) {
            return Err(MmuError::OverlapsUnexpectedMapping);
        }
        if entry.phys == ap_pml4_pa || (entry.phys >= ap_pool_pa && entry.phys < ap_pool_end) {
            return Err(MmuError::OverlapsUnexpectedMapping);
        }
        let mut m: usize = 0;
        while m < mapped_count
            invariant
                ap_arena.wf(),
                ap_arena.pml4_base == old(ap_arena).pml4_base,
                ap_arena.pool_base == old(ap_arena).pool_base,
                ap_arena.max_phys_bits == old(ap_arena).max_phys_bits,
                0 <= m <= mapped_count,
                mapped_count <= MAX_AP_MAPPED_RANGES,
            decreases mapped_count - m,
        {
            if mapped_is_ro[m]
                && entry.vaddr >= mapped_starts[m] as u64
                && entry.vaddr < mapped_ends[m] as u64
            {
                return Err(MmuError::OverlapsUnexpectedMapping);
            }
            m += 1;
        }
        if let Err(e) = ap_arena.map_page_4k(entry.vaddr, entry.phys, entry.flags) {
            return Err(e);
        }
        if (entry.flags & PTE_WRITABLE) != 0 {
            rw_pages = match rw_pages.checked_add(1) {
                Some(v) => v,
                None => return Err(MmuError::AddressOverflow),
            };
        } else {
            extra_ro = match extra_ro.checked_add(1) {
                Some(v) => v,
                None => return Err(MmuError::AddressOverflow),
            };
        }
        r_idx += 1;
    }
    Ok((extra_ro, rw_pages))
}

/// Helper: verify every byte in `[base_va, base_va + num_pages * 4096)` translates to `None`.
fn ap_verify_unmapped_range(
    ap_arena: &PageTableArena,
    base_va: u64,
    num_pages: usize,
) -> (ok: bool)
    requires
        ap_arena.wf(),
        (base_va & 0xfffu64) == 0,
        (base_va as int) + (num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int,
    ensures
        ok ==> forall|va: u64|
            base_va <= va && (va as int) < (base_va as int) + (num_pages as int) * 4096 ==>
                #[trigger] spec_translate_4level_arena(ap_arena, va) == None::<Translation>,
{
    let mut p: usize = 0;
    while p < num_pages
        invariant
            ap_arena.wf(),
            (base_va & 0xfffu64) == 0,
            (base_va as int) + (num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int,
            0 <= p <= num_pages,
            forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + (p as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(ap_arena, va) == None::<Translation>,
        decreases num_pages - p,
    {
        let page_va = base_va + (p as u64) * 4096u64;
        if ap_arena.lookup_effective(page_va).is_some() {
            return false;
        }
        proof {
            lemma_aligned_mod_4k(base_va);
            assert(page_va % 4096u64 == 0u64);
            assert((page_va & 0xfffu64) == 0u64) by (bit_vector)
                requires page_va % 4096u64 == 0u64;
            assert forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + ((p as int) + 1) * 4096 implies
                #[trigger] spec_translate_4level_arena(ap_arena, va) == None::<Translation> by {
                if (va as int) >= (page_va as int) {
                    lemma_same_page_translation_offset(ap_arena, page_va, va);
                }
            }
        }
        p += 1;
    }
    true
}

/// Helper: map the 6 fixed SMP VMAs (`BOOT_SEED_BASE`, `CORE0_CTRL_READ_BASE`, optional
/// `CORE0_CTRL_WRITE_BASE`, optional `MMIO_NOTIFY_BASE` / `MMIO_ISR_BASE`, and `MMIO_LAPIC_BASE`).
fn ap_map_fixed_vmas(ap_arena: &mut PageTableArena, fixed: &ApFixedMappings) -> (res: Result<(), MmuError>)
    requires
        old(ap_arena).wf(),
    ensures
        final(ap_arena).wf(),
        final(ap_arena).pml4_base == old(ap_arena).pml4_base,
        final(ap_arena).pool_base == old(ap_arena).pool_base,
        final(ap_arena).max_phys_bits == old(ap_arena).max_phys_bits,
{
    let ro_flags = PTE_PRESENT | PTE_ACCESSED | PTE_NX;
    let rw_wb_flags = PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
    let rw_uc_flags =
        PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
    let notify_flags = if fixed.notify_uncacheable { rw_uc_flags } else { rw_wb_flags };
    let isr_flags = if fixed.isr_uncacheable {
        PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX
    } else {
        ro_flags
    };
    if let Err(e) = ap_arena.map_page_4k(BOOT_SEED_BASE as u64, fixed.boot_seed_pa, ro_flags) {
        return Err(e);
    }
    if let Err(e) = ap_arena.map_page_4k(CORE0_CTRL_READ_BASE as u64, fixed.core0_ctrl_read_pa, ro_flags) {
        return Err(e);
    }
    if fixed.core0_ctrl_write_dummy_pa != 0 {
        if let Err(e) = ap_arena.map_page_4k(
            CORE0_CTRL_WRITE_BASE as u64,
            fixed.core0_ctrl_write_dummy_pa,
            rw_wb_flags,
        ) {
            return Err(e);
        }
    }
    if fixed.notify_pa != 0 {
        if let Err(e) = ap_arena.map_page_4k(MMIO_NOTIFY_BASE as u64, fixed.notify_pa, notify_flags) {
            return Err(e);
        }
        if let Err(e) = ap_arena.map_page_4k((MMIO_NOTIFY_BASE + PAGE_SIZE) as u64, fixed.notify_pa, notify_flags) {
            return Err(e);
        }
    }
    if fixed.isr_pa != 0 {
        if let Err(e) = ap_arena.map_page_4k(MMIO_ISR_BASE as u64, fixed.isr_pa, isr_flags) {
            return Err(e);
        }
    }
    if let Err(e) = ap_arena.map_page_4k(MMIO_LAPIC_BASE as u64, fixed.lapic_pa, rw_uc_flags) {
        return Err(e);
    }
    Ok(())
}

/// Helper: unmap BSP `ARENA`, boot `MMAP_BUF`, null page `0x0`, and the 3 stack guards.
fn ap_unmap_guards_and_boot_ranges(
    ap_arena: &mut PageTableArena,
    layout: &KernelMemoryLayout,
    fixed: &ApFixedMappings,
) -> (res: Result<(), MmuError>)
    requires
        old(ap_arena).wf(),
    ensures
        final(ap_arena).wf(),
        final(ap_arena).pml4_base == old(ap_arena).pml4_base,
        final(ap_arena).pool_base == old(ap_arena).pool_base,
        final(ap_arena).max_phys_bits == old(ap_arena).max_phys_bits,
        match res {
            Ok(()) => {
                &&& (fixed.bsp_arena_va & 0xfffu64) == 0
                &&& (fixed.bsp_arena_va as int) + (fixed.bsp_arena_pages as int) * 4096
                    <= CANONICAL_LOWER_LIMIT as int
                &&& (fixed.mmap_buf_va & 0xfffu64) == 0
                &&& (fixed.mmap_buf_va as int) + (fixed.mmap_buf_pages as int) * 4096
                    <= CANONICAL_LOWER_LIMIT as int
            },
            Err(_) => true,
        },
{
    if let Err(e) = unmap_vma_range(ap_arena, fixed.bsp_arena_va, fixed.bsp_arena_pages) {
        return Err(e);
    }
    if let Err(e) = unmap_vma_range(ap_arena, fixed.mmap_buf_va, fixed.mmap_buf_pages) {
        return Err(e);
    }
    if let Err(e) = ap_arena.unmap_page_4k(0u64) {
        return Err(e);
    }
    if let Err(e) = ap_arena.unmap_page_4k(layout.k_guard as u64) {
        return Err(e);
    }
    if let Err(e) = ap_arena.unmap_page_4k(layout.k_top_guard as u64) {
        return Err(e);
    }
    if let Err(e) = ap_arena.unmap_page_4k(layout.df_guard as u64) {
        return Err(e);
    }
    Ok(())
}

/// Construct an AP's same-VMA 4-level `W^X` `PageTableArena` with:
/// - Shared identity `R--` PE headers and shared identity `R-X` / `R--` non-writable PE sections;
/// - Private remapped `.data` / `.bss` / stack pages (`private_remaps`, strictly non-executable,
///   non-aliasing AP's own PML4/PT pool and disjoint from RO/exec PE sections & fixed VMAs);
/// - Fixed `R-- | NX` mappings for [`BOOT_SEED_BASE`] and [`CORE0_CTRL_READ_BASE`], optional
///   isolated `RW- | NX` dummy [`CORE0_CTRL_WRITE_BASE`] (strictly distinct from
///   `core0_ctrl_read_pa`), `RW- | UC | NX` [`MMIO_LAPIC_BASE`], and optional per-core
///   [`MMIO_NOTIFY_BASE`] / [`MMIO_ISR_BASE`];
/// - Guaranteed unmapped `0x0`, 3 stack guards (`k_guard`, `k_top_guard`, `df_guard`),
///   BSP's `ARENA` (`bsp_arena_va..`), and boot `MMAP_BUF` (`mmap_buf_va..`).
pub fn build_ap_page_tables(
    ap_arena: &mut PageTableArena,
    ap_pml4_pa: u64,
    ap_pool_pa: u64,
    max_phys_bits: u8,
    layout: &KernelMemoryLayout,
    sections: &[PeSectionSpec],
    private_remaps: &[ApRemapEntry],
    fixed: &ApFixedMappings,
) -> (res: Result<BuildSummary, MmuError>)
    ensures
        match res {
            Ok(_) => {
                &&& final(ap_arena).wf()
                &&& final(ap_arena).pml4_base == ap_pml4_pa
                &&& final(ap_arena).pool_base == ap_pool_pa
                &&& final(ap_arena).max_phys_bits == max_phys_bits
                &&& forall|va: u64|
                    match #[trigger] spec_translate_4level_arena(final(ap_arena), va) {
                        Some(tr) => !(tr.writable && tr.executable) && !tr.user && !tr.is_huge,
                        None => true,
                    }
                &&& forall|off: u64| off < 4096 ==>
                    #[trigger] spec_translate_4level_arena(final(ap_arena), off) == None::<Translation>
                &&& forall|off: u64| off < 4096 ==>
                    #[trigger] spec_translate_4level_arena(
                        final(ap_arena),
                        ((layout.k_guard as u64) + off) as u64,
                    ) == None::<Translation>
                &&& forall|off: u64| off < 4096 ==>
                    #[trigger] spec_translate_4level_arena(
                        final(ap_arena),
                        ((layout.k_top_guard as u64) + off) as u64,
                    ) == None::<Translation>
                &&& forall|off: u64| off < 4096 ==>
                    #[trigger] spec_translate_4level_arena(
                        final(ap_arena),
                        ((layout.df_guard as u64) + off) as u64,
                    ) == None::<Translation>
                &&& forall|va: u64|
                    fixed.bsp_arena_va <= va
                        && (va as int) < (fixed.bsp_arena_va as int) + (fixed.bsp_arena_pages as int) * 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(ap_arena), va) == None::<Translation>
                &&& forall|va: u64|
                    fixed.mmap_buf_va <= va
                        && (va as int) < (fixed.mmap_buf_va as int) + (fixed.mmap_buf_pages as int) * 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(ap_arena), va) == None::<Translation>
                &&& spec_translate_4level_arena(final(ap_arena), layout.code_anchor as u64) == Some(Translation {
                    phys: layout.code_anchor as u64,
                    writable: false,
                    executable: true,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                })
                &&& spec_translate_4level_arena(final(ap_arena), BOOT_SEED_BASE as u64) == Some(Translation {
                    phys: fixed.boot_seed_pa,
                    writable: false,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                })
                &&& spec_translate_4level_arena(final(ap_arena), CORE0_CTRL_READ_BASE as u64) == Some(Translation {
                    phys: fixed.core0_ctrl_read_pa,
                    writable: false,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                })
                &&& spec_translate_4level_arena(final(ap_arena), MMIO_LAPIC_BASE as u64) == Some(Translation {
                    phys: fixed.lapic_pa,
                    writable: true,
                    executable: false,
                    user: false,
                    pwt: true,
                    pcd: true,
                    global: false,
                    is_huge: false,
                })
                &&& (fixed.buddy_tx_slab_pa != 0 ==> {
                    &&& forall|va: u64|
                        (BUDDY_TX_PUB_VMA as u64) <= va
                            && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) ==>
                            #[trigger] spec_translate_4level_arena(final(ap_arena), va) == Some(Translation {
                                phys: ((fixed.buddy_tx_slab_pa as int) + (va as int) - (BUDDY_TX_PUB_VMA as int)) as u64,
                                writable: true,
                                executable: false,
                                user: false,
                                pwt: false,
                                pcd: false,
                                global: false,
                                is_huge: false,
                            })
                    &&& forall|va: u64|
                        (BUDDY_GUARD_VMA as u64) <= va && va < (BUDDY_RX_PUB_VMA as u64) ==>
                            #[trigger] spec_translate_4level_arena(final(ap_arena), va) == None::<Translation>
                    &&& forall|va: u64|
                        (BUDDY_RX_PUB_VMA as u64) <= va
                            && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) ==>
                            #[trigger] spec_translate_4level_arena(final(ap_arena), va) == Some(Translation {
                                phys: ((fixed.buddy_rx_slab_pa as int) + (va as int) - (BUDDY_RX_PUB_VMA as int)) as u64,
                                writable: false,
                                executable: false,
                                user: false,
                                pwt: false,
                                pcd: false,
                                global: false,
                                is_huge: false,
                            })
                })
            },
            Err(_) => true,
        },
{
    if let Err(e) = ap_arena.init(ap_pml4_pa, ap_pool_pa, max_phys_bits) {
        return Err(e);
    }
    if sections.len() == 0 || sections.len() > MAX_PE_SECTIONS {
        return Err(MmuError::InvalidPeLayout);
    }
    if layout.image_base < PAGE_SIZE || (layout.image_base & (PAGE_SIZE - 1)) != 0 || layout.headers_len == 0 {
        return Err(MmuError::InvalidPeLayout);
    }
    if layout.k_guard == 0 || (layout.k_guard & (PAGE_SIZE - 1)) != 0
        || layout.k_top_guard == 0 || (layout.k_top_guard & (PAGE_SIZE - 1)) != 0
        || layout.df_guard == 0 || (layout.df_guard & (PAGE_SIZE - 1)) != 0
        || (layout.k_guard as u64) > CANONICAL_LOWER_LIMIT - 4096u64
        || (layout.k_top_guard as u64) > CANONICAL_LOWER_LIMIT - 4096u64
        || (layout.df_guard as u64) > CANONICAL_LOWER_LIMIT - 4096u64
    {
        return Err(MmuError::OverlapsGuardPage);
    }
    if is_fixed_smp_vma(layout.k_guard as u64)
        || is_fixed_smp_vma(layout.k_top_guard as u64)
        || is_fixed_smp_vma(layout.df_guard as u64)
    {
        return Err(MmuError::OverlapsGuardPage);
    }
    if fixed.boot_seed_pa == 0 || fixed.core0_ctrl_read_pa == 0 || fixed.lapic_pa == 0 {
        return Err(MmuError::OverlapsNullPage);
    }
    if fixed.core0_ctrl_write_dummy_pa != 0
        && fixed.core0_ctrl_write_dummy_pa == fixed.core0_ctrl_read_pa
    {
        return Err(MmuError::OverlapsUnexpectedMapping);
    }

    // 1. Map PE headers (`R--`) and non-writable PE sections (`R-X` / `R--`).
    let mut mapped_starts: [usize; MAX_AP_MAPPED_RANGES] = [0usize; MAX_AP_MAPPED_RANGES];
    let mut mapped_ends: [usize; MAX_AP_MAPPED_RANGES] = [0usize; MAX_AP_MAPPED_RANGES];
    let mut mapped_is_ro: [bool; MAX_AP_MAPPED_RANGES] = [false; MAX_AP_MAPPED_RANGES];
    let (mapped_count, img_end, rx_pages, base_ro_pages) = match ap_map_ro_pe_sections(
        ap_arena,
        layout,
        sections,
        &mut mapped_starts,
        &mut mapped_ends,
        &mut mapped_is_ro,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    // Ensure the PE image does not overlap any fixed SMP VMA (including buddy slabs & guard).
    if (MMIO_NOTIFY_BASE >= layout.image_base && MMIO_NOTIFY_BASE < img_end)
        || (MMIO_NOTIFY_BASE + PAGE_SIZE >= layout.image_base && MMIO_NOTIFY_BASE + PAGE_SIZE < img_end)
        || (MMIO_ISR_BASE >= layout.image_base && MMIO_ISR_BASE < img_end)
        || (MMIO_LAPIC_BASE >= layout.image_base && MMIO_LAPIC_BASE < img_end)
        || (BOOT_SEED_BASE >= layout.image_base && BOOT_SEED_BASE < img_end)
        || (CORE0_CTRL_READ_BASE >= layout.image_base && CORE0_CTRL_READ_BASE < img_end)
        || (CORE0_CTRL_WRITE_BASE >= layout.image_base && CORE0_CTRL_WRITE_BASE < img_end)
        || (BUDDY_TX_PUB_VMA < img_end && BUDDY_RX_PUB_VMA + BUDDY_SLAB_BYTES > layout.image_base)
    {
        return Err(MmuError::OverlapsKernelImage);
    }

    // 2. Apply private `.data`/`.bss`/stack remaps.
    let (extra_ro, rw_pages) = match ap_apply_private_remaps(
        ap_arena,
        private_remaps,
        &mapped_starts,
        &mapped_ends,
        &mapped_is_ro,
        mapped_count,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let Some(ro_pages) = base_ro_pages.checked_add(extra_ro) else {
        return Err(MmuError::AddressOverflow);
    };

    // 3. Map fixed SMP VMAs (`BOOT_SEED_BASE`, `CORE0_CTRL_READ_BASE`, optional
    //    `CORE0_CTRL_WRITE_BASE`, optional `MMIO_NOTIFY_BASE` / `MMIO_ISR_BASE`,
    //    `MMIO_LAPIC_BASE`, and optional Stage 2 Buddy TX/RX slabs).
    if let Err(e) = ap_map_fixed_vmas(ap_arena, fixed) {
        return Err(e);
    }
    if fixed.buddy_tx_slab_pa != 0 || fixed.buddy_rx_slab_pa != 0 {
        if let Err(e) = map_buddy_slabs_checked(
            ap_arena,
            fixed.buddy_tx_slab_pa,
            fixed.buddy_rx_slab_pa,
            layout.image_base,
            img_end,
        ) {
            return Err(e);
        }
    }

    // 4. Guarantee unmapped: BSP `ARENA`, `MMAP_BUF`, null page `0x0`, and 3 stack guards.
    if let Err(e) = ap_unmap_guards_and_boot_ranges(ap_arena, layout, fixed) {
        return Err(e);
    }

    // 5. Post-build self-verification across critical mappings and guards.
    proof {
        assert((0u64 & 0xfffu64) == 0u64) by (bit_vector);
    }
    if !ap_verify_unmapped_range(ap_arena, 0u64, 1)
        || !ap_verify_unmapped_range(ap_arena, layout.k_guard as u64, 1)
        || !ap_verify_unmapped_range(ap_arena, layout.k_top_guard as u64, 1)
        || !ap_verify_unmapped_range(ap_arena, layout.df_guard as u64, 1)
        || !ap_verify_unmapped_range(ap_arena, fixed.bsp_arena_va, fixed.bsp_arena_pages)
        || !ap_verify_unmapped_range(ap_arena, fixed.mmap_buf_va, fixed.mmap_buf_pages)
    {
        return Err(MmuError::VerificationFailed);
    }

    let Some(code_tr) = ap_arena.lookup_effective(layout.code_anchor as u64) else {
        return Err(MmuError::VerificationFailed);
    };
    if code_tr.phys != layout.code_anchor as u64
        || code_tr.writable
        || !code_tr.executable
        || code_tr.user
        || code_tr.pwt
        || code_tr.pcd
        || code_tr.global
        || code_tr.is_huge
    {
        return Err(MmuError::VerificationFailed);
    }
    let Some(home_tr) = ap_arena.lookup_effective(layout.k_home_page as u64) else {
        return Err(MmuError::VerificationFailed);
    };
    if !home_tr.writable || home_tr.executable || home_tr.user || home_tr.pwt || home_tr.pcd || home_tr.global || home_tr.is_huge {
        return Err(MmuError::VerificationFailed);
    }
    if !verify_ap_rw_nx_pages(ap_arena, layout.k_stack_usable_start, layout.k_stack_usable_pages) {
        return Err(MmuError::VerificationFailed);
    }
    if !verify_ap_rw_nx_pages(ap_arena, layout.df_stack_usable_start, layout.df_stack_usable_pages) {
        return Err(MmuError::VerificationFailed);
    }
    if layout.content_len > 0 && !ap_arena.verify_identity_ro_nx_range(layout.content_start, layout.content_len) {
        return Err(MmuError::VerificationFailed);
    }
    let Some(seed_tr) = ap_arena.lookup_effective(BOOT_SEED_BASE as u64) else {
        return Err(MmuError::VerificationFailed);
    };
    if seed_tr.phys != fixed.boot_seed_pa
        || seed_tr.writable
        || seed_tr.executable
        || seed_tr.user
        || seed_tr.pwt
        || seed_tr.pcd
        || seed_tr.global
        || seed_tr.is_huge
    {
        return Err(MmuError::VerificationFailed);
    }
    let Some(ctrl_tr) = ap_arena.lookup_effective(CORE0_CTRL_READ_BASE as u64) else {
        return Err(MmuError::VerificationFailed);
    };
    if ctrl_tr.phys != fixed.core0_ctrl_read_pa
        || ctrl_tr.writable
        || ctrl_tr.executable
        || ctrl_tr.user
        || ctrl_tr.pwt
        || ctrl_tr.pcd
        || ctrl_tr.global
        || ctrl_tr.is_huge
    {
        return Err(MmuError::VerificationFailed);
    }
    let Some(lapic_tr) = ap_arena.lookup_effective(MMIO_LAPIC_BASE as u64) else {
        return Err(MmuError::VerificationFailed);
    };
    if lapic_tr.phys != fixed.lapic_pa
        || !lapic_tr.writable
        || lapic_tr.executable
        || lapic_tr.user
        || !lapic_tr.pwt
        || !lapic_tr.pcd
        || lapic_tr.global
        || lapic_tr.is_huge
    {
        return Err(MmuError::VerificationFailed);
    }
    if fixed.buddy_tx_slab_pa != 0 {
        proof {
            assert((BUDDY_TX_PUB_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
            assert((BUDDY_GUARD_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
            assert((BUDDY_RX_PUB_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
        }
        if !verify_vma_range_maps_to_phys(
            ap_arena,
            BUDDY_TX_PUB_VMA as u64,
            fixed.buddy_tx_slab_pa,
            BUDDY_SLAB_PAGES,
            true,
        ) || !ap_verify_unmapped_range(ap_arena, BUDDY_GUARD_VMA as u64, BUDDY_GUARD_PAGES)
            || !verify_vma_range_maps_to_phys(
                ap_arena,
                BUDDY_RX_PUB_VMA as u64,
                fixed.buddy_rx_slab_pa,
                BUDDY_SLAB_PAGES,
                false,
            )
        {
            return Err(MmuError::VerificationFailed);
        }
    }

    proof {
        ap_arena.lemma_global_policy();
    }

    Ok(BuildSummary {
        image_start: layout.image_base,
        image_end: img_end,
        rx_pages,
        ro_pages,
        rw_pages,
        pool_used: ap_arena.pool_used,
    })
}

// ============================================================================
// Executable Post-Build Isolation Checker: `verify_smp_arenas_isolated_exec`
// ============================================================================

fn pa_in_phys_ranges_exec(ranges: &[PhysRange], pa: u64) -> (hit: bool)
    requires
        (pa & 0xfffu64) == 0,
        forall|i: int| 0 <= i < ranges@.len() ==> spec_phys_range_valid(#[trigger] ranges@[i]),
    ensures
        hit == spec_phys_ranges_to_set(ranges@).contains(pa),
{
    let mut i: usize = 0;
    while i < ranges.len()
        invariant
            (pa & 0xfffu64) == 0,
            0 <= i <= ranges@.len(),
            forall|k: int| 0 <= k < ranges@.len() ==> spec_phys_range_valid(#[trigger] ranges@[k]),
            forall|k: int| 0 <= k < i as int ==> !spec_pa_in_phys_range(#[trigger] ranges@[k], pa),
        decreases ranges@.len() - i,
    {
        let r = ranges[i];
        let end = (r.start_phys as u128) + (r.num_pages as u128) * 4096u128;
        if r.start_phys <= pa && (pa as u128) < end {
            proof {
                lemma_phys_in_range_iff(r, pa);
                assert(spec_pa_in_phys_range(ranges@[i as int], pa));
            }
            return true;
        }
        proof {
            lemma_phys_in_range_iff(r, pa);
            assert(!spec_pa_in_phys_range(ranges@[i as int], pa));
        }
        i += 1;
    }
    false
}

fn check_pa_single_writer_exec(
    sw_ranges: &[SingleWriterRange],
    c: usize,
    pa: u64,
    w: bool,
    x: bool,
) -> (res: (bool, bool))
    requires
        (pa & 0xfffu64) == 0,
        forall|i: int| 0 <= i < sw_ranges@.len() ==>
            (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                    <= (u64::MAX as int) + 1,
    ensures
        res.1 == (exists|k: int|
            0 <= k < spec_sw_ranges_to_seq(sw_ranges@).len()
                && (#[trigger] spec_sw_ranges_to_seq(sw_ranges@)[k]).1 == pa),
        res.0 ==> (forall|k: int|
            0 <= k < spec_sw_ranges_to_seq(sw_ranges@).len()
                && (#[trigger] spec_sw_ranges_to_seq(sw_ranges@)[k]).1 == pa ==> (
                !x && (w ==> (c as nat) == spec_sw_ranges_to_seq(sw_ranges@)[k].0)
            )),
{
    let mut found = false;
    let mut i: usize = 0;
    while i < sw_ranges.len()
        invariant
            (pa & 0xfffu64) == 0,
            0 <= i <= sw_ranges@.len(),
            forall|m: int| 0 <= m < sw_ranges@.len() ==>
                (#[trigger] sw_ranges@[m].start_phys & 0xfffu64) == 0
                    && (sw_ranges@[m].start_phys as int) + (sw_ranges@[m].num_pages as int) * 4096
                        <= (u64::MAX as int) + 1,
            found == (exists|m: int|
                0 <= m < i as int
                    && spec_sw_range_contains(#[trigger] sw_ranges@[m], sw_ranges@[m].owner_core as nat, pa)),
            forall|m: int|
                0 <= m < i as int
                    && spec_sw_range_contains(#[trigger] sw_ranges@[m], sw_ranges@[m].owner_core as nat, pa) ==> (
                    !x && (w ==> c == sw_ranges@[m].owner_core)
                ),
        decreases sw_ranges@.len() - i,
    {
        let r = sw_ranges[i];
        let end = (r.start_phys as u128) + (r.num_pages as u128) * 4096u128;
        if r.start_phys <= pa && (pa as u128) < end {
            if x || (w && c != r.owner_core) {
                proof {
                    assert(spec_sw_range_contains(sw_ranges@[i as int], r.owner_core as nat, pa));
                    lemma_sw_ranges_to_seq_mem(sw_ranges@, r.owner_core as nat, pa);
                }
                return (false, true);
            }
            proof {
                assert(spec_sw_range_contains(sw_ranges@[i as int], r.owner_core as nat, pa));
            }
            found = true;
        }
        i += 1;
    }
    proof {
        if found {
            let m = choose|m: int|
                0 <= m < sw_ranges@.len()
                    && spec_sw_range_contains(#[trigger] sw_ranges@[m], sw_ranges@[m].owner_core as nat, pa);
            lemma_sw_ranges_to_seq_mem(sw_ranges@, sw_ranges@[m].owner_core as nat, pa);
        }
        assert forall|k: int|
            0 <= k < spec_sw_ranges_to_seq(sw_ranges@).len()
                && (#[trigger] spec_sw_ranges_to_seq(sw_ranges@)[k]).1 == pa implies (
                found && !x && (w ==> (c as nat) == spec_sw_ranges_to_seq(sw_ranges@)[k].0)
            ) by {
            lemma_sw_ranges_to_seq_elem(sw_ranges@, k);
            let m = choose|m: int|
                0 <= m < sw_ranges@.len()
                    && spec_sw_range_contains(
                        #[trigger] sw_ranges@[m],
                        spec_sw_ranges_to_seq(sw_ranges@)[k].0,
                        pa,
                    );
            assert(spec_sw_range_contains(sw_ranges@[m], sw_ranges@[m].owner_core as nat, pa));
        }
    }
    (true, found)
}

fn is_any_arena_pt_frame_exec(arenas: &[&PageTableArena], pa: u64) -> (hit: bool)
    requires
        (pa & 0xfffu64) == 0,
        forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
    ensures
        hit == spec_is_any_arena_pt_frame(arenas@, pa),
{
    let mut k: usize = 0;
    while k < arenas.len()
        invariant
            (pa & 0xfffu64) == 0,
            0 <= k <= arenas@.len(),
            forall|j: int| 0 <= j < arenas@.len() ==> (#[trigger] arenas@[j]).wf(),
            forall|j: int| 0 <= j < k as int ==> !spec_is_arena_pt_frame(#[trigger] arenas@[j], pa),
        decreases arenas@.len() - k,
    {
        let a = arenas[k];
        let pool_end = (a.pool_base as u128) + (PT_POOL_PAGES as u128) * 4096u128;
        if pa == a.pml4_base || (a.pool_base <= pa && (pa as u128) < pool_end) {
            proof {
                assert(spec_is_arena_pt_frame(arenas@[k as int], pa));
            }
            return true;
        }
        k += 1;
    }
    false
}

fn check_sw_owners_consistent_exec(
    sw_ranges: &[SingleWriterRange],
    num_cores: usize,
) -> (ok: bool)
    ensures
        ok ==> (
            (forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], num_cores as int))
            && (forall|k1: int, k2: int|
                0 <= k1 < spec_sw_ranges_to_seq(sw_ranges@).len()
                    && 0 <= k2 < spec_sw_ranges_to_seq(sw_ranges@).len()
                    && (#[trigger] spec_sw_ranges_to_seq(sw_ranges@)[k1]).1
                        == (#[trigger] spec_sw_ranges_to_seq(sw_ranges@)[k2]).1 ==>
                    spec_sw_ranges_to_seq(sw_ranges@)[k1].0 == spec_sw_ranges_to_seq(sw_ranges@)[k2].0)
        ),
{
    let mut i: usize = 0;
    while i < sw_ranges.len()
        invariant
            0 <= i <= sw_ranges@.len(),
            forall|m: int| 0 <= m < i as int ==> spec_sw_range_valid(#[trigger] sw_ranges@[m], num_cores as int),
        decreases sw_ranges@.len() - i,
    {
        let r = sw_ranges[i];
        if r.owner_core >= num_cores || (r.start_phys & 0xfffu64) != 0 {
            return false;
        }
        let end = (r.start_phys as u128) + (r.num_pages as u128) * 4096u128;
        if end > (u64::MAX as u128) + 1u128 {
            return false;
        }
        i += 1;
    }

    let mut a: usize = 0;
    while a < sw_ranges.len()
        invariant
            0 <= a <= sw_ranges@.len(),
            forall|m: int| 0 <= m < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[m], num_cores as int),
            forall|m1: int, m2: int|
                0 <= m1 < a as int
                    && 0 <= m2 < sw_ranges@.len()
                    && (#[trigger] sw_ranges@[m1]).owner_core != (#[trigger] sw_ranges@[m2]).owner_core ==> (
                    (sw_ranges@[m1].start_phys as int) + (sw_ranges@[m1].num_pages as int) * 4096
                        <= sw_ranges@[m2].start_phys as int
                    || (sw_ranges@[m2].start_phys as int) + (sw_ranges@[m2].num_pages as int) * 4096
                        <= sw_ranges@[m1].start_phys as int
                ),
        decreases sw_ranges@.len() - a,
    {
        let ra = sw_ranges[a];
        let ea = (ra.start_phys as u128) + (ra.num_pages as u128) * 4096u128;
        let mut b: usize = 0;
        while b < sw_ranges.len()
            invariant
                0 <= a < sw_ranges@.len(),
                0 <= b <= sw_ranges@.len(),
                ra == sw_ranges@[a as int],
                ea as int == (ra.start_phys as int) + (ra.num_pages as int) * 4096,
                forall|m: int| 0 <= m < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[m], num_cores as int),
                forall|m1: int, m2: int|
                    0 <= m1 < a as int
                        && 0 <= m2 < sw_ranges@.len()
                        && (#[trigger] sw_ranges@[m1]).owner_core != (#[trigger] sw_ranges@[m2]).owner_core ==> (
                        (sw_ranges@[m1].start_phys as int) + (sw_ranges@[m1].num_pages as int) * 4096
                            <= sw_ranges@[m2].start_phys as int
                        || (sw_ranges@[m2].start_phys as int) + (sw_ranges@[m2].num_pages as int) * 4096
                            <= sw_ranges@[m1].start_phys as int
                    ),
                forall|m2: int|
                    0 <= m2 < b as int
                        && ra.owner_core != (#[trigger] sw_ranges@[m2]).owner_core ==> (
                        ea as int <= sw_ranges@[m2].start_phys as int
                        || (sw_ranges@[m2].start_phys as int) + (sw_ranges@[m2].num_pages as int) * 4096
                            <= ra.start_phys as int
                    ),
            decreases sw_ranges@.len() - b,
        {
            let rb = sw_ranges[b];
            if ra.owner_core != rb.owner_core {
                let eb = (rb.start_phys as u128) + (rb.num_pages as u128) * 4096u128;
                if !(ea <= rb.start_phys as u128 || eb <= ra.start_phys as u128) {
                    return false;
                }
            }
            b += 1;
        }
        a += 1;
    }

    proof {
        let s = spec_sw_ranges_to_seq(sw_ranges@);
        assert forall|k1: int, k2: int|
            0 <= k1 < s.len()
                && 0 <= k2 < s.len()
                && (#[trigger] s[k1]).1 == (#[trigger] s[k2]).1 implies
                s[k1].0 == s[k2].0 by {
            lemma_sw_ranges_to_seq_elem(sw_ranges@, k1);
            lemma_sw_ranges_to_seq_elem(sw_ranges@, k2);
            let i1 = choose|i: int|
                0 <= i < sw_ranges@.len()
                    && spec_sw_range_contains(#[trigger] sw_ranges@[i], s[k1].0, s[k1].1);
            let i2 = choose|i: int|
                0 <= i < sw_ranges@.len()
                    && spec_sw_range_contains(#[trigger] sw_ranges@[i], s[k2].0, s[k2].1);
            if sw_ranges@[i1].owner_core != sw_ranges@[i2].owner_core {
                assert(false);
            }
        }
    }
    true
}

fn check_core_pt_leaves(
    arenas: &[&PageTableArena],
    c: usize,
    pt_idx: usize,
    shared_ro_ranges: &[PhysRange],
    sw_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
    bounds: &mut PrivBounds,
) -> (ok: bool)
    requires
        0 <= c < arenas@.len(),
        forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
        pt_idx < arenas@[c as int].pool_used,
        arenas@[c as int].meta@[pt_idx as int].level == NodeLevel::Pt,
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], arenas@.len() as int),
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
    ensures
        old(bounds).has_priv ==> (
            final(bounds).has_priv
            && final(bounds).min_pa <= old(bounds).min_pa
            && old(bounds).max_pa <= final(bounds).max_pa
        ),
        ok ==> {
            let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
            let s_sw = spec_sw_ranges_to_seq(sw_ranges@);
            let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
            &&& spec_pt_ad_preset(arenas@[c as int], pt_idx as int)
            &&& forall|i1: int|
                0 <= i1 < PT_ENTRIES
                    && (#[trigger] arenas@[c as int].pool@[pt_idx as int].entries@[i1] & PTE_PRESENT) != 0 ==> {
                    let pte = arenas@[c as int].pool@[pt_idx as int].entries@[i1];
                    let pa = pte & PAGE_MASK;
                    &&& spec_leaf_isolated_for_core(arenas@, c as int, s_ro, s_sw, s_mmio, pte)
                    &&& (spec_is_private_frame(s_ro, s_sw, s_mmio, pa) ==> (
                        final(bounds).has_priv
                        && final(bounds).min_pa <= pa
                        && pa <= final(bounds).max_pa
                    ))
                }
        },
{
    let arena = arenas[c];
    let mut i1: usize = 0;
    while i1 < PT_ENTRIES
        invariant
            0 <= c < arenas@.len(),
            arena == arenas@[c as int],
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            pt_idx < arena.pool_used,
            arena.meta@[pt_idx as int].level == NodeLevel::Pt,
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], arenas@.len() as int),
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            0 <= i1 <= PT_ENTRIES,
            old(bounds).has_priv ==> (
                bounds.has_priv && bounds.min_pa <= old(bounds).min_pa && old(bounds).max_pa <= bounds.max_pa
            ),
            forall|j1: int|
                0 <= j1 < i1 as int
                    && (#[trigger] arena.pool@[pt_idx as int].entries@[j1] & PTE_PRESENT) != 0 ==> {
                    let pte = arena.pool@[pt_idx as int].entries@[j1];
                    let pa = pte & PAGE_MASK;
                    let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
                    let s_sw = spec_sw_ranges_to_seq(sw_ranges@);
                    let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
                    &&& (pte & PTE_ACCESSED) != 0
                    &&& ((pte & PTE_WRITABLE) != 0 ==> (pte & PTE_DIRTY) != 0)
                    &&& spec_leaf_isolated_for_core(arenas@, c as int, s_ro, s_sw, s_mmio, pte)
                    &&& (spec_is_private_frame(s_ro, s_sw, s_mmio, pa) ==> (
                        bounds.has_priv && bounds.min_pa <= pa && pa <= bounds.max_pa
                    ))
                },
        decreases PT_ENTRIES - i1,
    {
        let pte = arena.pool[pt_idx].entries[i1];
        if (pte & PTE_PRESENT) != 0 {
            let pa = pte & PAGE_MASK;
            let w = (pte & PTE_WRITABLE) != 0;
            let x = (pte & PTE_NX) == 0;
            let pwt = (pte & PTE_PWT) != 0;
            let pcd = (pte & PTE_PCD) != 0;
            proof { lemma_pte_mask_aligned(pte); }

            // (I-1) A/D pre-set
            if (pte & PTE_ACCESSED) == 0 || (w && (pte & PTE_DIRTY) == 0) {
                return false;
            }
            // (I-2) Global PT self-immutability
            if w && is_any_arena_pt_frame_exec(arenas, pa) {
                return false;
            }
            // (I-3) Shared-RO never writable
            let in_ro = pa_in_phys_ranges_exec(shared_ro_ranges, pa);
            if in_ro && w {
                return false;
            }
            // (I-4) Single-writer exclusive write & !executable
            let (sw_ok, in_sw) = check_pa_single_writer_exec(sw_ranges, c, pa, w, x);
            if !sw_ok {
                return false;
            }
            // MMIO UC + !executable
            let in_mmio = pa_in_phys_ranges_exec(mmio_ranges, pa);
            if in_mmio && !(pwt && pcd && !x) {
                return false;
            }
            // Track private frame bounds for (I-5)
            if !in_ro && !in_sw && !in_mmio {
                if !bounds.has_priv {
                    bounds.has_priv = true;
                    bounds.min_pa = pa;
                    bounds.max_pa = pa;
                } else {
                    if pa < bounds.min_pa {
                        bounds.min_pa = pa;
                    }
                    if pa > bounds.max_pa {
                        bounds.max_pa = pa;
                    }
                }
            }
        }
        i1 += 1;
    }
    true
}

fn check_core_pd_leaves(
    arenas: &[&PageTableArena],
    c: usize,
    pd_idx: usize,
    shared_ro_ranges: &[PhysRange],
    sw_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
    bounds: &mut PrivBounds,
) -> (ok: bool)
    requires
        0 <= c < arenas@.len(),
        forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
        pd_idx < arenas@[c as int].pool_used,
        arenas@[c as int].meta@[pd_idx as int].level == NodeLevel::Pd,
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], arenas@.len() as int),
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
    ensures
        old(bounds).has_priv ==> (
            final(bounds).has_priv
            && final(bounds).min_pa <= old(bounds).min_pa
            && old(bounds).max_pa <= final(bounds).max_pa
        ),
        ok ==> {
            let arena = arenas@[c as int];
            let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
            let s_sw = spec_sw_ranges_to_seq(sw_ranges@);
            let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
            &&& spec_pd_ad_preset(arena, pd_idx as int)
            &&& forall|i2: int, i1: int|
                match #[trigger] spec_pd_leaf(arena, pd_idx as int, i2, i1) {
                    Some(pte) => {
                        let pa = pte & PAGE_MASK;
                        &&& spec_leaf_isolated_for_core(arenas@, c as int, s_ro, s_sw, s_mmio, pte)
                        &&& (spec_is_private_frame(s_ro, s_sw, s_mmio, pa) ==> (
                            final(bounds).has_priv
                            && final(bounds).min_pa <= pa
                            && pa <= final(bounds).max_pa
                        ))
                    },
                    None => true,
                }
        },
{
    let arena = arenas[c];
    let mut i2: usize = 0;
    while i2 < PT_ENTRIES
        invariant
            0 <= c < arenas@.len(),
            arena == arenas@[c as int],
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            pd_idx < arena.pool_used,
            arena.meta@[pd_idx as int].level == NodeLevel::Pd,
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], arenas@.len() as int),
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            0 <= i2 <= PT_ENTRIES,
            old(bounds).has_priv ==> (
                bounds.has_priv && bounds.min_pa <= old(bounds).min_pa && old(bounds).max_pa <= bounds.max_pa
            ),
            forall|j2: int| 0 <= j2 < i2 as int
                && (#[trigger] arena.pool@[pd_idx as int].entries@[j2] & PTE_PRESENT) != 0 ==> {
                let e2 = arena.pool@[pd_idx as int].entries@[j2];
                let pt_idx = spec_phys_to_idx(arena.pool_base, e2 & PAGE_MASK);
                (e2 & PTE_ACCESSED) != 0
                    && (0 <= pt_idx < arena.pool_used as int ==> spec_pt_ad_preset(arena, pt_idx))
            },
            forall|j2: int, i1: int|
                0 <= j2 < i2 as int ==>
                match #[trigger] spec_pd_leaf(arena, pd_idx as int, j2, i1) {
                    Some(pte) => {
                        let pa = pte & PAGE_MASK;
                        let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
                        let s_sw = spec_sw_ranges_to_seq(sw_ranges@);
                        let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
                        &&& spec_leaf_isolated_for_core(arenas@, c as int, s_ro, s_sw, s_mmio, pte)
                        &&& (spec_is_private_frame(s_ro, s_sw, s_mmio, pa) ==> (
                            bounds.has_priv && bounds.min_pa <= pa && pa <= bounds.max_pa
                        ))
                    },
                    None => true,
                },
        decreases PT_ENTRIES - i2,
    {
        let e2 = arena.pool[pd_idx].entries[i2];
        if (e2 & PTE_PRESENT) != 0 {
            if (e2 & PTE_ACCESSED) == 0 {
                return false;
            }
            let pt_idx = arena.resolve_pd_child(pd_idx, i2);
            if !check_core_pt_leaves(arenas, c, pt_idx, shared_ro_ranges, sw_ranges, mmio_ranges, bounds) {
                return false;
            }
        }
        i2 += 1;
    }
    true
}

fn check_core_pdpt_leaves(
    arenas: &[&PageTableArena],
    c: usize,
    pdpt_idx: usize,
    shared_ro_ranges: &[PhysRange],
    sw_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
    bounds: &mut PrivBounds,
) -> (ok: bool)
    requires
        0 <= c < arenas@.len(),
        forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
        pdpt_idx < arenas@[c as int].pool_used,
        arenas@[c as int].meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], arenas@.len() as int),
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
    ensures
        old(bounds).has_priv ==> (
            final(bounds).has_priv
            && final(bounds).min_pa <= old(bounds).min_pa
            && old(bounds).max_pa <= final(bounds).max_pa
        ),
        ok ==> {
            let arena = arenas@[c as int];
            let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
            let s_sw = spec_sw_ranges_to_seq(sw_ranges@);
            let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
            &&& spec_pdpt_ad_preset(arena, pdpt_idx as int)
            &&& forall|i3: int, i2: int, i1: int|
                match #[trigger] spec_pdpt_leaf(arena, pdpt_idx as int, i3, i2, i1) {
                    Some(pte) => {
                        let pa = pte & PAGE_MASK;
                        &&& spec_leaf_isolated_for_core(arenas@, c as int, s_ro, s_sw, s_mmio, pte)
                        &&& (spec_is_private_frame(s_ro, s_sw, s_mmio, pa) ==> (
                            final(bounds).has_priv
                            && final(bounds).min_pa <= pa
                            && pa <= final(bounds).max_pa
                        ))
                    },
                    None => true,
                }
        },
{
    let arena = arenas[c];
    let mut i3: usize = 0;
    while i3 < PT_ENTRIES
        invariant
            0 <= c < arenas@.len(),
            arena == arenas@[c as int],
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            pdpt_idx < arena.pool_used,
            arena.meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], arenas@.len() as int),
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            0 <= i3 <= PT_ENTRIES,
            old(bounds).has_priv ==> (
                bounds.has_priv && bounds.min_pa <= old(bounds).min_pa && old(bounds).max_pa <= bounds.max_pa
            ),
            forall|j3: int| 0 <= j3 < i3 as int
                && (#[trigger] arena.pool@[pdpt_idx as int].entries@[j3] & PTE_PRESENT) != 0 ==> {
                let e3 = arena.pool@[pdpt_idx as int].entries@[j3];
                let pd_idx = spec_phys_to_idx(arena.pool_base, e3 & PAGE_MASK);
                (e3 & PTE_ACCESSED) != 0
                    && (0 <= pd_idx < arena.pool_used as int ==> spec_pd_ad_preset(arena, pd_idx))
            },
            forall|j3: int, i2: int, i1: int|
                0 <= j3 < i3 as int ==>
                match #[trigger] spec_pdpt_leaf(arena, pdpt_idx as int, j3, i2, i1) {
                    Some(pte) => {
                        let pa = pte & PAGE_MASK;
                        let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
                        let s_sw = spec_sw_ranges_to_seq(sw_ranges@);
                        let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
                        &&& spec_leaf_isolated_for_core(arenas@, c as int, s_ro, s_sw, s_mmio, pte)
                        &&& (spec_is_private_frame(s_ro, s_sw, s_mmio, pa) ==> (
                            bounds.has_priv && bounds.min_pa <= pa && pa <= bounds.max_pa
                        ))
                    },
                    None => true,
                },
        decreases PT_ENTRIES - i3,
    {
        let e3 = arena.pool[pdpt_idx].entries[i3];
        if (e3 & PTE_PRESENT) != 0 {
            if (e3 & PTE_ACCESSED) == 0 {
                return false;
            }
            let pd_idx = arena.resolve_pdpt_child(pdpt_idx, i3);
            if !check_core_pd_leaves(arenas, c, pd_idx, shared_ro_ranges, sw_ranges, mmio_ranges, bounds) {
                return false;
            }
        }
        i3 += 1;
    }
    true
}

fn check_core_pml4_leaves(
    arenas: &[&PageTableArena],
    c: usize,
    shared_ro_ranges: &[PhysRange],
    sw_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
) -> (res: Option<PrivBounds>)
    requires
        0 <= c < arenas@.len(),
        forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], arenas@.len() as int),
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
    ensures
        match res {
            Some(bounds) => {
                let arena = arenas@[c as int];
                let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
                let s_sw = spec_sw_ranges_to_seq(sw_ranges@);
                let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
                &&& spec_arena_ad_preset(arena)
                &&& spec_priv_bounds_cover(arena, s_ro, s_sw, s_mmio, bounds)
                &&& forall|i4: int, i3: int, i2: int, i1: int|
                    match #[trigger] spec_leaf_entry_at(arena, i4, i3, i2, i1) {
                        Some(pte) => spec_leaf_isolated_for_core(arenas@, c as int, s_ro, s_sw, s_mmio, pte),
                        None => true,
                    }
            },
            None => true,
        },
{
    let arena = arenas[c];
    let mut bounds = PrivBounds { has_priv: false, min_pa: 0, max_pa: 0 };
    let mut i4: usize = 0;
    while i4 < 256
        invariant
            0 <= c < arenas@.len(),
            arena == arenas@[c as int],
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < sw_ranges@.len() ==> spec_sw_range_valid(#[trigger] sw_ranges@[i], arenas@.len() as int),
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            0 <= i4 <= 256,
            forall|j4: int| 0 <= j4 < i4 as int
                && (#[trigger] arena.pml4.entries@[j4] & PTE_PRESENT) != 0 ==> {
                let e4 = arena.pml4.entries@[j4];
                let pdpt_idx = spec_phys_to_idx(arena.pool_base, e4 & PAGE_MASK);
                (e4 & PTE_ACCESSED) != 0
                    && (0 <= pdpt_idx < arena.pool_used as int ==> spec_pdpt_ad_preset(arena, pdpt_idx))
            },
            forall|j4: int, i3: int, i2: int, i1: int|
                0 <= j4 < i4 as int ==>
                match #[trigger] spec_leaf_entry_at(arena, j4, i3, i2, i1) {
                    Some(pte) => {
                        let pa = pte & PAGE_MASK;
                        let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
                        let s_sw = spec_sw_ranges_to_seq(sw_ranges@);
                        let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
                        &&& spec_leaf_isolated_for_core(arenas@, c as int, s_ro, s_sw, s_mmio, pte)
                        &&& (spec_is_private_frame(s_ro, s_sw, s_mmio, pa) ==> (
                            bounds.has_priv && bounds.min_pa <= pa && pa <= bounds.max_pa
                        ))
                    },
                    None => true,
                },
        decreases 256 - i4,
    {
        let e4 = arena.pml4.entries[i4];
        if (e4 & PTE_PRESENT) != 0 {
            if (e4 & PTE_ACCESSED) == 0 {
                return None;
            }
            let pdpt_idx = arena.resolve_pml4_child(i4);
            if !check_core_pdpt_leaves(arenas, c, pdpt_idx, shared_ro_ranges, sw_ranges, mmio_ranges, &mut bounds) {
                return None;
            }
        }
        i4 += 1;
    }
    Some(bounds)
}

/// Slow-path helper (invoked only when two cores' private physical address bounding boxes
/// overlap): confirms that `arena` maps NO leaf PTE to physical frame `target_pa`.
fn arena_lacks_pa_pt(arena: &PageTableArena, pt_idx: usize, target_pa: u64) -> (ok: bool)
    requires
        arena.wf(),
        pt_idx < arena.pool_used,
        arena.meta@[pt_idx as int].level == NodeLevel::Pt,
    ensures
        ok ==> forall|i1: int|
            0 <= i1 < PT_ENTRIES
                && (#[trigger] arena.pool@[pt_idx as int].entries@[i1] & PTE_PRESENT) != 0 ==>
                (arena.pool@[pt_idx as int].entries@[i1] & PAGE_MASK) != target_pa,
{
    let mut i1: usize = 0;
    while i1 < PT_ENTRIES
        invariant
            arena.wf(),
            pt_idx < arena.pool_used,
            0 <= i1 <= PT_ENTRIES,
            forall|j1: int|
                0 <= j1 < i1 as int
                    && (#[trigger] arena.pool@[pt_idx as int].entries@[j1] & PTE_PRESENT) != 0 ==>
                    (arena.pool@[pt_idx as int].entries@[j1] & PAGE_MASK) != target_pa,
        decreases PT_ENTRIES - i1,
    {
        let pte = arena.pool[pt_idx].entries[i1];
        if (pte & PTE_PRESENT) != 0 && (pte & PAGE_MASK) == target_pa {
            return false;
        }
        i1 += 1;
    }
    true
}

fn arena_lacks_pa_pd(arena: &PageTableArena, pd_idx: usize, target_pa: u64) -> (ok: bool)
    requires
        arena.wf(),
        pd_idx < arena.pool_used,
        arena.meta@[pd_idx as int].level == NodeLevel::Pd,
    ensures
        ok ==> forall|i2: int, i1: int|
            match #[trigger] spec_pd_leaf(arena, pd_idx as int, i2, i1) {
                Some(pte) => (pte & PAGE_MASK) != target_pa,
                None => true,
            },
{
    let mut i2: usize = 0;
    while i2 < PT_ENTRIES
        invariant
            arena.wf(),
            pd_idx < arena.pool_used,
            arena.meta@[pd_idx as int].level == NodeLevel::Pd,
            0 <= i2 <= PT_ENTRIES,
            forall|j2: int, i1: int|
                0 <= j2 < i2 as int ==>
                match #[trigger] spec_pd_leaf(arena, pd_idx as int, j2, i1) {
                    Some(pte) => (pte & PAGE_MASK) != target_pa,
                    None => true,
                },
        decreases PT_ENTRIES - i2,
    {
        let e2 = arena.pool[pd_idx].entries[i2];
        if (e2 & PTE_PRESENT) != 0 {
            let pt_idx = arena.resolve_pd_child(pd_idx, i2);
            if !arena_lacks_pa_pt(arena, pt_idx, target_pa) {
                return false;
            }
        }
        i2 += 1;
    }
    true
}

fn arena_lacks_pa_pdpt(arena: &PageTableArena, pdpt_idx: usize, target_pa: u64) -> (ok: bool)
    requires
        arena.wf(),
        pdpt_idx < arena.pool_used,
        arena.meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
    ensures
        ok ==> forall|i3: int, i2: int, i1: int|
            match #[trigger] spec_pdpt_leaf(arena, pdpt_idx as int, i3, i2, i1) {
                Some(pte) => (pte & PAGE_MASK) != target_pa,
                None => true,
            },
{
    let mut i3: usize = 0;
    while i3 < PT_ENTRIES
        invariant
            arena.wf(),
            pdpt_idx < arena.pool_used,
            arena.meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
            0 <= i3 <= PT_ENTRIES,
            forall|j3: int, i2: int, i1: int|
                0 <= j3 < i3 as int ==>
                match #[trigger] spec_pdpt_leaf(arena, pdpt_idx as int, j3, i2, i1) {
                    Some(pte) => (pte & PAGE_MASK) != target_pa,
                    None => true,
                },
        decreases PT_ENTRIES - i3,
    {
        let e3 = arena.pool[pdpt_idx].entries[i3];
        if (e3 & PTE_PRESENT) != 0 {
            let pd_idx = arena.resolve_pdpt_child(pdpt_idx, i3);
            if !arena_lacks_pa_pd(arena, pd_idx, target_pa) {
                return false;
            }
        }
        i3 += 1;
    }
    true
}

fn arena_lacks_pa(arena: &PageTableArena, target_pa: u64) -> (ok: bool)
    requires
        arena.wf(),
    ensures
        ok ==> forall|i4: int, i3: int, i2: int, i1: int|
            match #[trigger] spec_leaf_entry_at(arena, i4, i3, i2, i1) {
                Some(pte) => (pte & PAGE_MASK) != target_pa,
                None => true,
            },
{
    let mut i4: usize = 0;
    while i4 < 256
        invariant
            arena.wf(),
            0 <= i4 <= 256,
            forall|j4: int, i3: int, i2: int, i1: int|
                0 <= j4 < i4 as int ==>
                match #[trigger] spec_leaf_entry_at(arena, j4, i3, i2, i1) {
                    Some(pte) => (pte & PAGE_MASK) != target_pa,
                    None => true,
                },
        decreases 256 - i4,
    {
        let e4 = arena.pml4.entries[i4];
        if (e4 & PTE_PRESENT) != 0 {
            let pdpt_idx = arena.resolve_pml4_child(i4);
            if !arena_lacks_pa_pdpt(arena, pdpt_idx, target_pa) {
                return false;
            }
        }
        i4 += 1;
    }
    true
}

/// Slow-path pairwise private-frame disjointness walk over `a1`'s private leaves against `a2`.
fn check_pair_private_pt(
    a1: &PageTableArena,
    pt_idx: usize,
    a2: &PageTableArena,
    b2: PrivBounds,
    shared_ro_ranges: &[PhysRange],
    sw_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        a1.wf(),
        a2.wf(),
        pt_idx < a1.pool_used,
        a1.meta@[pt_idx as int].level == NodeLevel::Pt,
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < sw_ranges@.len() ==>
            (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                    <= (u64::MAX as int) + 1,
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
        spec_priv_bounds_cover(
            a2,
            spec_phys_ranges_to_set(shared_ro_ranges@),
            spec_sw_ranges_to_seq(sw_ranges@),
            spec_phys_ranges_to_set(mmio_ranges@),
            b2,
        ),
    ensures
        ok ==> forall|i1: int, j4: int, j3: int, j2: int, j1: int|
            0 <= i1 < PT_ENTRIES
                && (#[trigger] a1.pool@[pt_idx as int].entries@[i1] & PTE_PRESENT) != 0 ==>
                match #[trigger] spec_leaf_entry_at(a2, j4, j3, j2, j1) {
                    Some(pte2) => {
                        let pa1 = a1.pool@[pt_idx as int].entries@[i1] & PAGE_MASK;
                        let pa2 = pte2 & PAGE_MASK;
                        spec_is_private_frame(
                            spec_phys_ranges_to_set(shared_ro_ranges@),
                            spec_sw_ranges_to_seq(sw_ranges@),
                            spec_phys_ranges_to_set(mmio_ranges@),
                            pa1,
                        ) ==> pa1 != pa2
                    },
                    None => true,
                },
{
    let mut i1: usize = 0;
    while i1 < PT_ENTRIES
        invariant
            a1.wf(),
            a2.wf(),
            pt_idx < a1.pool_used,
            0 <= i1 <= PT_ENTRIES,
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < sw_ranges@.len() ==>
                (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                    && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                        <= (u64::MAX as int) + 1,
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            spec_priv_bounds_cover(
                a2,
                spec_phys_ranges_to_set(shared_ro_ranges@),
                spec_sw_ranges_to_seq(sw_ranges@),
                spec_phys_ranges_to_set(mmio_ranges@),
                b2,
            ),
            forall|k1: int, j4: int, j3: int, j2: int, j1: int|
                0 <= k1 < i1 as int
                    && (#[trigger] a1.pool@[pt_idx as int].entries@[k1] & PTE_PRESENT) != 0 ==>
                    match #[trigger] spec_leaf_entry_at(a2, j4, j3, j2, j1) {
                        Some(pte2) => {
                            let pa1 = a1.pool@[pt_idx as int].entries@[k1] & PAGE_MASK;
                            let pa2 = pte2 & PAGE_MASK;
                            spec_is_private_frame(
                                spec_phys_ranges_to_set(shared_ro_ranges@),
                                spec_sw_ranges_to_seq(sw_ranges@),
                                spec_phys_ranges_to_set(mmio_ranges@),
                                pa1,
                            ) ==> pa1 != pa2
                        },
                        None => true,
                    },
        decreases PT_ENTRIES - i1,
    {
        let pte1 = a1.pool[pt_idx].entries[i1];
        if (pte1 & PTE_PRESENT) != 0 {
            let pa1 = pte1 & PAGE_MASK;
            proof { lemma_pte_mask_aligned(pte1); }
            let in_ro = pa_in_phys_ranges_exec(shared_ro_ranges, pa1);
            let (_, in_sw) = check_pa_single_writer_exec(sw_ranges, 0, pa1, false, false);
            let in_mmio = pa_in_phys_ranges_exec(mmio_ranges, pa1);
            if !in_ro && !in_sw && !in_mmio {
                if b2.has_priv && pa1 >= b2.min_pa && pa1 <= b2.max_pa {
                    if !arena_lacks_pa(a2, pa1) {
                        return false;
                    }
                }
            }
        }
        i1 += 1;
    }
    true
}

fn check_pair_private_pd(
    a1: &PageTableArena,
    pd_idx: usize,
    a2: &PageTableArena,
    b2: PrivBounds,
    shared_ro_ranges: &[PhysRange],
    sw_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        a1.wf(),
        a2.wf(),
        pd_idx < a1.pool_used,
        a1.meta@[pd_idx as int].level == NodeLevel::Pd,
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < sw_ranges@.len() ==>
            (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                    <= (u64::MAX as int) + 1,
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
        spec_priv_bounds_cover(
            a2,
            spec_phys_ranges_to_set(shared_ro_ranges@),
            spec_sw_ranges_to_seq(sw_ranges@),
            spec_phys_ranges_to_set(mmio_ranges@),
            b2,
        ),
    ensures
        ok ==> forall|i2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
            match (
                #[trigger] spec_pd_leaf(a1, pd_idx as int, i2, i1),
                #[trigger] spec_leaf_entry_at(a2, j4, j3, j2, j1),
            ) {
                (Some(pte1), Some(pte2)) => {
                    let pa1 = pte1 & PAGE_MASK;
                    let pa2 = pte2 & PAGE_MASK;
                    spec_is_private_frame(
                        spec_phys_ranges_to_set(shared_ro_ranges@),
                        spec_sw_ranges_to_seq(sw_ranges@),
                        spec_phys_ranges_to_set(mmio_ranges@),
                        pa1,
                    ) ==> pa1 != pa2
                },
                _ => true,
            },
{
    let mut i2: usize = 0;
    while i2 < PT_ENTRIES
        invariant
            a1.wf(),
            a2.wf(),
            pd_idx < a1.pool_used,
            a1.meta@[pd_idx as int].level == NodeLevel::Pd,
            0 <= i2 <= PT_ENTRIES,
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < sw_ranges@.len() ==>
                (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                    && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                        <= (u64::MAX as int) + 1,
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            spec_priv_bounds_cover(
                a2,
                spec_phys_ranges_to_set(shared_ro_ranges@),
                spec_sw_ranges_to_seq(sw_ranges@),
                spec_phys_ranges_to_set(mmio_ranges@),
                b2,
            ),
            forall|k2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
                0 <= k2 < i2 as int ==>
                match (
                    #[trigger] spec_pd_leaf(a1, pd_idx as int, k2, i1),
                    #[trigger] spec_leaf_entry_at(a2, j4, j3, j2, j1),
                ) {
                    (Some(pte1), Some(pte2)) => {
                        let pa1 = pte1 & PAGE_MASK;
                        let pa2 = pte2 & PAGE_MASK;
                        spec_is_private_frame(
                            spec_phys_ranges_to_set(shared_ro_ranges@),
                            spec_sw_ranges_to_seq(sw_ranges@),
                            spec_phys_ranges_to_set(mmio_ranges@),
                            pa1,
                        ) ==> pa1 != pa2
                    },
                    _ => true,
                },
        decreases PT_ENTRIES - i2,
    {
        let e2 = a1.pool[pd_idx].entries[i2];
        if (e2 & PTE_PRESENT) != 0 {
            let pt_idx = a1.resolve_pd_child(pd_idx, i2);
            if !check_pair_private_pt(a1, pt_idx, a2, b2, shared_ro_ranges, sw_ranges, mmio_ranges) {
                return false;
            }
        }
        i2 += 1;
    }
    true
}

fn check_pair_private_pdpt(
    a1: &PageTableArena,
    pdpt_idx: usize,
    a2: &PageTableArena,
    b2: PrivBounds,
    shared_ro_ranges: &[PhysRange],
    sw_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        a1.wf(),
        a2.wf(),
        pdpt_idx < a1.pool_used,
        a1.meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < sw_ranges@.len() ==>
            (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                    <= (u64::MAX as int) + 1,
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
        spec_priv_bounds_cover(
            a2,
            spec_phys_ranges_to_set(shared_ro_ranges@),
            spec_sw_ranges_to_seq(sw_ranges@),
            spec_phys_ranges_to_set(mmio_ranges@),
            b2,
        ),
    ensures
        ok ==> forall|i3: int, i2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
            match (
                #[trigger] spec_pdpt_leaf(a1, pdpt_idx as int, i3, i2, i1),
                #[trigger] spec_leaf_entry_at(a2, j4, j3, j2, j1),
            ) {
                (Some(pte1), Some(pte2)) => {
                    let pa1 = pte1 & PAGE_MASK;
                    let pa2 = pte2 & PAGE_MASK;
                    spec_is_private_frame(
                        spec_phys_ranges_to_set(shared_ro_ranges@),
                        spec_sw_ranges_to_seq(sw_ranges@),
                        spec_phys_ranges_to_set(mmio_ranges@),
                        pa1,
                    ) ==> pa1 != pa2
                },
                _ => true,
            },
{
    let mut i3: usize = 0;
    while i3 < PT_ENTRIES
        invariant
            a1.wf(),
            a2.wf(),
            pdpt_idx < a1.pool_used,
            a1.meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
            0 <= i3 <= PT_ENTRIES,
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < sw_ranges@.len() ==>
                (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                    && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                        <= (u64::MAX as int) + 1,
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            spec_priv_bounds_cover(
                a2,
                spec_phys_ranges_to_set(shared_ro_ranges@),
                spec_sw_ranges_to_seq(sw_ranges@),
                spec_phys_ranges_to_set(mmio_ranges@),
                b2,
            ),
            forall|k3: int, i2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
                0 <= k3 < i3 as int ==>
                match (
                    #[trigger] spec_pdpt_leaf(a1, pdpt_idx as int, k3, i2, i1),
                    #[trigger] spec_leaf_entry_at(a2, j4, j3, j2, j1),
                ) {
                    (Some(pte1), Some(pte2)) => {
                        let pa1 = pte1 & PAGE_MASK;
                        let pa2 = pte2 & PAGE_MASK;
                        spec_is_private_frame(
                            spec_phys_ranges_to_set(shared_ro_ranges@),
                            spec_sw_ranges_to_seq(sw_ranges@),
                            spec_phys_ranges_to_set(mmio_ranges@),
                            pa1,
                        ) ==> pa1 != pa2
                    },
                    _ => true,
                },
        decreases PT_ENTRIES - i3,
    {
        let e3 = a1.pool[pdpt_idx].entries[i3];
        if (e3 & PTE_PRESENT) != 0 {
            let pd_idx = a1.resolve_pdpt_child(pdpt_idx, i3);
            if !check_pair_private_pd(a1, pd_idx, a2, b2, shared_ro_ranges, sw_ranges, mmio_ranges) {
                return false;
            }
        }
        i3 += 1;
    }
    true
}

fn check_pair_private_disjoint(
    a1: &PageTableArena,
    b1: PrivBounds,
    a2: &PageTableArena,
    b2: PrivBounds,
    shared_ro_ranges: &[PhysRange],
    sw_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        a1.wf(),
        a2.wf(),
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < sw_ranges@.len() ==>
            (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                    <= (u64::MAX as int) + 1,
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
        spec_priv_bounds_cover(
            a1,
            spec_phys_ranges_to_set(shared_ro_ranges@),
            spec_sw_ranges_to_seq(sw_ranges@),
            spec_phys_ranges_to_set(mmio_ranges@),
            b1,
        ),
        spec_priv_bounds_cover(
            a2,
            spec_phys_ranges_to_set(shared_ro_ranges@),
            spec_sw_ranges_to_seq(sw_ranges@),
            spec_phys_ranges_to_set(mmio_ranges@),
            b2,
        ),
    ensures
        ok ==> forall|i4: int, i3: int, i2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
            match (
                #[trigger] spec_leaf_entry_at(a1, i4, i3, i2, i1),
                #[trigger] spec_leaf_entry_at(a2, j4, j3, j2, j1),
            ) {
                (Some(pte1), Some(pte2)) => {
                    let pa1 = pte1 & PAGE_MASK;
                    let pa2 = pte2 & PAGE_MASK;
                    spec_is_private_frame(
                        spec_phys_ranges_to_set(shared_ro_ranges@),
                        spec_sw_ranges_to_seq(sw_ranges@),
                        spec_phys_ranges_to_set(mmio_ranges@),
                        pa1,
                    ) ==> pa1 != pa2
                },
                _ => true,
            },
{
    // O(1) fast path: private physical address intervals of core c1 and core c2 are disjoint.
    if !b1.has_priv || !b2.has_priv || b1.max_pa < b2.min_pa || b2.max_pa < b1.min_pa {
        return true;
    }

    // Fallback: bounding boxes overlap (e.g., fragmented physical RAM); check every private leaf.
    let mut i4: usize = 0;
    while i4 < 256
        invariant
            a1.wf(),
            a2.wf(),
            0 <= i4 <= 256,
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < sw_ranges@.len() ==>
                (#[trigger] sw_ranges@[i].start_phys & 0xfffu64) == 0
                    && (sw_ranges@[i].start_phys as int) + (sw_ranges@[i].num_pages as int) * 4096
                        <= (u64::MAX as int) + 1,
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            spec_priv_bounds_cover(
                a2,
                spec_phys_ranges_to_set(shared_ro_ranges@),
                spec_sw_ranges_to_seq(sw_ranges@),
                spec_phys_ranges_to_set(mmio_ranges@),
                b2,
            ),
            forall|k4: int, i3: int, i2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
                0 <= k4 < i4 as int ==>
                match (
                    #[trigger] spec_leaf_entry_at(a1, k4, i3, i2, i1),
                    #[trigger] spec_leaf_entry_at(a2, j4, j3, j2, j1),
                ) {
                    (Some(pte1), Some(pte2)) => {
                        let pa1 = pte1 & PAGE_MASK;
                        let pa2 = pte2 & PAGE_MASK;
                        spec_is_private_frame(
                            spec_phys_ranges_to_set(shared_ro_ranges@),
                            spec_sw_ranges_to_seq(sw_ranges@),
                            spec_phys_ranges_to_set(mmio_ranges@),
                            pa1,
                        ) ==> pa1 != pa2
                    },
                    _ => true,
                },
        decreases 256 - i4,
    {
        let e4 = a1.pml4.entries[i4];
        if (e4 & PTE_PRESENT) != 0 {
            let pdpt_idx = a1.resolve_pml4_child(i4);
            if !check_pair_private_pdpt(a1, pdpt_idx, a2, b2, shared_ro_ranges, sw_ranges, mmio_ranges) {
                return false;
            }
        }
        i4 += 1;
    }
    true
}

/// Executable post-build verifier proving [`spec_smp_arenas_isolated`] across all `1..=64`
/// cores and all `2^48` canonical virtual addresses, discharging the preconditions of
/// [`theorem_smp_same_vma_cr3_isolation`] at runtime before releasing APs into `serve_loop`.
pub fn verify_smp_arenas_isolated_exec(
    arenas: &[&PageTableArena],
    shared_ro_ranges: &[PhysRange],
    single_writer_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        forall|c: int| 0 <= c < arenas@.len() ==> (#[trigger] arenas@[c]).wf(),
    ensures
        ok ==> spec_smp_arenas_isolated(
            arenas@,
            spec_phys_ranges_to_set(shared_ro_ranges@),
            spec_sw_ranges_to_seq(single_writer_ranges@),
            spec_phys_ranges_to_set(mmio_ranges@),
        ),
{
    if arenas.len() == 0 || arenas.len() > MAX_SMP_CORES {
        return false;
    }

    // Validate shared-RO & MMIO physical ranges (4 KiB-aligned, overflow-free).
    let mut ri: usize = 0;
    while ri < shared_ro_ranges.len()
        invariant
            0 <= ri <= shared_ro_ranges@.len(),
            forall|k: int| 0 <= k < ri as int ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[k]),
        decreases shared_ro_ranges@.len() - ri,
    {
        let r = shared_ro_ranges[ri];
        if (r.start_phys & 0xfffu64) != 0 {
            return false;
        }
        if (r.start_phys as u128) + (r.num_pages as u128) * 4096u128 > (u64::MAX as u128) + 1u128 {
            return false;
        }
        ri += 1;
    }
    let mut mi: usize = 0;
    while mi < mmio_ranges.len()
        invariant
            0 <= mi <= mmio_ranges@.len(),
            forall|k: int| 0 <= k < mi as int ==> spec_phys_range_valid(#[trigger] mmio_ranges@[k]),
        decreases mmio_ranges@.len() - mi,
    {
        let r = mmio_ranges[mi];
        if (r.start_phys & 0xfffu64) != 0 {
            return false;
        }
        if (r.start_phys as u128) + (r.num_pages as u128) * 4096u128 > (u64::MAX as u128) + 1u128 {
            return false;
        }
        mi += 1;
    }
    if !check_sw_owners_consistent_exec(single_writer_ranges, arenas.len()) {
        return false;
    }

    // Pass 1: per-core 4-level walk checking (I-1) A/D, (I-2), (I-3), (I-4), MMIO UC+NX,
    // and collecting private-RAM bounding boxes for (I-5).
    let mut bounds: [PrivBounds; MAX_SMP_CORES] = [PrivBounds {
        has_priv: false,
        min_pa: 0,
        max_pa: 0,
    }; MAX_SMP_CORES];

    let mut c: usize = 0;
    while c < arenas.len()
        invariant
            1 <= arenas@.len() <= MAX_SMP_CORES as int,
            0 <= c <= arenas@.len(),
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            forall|k: int| 0 <= k < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[k]),
            forall|k: int| 0 <= k < single_writer_ranges@.len() ==>
                spec_sw_range_valid(#[trigger] single_writer_ranges@[k], arenas@.len() as int),
            forall|k: int| 0 <= k < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[k]),
            forall|k: int| 0 <= k < c as int ==> {
                let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
                let s_sw = spec_sw_ranges_to_seq(single_writer_ranges@);
                let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
                &&& spec_arena_ad_preset(#[trigger] arenas@[k])
                &&& spec_priv_bounds_cover(arenas@[k], s_ro, s_sw, s_mmio, bounds@[k])
                &&& forall|i4: int, i3: int, i2: int, i1: int|
                    match #[trigger] spec_leaf_entry_at(arenas@[k], i4, i3, i2, i1) {
                        Some(pte) => spec_leaf_isolated_for_core(arenas@, k, s_ro, s_sw, s_mmio, pte),
                        None => true,
                    }
            },
        decreases arenas@.len() - c,
    {
        let Some(b) = check_core_pml4_leaves(arenas, c, shared_ro_ranges, single_writer_ranges, mmio_ranges) else {
            return false;
        };
        bounds[c] = b;
        c += 1;
    }

    // Pass 2: pairwise cross-core private-RAM disjointness (I-5).
    let mut c1: usize = 0;
    while c1 < arenas.len()
        invariant
            1 <= arenas@.len() <= MAX_SMP_CORES as int,
            0 <= c1 <= arenas@.len(),
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            forall|k: int| 0 <= k < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[k]),
            forall|k: int| 0 <= k < single_writer_ranges@.len() ==>
                spec_sw_range_valid(#[trigger] single_writer_ranges@[k], arenas@.len() as int),
            forall|k: int| 0 <= k < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[k]),
            forall|k: int| 0 <= k < arenas@.len() ==> {
                let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
                let s_sw = spec_sw_ranges_to_seq(single_writer_ranges@);
                let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
                &&& spec_arena_ad_preset(#[trigger] arenas@[k])
                &&& spec_priv_bounds_cover(arenas@[k], s_ro, s_sw, s_mmio, bounds@[k])
                &&& forall|i4: int, i3: int, i2: int, i1: int|
                    match #[trigger] spec_leaf_entry_at(arenas@[k], i4, i3, i2, i1) {
                        Some(pte) => spec_leaf_isolated_for_core(arenas@, k, s_ro, s_sw, s_mmio, pte),
                        None => true,
                    }
            },
            forall|a: int, b: int, i4: int, i3: int, i2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
                0 <= a < c1 as int && a < b < arenas@.len() ==>
                match (
                    #[trigger] spec_leaf_entry_at(arenas@[a], i4, i3, i2, i1),
                    #[trigger] spec_leaf_entry_at(arenas@[b], j4, j3, j2, j1),
                ) {
                    (Some(pte1), Some(pte2)) => {
                        let pa1 = pte1 & PAGE_MASK;
                        let pa2 = pte2 & PAGE_MASK;
                        spec_is_private_frame(
                            spec_phys_ranges_to_set(shared_ro_ranges@),
                            spec_sw_ranges_to_seq(single_writer_ranges@),
                            spec_phys_ranges_to_set(mmio_ranges@),
                            pa1,
                        ) ==> pa1 != pa2
                    },
                    _ => true,
                },
        decreases arenas@.len() - c1,
    {
        let mut c2: usize = c1 + 1;
        while c2 < arenas.len()
            invariant
                1 <= arenas@.len() <= MAX_SMP_CORES as int,
                0 <= c1 < arenas@.len(),
                c1 + 1 <= c2 <= arenas@.len(),
                forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
                forall|k: int| 0 <= k < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[k]),
                forall|k: int| 0 <= k < single_writer_ranges@.len() ==>
                    spec_sw_range_valid(#[trigger] single_writer_ranges@[k], arenas@.len() as int),
                forall|k: int| 0 <= k < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[k]),
                forall|k: int| 0 <= k < arenas@.len() ==> {
                    let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
                    let s_sw = spec_sw_ranges_to_seq(single_writer_ranges@);
                    let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);
                    &&& spec_arena_ad_preset(#[trigger] arenas@[k])
                    &&& spec_priv_bounds_cover(arenas@[k], s_ro, s_sw, s_mmio, bounds@[k])
                    &&& forall|i4: int, i3: int, i2: int, i1: int|
                        match #[trigger] spec_leaf_entry_at(arenas@[k], i4, i3, i2, i1) {
                            Some(pte) => spec_leaf_isolated_for_core(arenas@, k, s_ro, s_sw, s_mmio, pte),
                            None => true,
                        }
                },
                forall|a: int, b: int, i4: int, i3: int, i2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
                    0 <= a < c1 as int && a < b < arenas@.len() ==>
                    match (
                        #[trigger] spec_leaf_entry_at(arenas@[a], i4, i3, i2, i1),
                        #[trigger] spec_leaf_entry_at(arenas@[b], j4, j3, j2, j1),
                    ) {
                        (Some(pte1), Some(pte2)) => {
                            let pa1 = pte1 & PAGE_MASK;
                            let pa2 = pte2 & PAGE_MASK;
                            spec_is_private_frame(
                                spec_phys_ranges_to_set(shared_ro_ranges@),
                                spec_sw_ranges_to_seq(single_writer_ranges@),
                                spec_phys_ranges_to_set(mmio_ranges@),
                                pa1,
                            ) ==> pa1 != pa2
                        },
                        _ => true,
                    },
                forall|b: int, i4: int, i3: int, i2: int, i1: int, j4: int, j3: int, j2: int, j1: int|
                    (c1 as int) < b < (c2 as int) ==>
                    match (
                        #[trigger] spec_leaf_entry_at(arenas@[c1 as int], i4, i3, i2, i1),
                        #[trigger] spec_leaf_entry_at(arenas@[b], j4, j3, j2, j1),
                    ) {
                        (Some(pte1), Some(pte2)) => {
                            let pa1 = pte1 & PAGE_MASK;
                            let pa2 = pte2 & PAGE_MASK;
                            spec_is_private_frame(
                                spec_phys_ranges_to_set(shared_ro_ranges@),
                                spec_sw_ranges_to_seq(single_writer_ranges@),
                                spec_phys_ranges_to_set(mmio_ranges@),
                                pa1,
                            ) ==> pa1 != pa2
                        },
                        _ => true,
                    },
            decreases arenas@.len() - c2,
        {
            if !check_pair_private_disjoint(
                arenas[c1],
                bounds[c1],
                arenas[c2],
                bounds[c2],
                shared_ro_ranges,
                single_writer_ranges,
                mmio_ranges,
            ) {
                return false;
            }
            c2 += 1;
        }
        c1 += 1;
    }

    // Lift leaf-level properties to all canonical 48-bit virtual addresses via `lemma_translate_to_leaf_entry`.
    proof {
        let s_ro = spec_phys_ranges_to_set(shared_ro_ranges@);
        let s_sw = spec_sw_ranges_to_seq(single_writer_ranges@);
        let s_mmio = spec_phys_ranges_to_set(mmio_ranges@);

        assert forall|k: int, va: u64| 0 <= k < arenas@.len() && spec_is_canonical_48(va) implies
            match #[trigger] spec_translate_4level_arena(arenas@[k], va) {
                Some(tr) => {
                    &&& (tr.writable ==> !spec_is_any_arena_pt_frame(arenas@, tr.phys & PAGE_MASK))
                    &&& (s_ro.contains(tr.phys & PAGE_MASK) ==> !tr.writable)
                    &&& (s_mmio.contains(tr.phys & PAGE_MASK) ==> (tr.pwt && tr.pcd && !tr.executable))
                },
                None => true,
            } by {
            if spec_translate_4level_arena(arenas@[k], va).is_some() {
                lemma_translate_to_leaf_entry(arenas@[k], va);
                let pte = spec_leaf_entry_at(
                    arenas@[k],
                    spec_pml4_idx(va),
                    spec_pdpt_idx(va),
                    spec_pd_idx(va),
                    spec_pt_idx(va),
                ).unwrap();
                assert(spec_leaf_isolated_for_core(arenas@, k, s_ro, s_sw, s_mmio, pte));
            }
        }

        assert forall|k: int, va: u64, sw_i: int|
            0 <= k < arenas@.len()
                && spec_is_canonical_48(va)
                && 0 <= sw_i < s_sw.len() implies
                match #[trigger] spec_translate_4level_arena(arenas@[k], va) {
                    Some(tr) => (tr.phys & PAGE_MASK) == (#[trigger] s_sw[sw_i]).1 ==> (
                        !tr.executable && (tr.writable ==> (k as nat) == s_sw[sw_i].0)
                    ),
                    None => true,
                } by {
            if spec_translate_4level_arena(arenas@[k], va).is_some() {
                lemma_translate_to_leaf_entry(arenas@[k], va);
                let pte = spec_leaf_entry_at(
                    arenas@[k],
                    spec_pml4_idx(va),
                    spec_pdpt_idx(va),
                    spec_pd_idx(va),
                    spec_pt_idx(va),
                ).unwrap();
                assert(spec_leaf_isolated_for_core(arenas@, k, s_ro, s_sw, s_mmio, pte));
            }
        }

        assert forall|a: int, b: int, va1: u64, va2: u64|
            0 <= a < b < arenas@.len()
                && spec_is_canonical_48(va1)
                && spec_is_canonical_48(va2) implies
                match (
                    #[trigger] spec_translate_4level_arena(arenas@[a], va1),
                    #[trigger] spec_translate_4level_arena(arenas@[b], va2),
                ) {
                    (Some(tr1), Some(tr2)) =>
                        (tr1.phys & PAGE_MASK) == (tr2.phys & PAGE_MASK) ==> {
                            let pa = tr1.phys & PAGE_MASK;
                            ||| s_ro.contains(pa)
                            ||| (exists|sw_i: int| 0 <= sw_i < s_sw.len() && (#[trigger] s_sw[sw_i]).1 == pa)
                            ||| (s_mmio.contains(pa)
                                    && tr1.pwt && tr1.pcd && !tr1.executable
                                    && tr2.pwt && tr2.pcd && !tr2.executable)
                        },
                    _ => true,
                } by {
            match (
                spec_translate_4level_arena(arenas@[a], va1),
                spec_translate_4level_arena(arenas@[b], va2),
            ) {
                (Some(tr1), Some(tr2)) => {
                    if (tr1.phys & PAGE_MASK) == (tr2.phys & PAGE_MASK) {
                        lemma_translate_to_leaf_entry(arenas@[a], va1);
                        lemma_translate_to_leaf_entry(arenas@[b], va2);
                        let pte1 = spec_leaf_entry_at(
                            arenas@[a],
                            spec_pml4_idx(va1),
                            spec_pdpt_idx(va1),
                            spec_pd_idx(va1),
                            spec_pt_idx(va1),
                        ).unwrap();
                        let pte2 = spec_leaf_entry_at(
                            arenas@[b],
                            spec_pml4_idx(va2),
                            spec_pdpt_idx(va2),
                            spec_pd_idx(va2),
                            spec_pt_idx(va2),
                        ).unwrap();
                        assert((pte1 & PAGE_MASK) == (pte2 & PAGE_MASK));
                        let pa = tr1.phys & PAGE_MASK;
                        if !s_ro.contains(pa)
                            && !(exists|sw_i: int| 0 <= sw_i < s_sw.len() && (#[trigger] s_sw[sw_i]).1 == pa)
                            && !s_mmio.contains(pa)
                        {
                            assert(spec_is_private_frame(s_ro, s_sw, s_mmio, pa));
                            assert(false);
                        }
                    }
                },
                _ => {},
            }
        }
    }
    true
}

// ============================================================================
// Stage 2 Buddy Pod Fixed-VMA Mapping & Cross-Pod / Intra-Pod Isolation Proofs
// ============================================================================

/// True iff core `c` has a paired pod buddy `b = c ^ 1 < num_cores`.
pub open spec fn spec_buddy_core_paired(num_cores: int, c: int) -> bool {
    0 <= c < num_cores && spec_buddy_peer(c) < num_cores
}

/// Pod buddy index `c ^ 1` in pod `(2p, 2p + 1)`.
pub open spec fn spec_buddy_peer(c: int) -> int {
    if c % 2 == 0 { c + 1 } else { c - 1 }
}

/// True iff cores `c1` and `c2` belong to the same two-core buddy pod (`(c1 / 2) == (c2 / 2)`).
pub open spec fn spec_same_pod(c1: int, c2: int) -> bool {
    (c1 / 2) == (c2 / 2)
}

/// Physical base of core `c`'s read-only RX buddy slab: `slab_phys[c ^ 1]` when paired,
/// or `standalone_rx_dummy_pa` for an odd standalone tail core.
pub open spec fn spec_core_rx_slab_pa(cfg: &BuddyPodConfig, c: int) -> u64 {
    if spec_buddy_core_paired(cfg.num_cores as int, c) {
        cfg.slab_phys@[spec_buddy_peer(c)]
    } else {
        cfg.standalone_rx_dummy_pa
    }
}

/// True iff 4 KiB-aligned `pa` lies inside the 70-page (`280 KiB`) slab `[slab_base, slab_base + BUDDY_SLAB_BYTES)`.
pub open spec fn spec_pa_in_buddy_slab(slab_base: u64, pa: u64) -> bool {
    (pa & 0xfffu64) == 0
        && slab_base <= pa
        && (pa as int) < (slab_base as int) + (BUDDY_SLAB_BYTES as int)
}

/// Well-formedness of a [`BuddyPodConfig`]: non-null, 4 KiB-aligned, overflow-free, pairwise
/// disjoint 70-page slabs for all cores `0..num_cores` (and disjoint `standalone_rx_dummy_pa`
/// when `num_cores` is odd).
pub open spec fn spec_buddy_config_valid(cfg: &BuddyPodConfig) -> bool {
    &&& 1 <= cfg.num_cores <= MAX_SMP_CORES
    &&& forall|c: int| 0 <= c < cfg.num_cores as int ==> {
        let s = #[trigger] cfg.slab_phys@[c];
        s != 0
            && (s & 0xfffu64) == 0
            && (s as int) + (BUDDY_SLAB_BYTES as int) <= (u64::MAX as int) + 1
    }
    &&& forall|c1: int, c2: int|
        0 <= c1 < cfg.num_cores as int && 0 <= c2 < cfg.num_cores as int && c1 != c2 ==> (
            ((#[trigger] cfg.slab_phys@[c1]) as int) + (BUDDY_SLAB_BYTES as int)
                <= (#[trigger] cfg.slab_phys@[c2]) as int
            || (cfg.slab_phys@[c2] as int) + (BUDDY_SLAB_BYTES as int)
                <= cfg.slab_phys@[c1] as int
        )
    &&& ((cfg.num_cores as int) % 2 == 1 ==> {
        let d = cfg.standalone_rx_dummy_pa;
        &&& d != 0
        &&& (d & 0xfffu64) == 0
        &&& (d as int) + (BUDDY_SLAB_BYTES as int) <= (u64::MAX as int) + 1
        &&& forall|c: int| 0 <= c < cfg.num_cores as int ==> (
            ((#[trigger] cfg.slab_phys@[c]) as int) + (BUDDY_SLAB_BYTES as int) <= d as int
            || (d as int) + (BUDDY_SLAB_BYTES as int) <= cfg.slab_phys@[c] as int
        )
    })
}

/// Master Stage 2 Buddy Pod isolation specification across `1..=64` cores, cleanly composed
/// with [`spec_smp_arenas_isolated`] `(I-1)..(I-5)`:
///
/// - `(B-1)` Exact fixed-VMA mappings on every core: `BUDDY_TX_*_VMA` (`RW- | NX` -> `slab_phys[c]`),
///   unmapped `1,768 KiB` guard `BUDDY_GUARD_VMA..BUDDY_RX_PUB_VMA`, and `BUDDY_RX_*_VMA`
///   (`R-- | NX` -> `slab_phys[c ^ 1]` when paired, else `standalone_rx_dummy_pa`).
/// - `(B-2)` Intra-pod single-writer & cross-pod non-aliasing: `slab_phys[owner]` is mapped ONLY
///   at `BUDDY_TX_*_VMA` in `CR3[owner]` (`RW- | NX`) and ONLY at `BUDDY_RX_*_VMA` in buddy
///   `CR3[owner ^ 1]` (`R-- | NX`); ZERO pages of `slab_phys[owner]` are mapped in any other pod
///   or at any non-buddy VMA.
/// - `(B-3)` Non-aliasing with page-table `ARENA` frames, `shared_ro_frames`, and `mmio_frames`.
pub open spec fn spec_buddy_pods_isolated(
    arenas: Seq<&PageTableArena>,
    cfg: &BuddyPodConfig,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
) -> bool {
    &&& arenas.len() == cfg.num_cores as int
    &&& spec_buddy_config_valid(cfg)
    &&& spec_smp_arenas_isolated(arenas, shared_ro_frames, single_writer_frames, mmio_frames)
    // (B-1) Exact fixed-VMA TX/guard/RX mappings on every core
    &&& forall|c: int, va: u64|
        0 <= c < arenas.len()
            && (BUDDY_TX_PUB_VMA as u64) <= va
            && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) ==>
            #[trigger] spec_translate_4level_arena(arenas[c], va) == Some(Translation {
                phys: ((cfg.slab_phys@[c] as int) + (va as int) - (BUDDY_TX_PUB_VMA as int)) as u64,
                writable: true,
                executable: false,
                user: false,
                pwt: false,
                pcd: false,
                global: false,
                is_huge: false,
            })
    &&& forall|c: int, va: u64|
        0 <= c < arenas.len()
            && (BUDDY_GUARD_VMA as u64) <= va
            && va < (BUDDY_RX_PUB_VMA as u64) ==>
            #[trigger] spec_translate_4level_arena(arenas[c], va) == None::<Translation>
    &&& forall|c: int, va: u64|
        0 <= c < arenas.len()
            && (BUDDY_RX_PUB_VMA as u64) <= va
            && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) ==>
            #[trigger] spec_translate_4level_arena(arenas[c], va) == Some(Translation {
                phys: ((spec_core_rx_slab_pa(cfg, c) as int) + (va as int) - (BUDDY_RX_PUB_VMA as int)) as u64,
                writable: false,
                executable: false,
                user: false,
                pwt: false,
                pcd: false,
                global: false,
                is_huge: false,
            })
    // (B-2) Strict single-VMA, intra-pod single-writer & cross-pod non-aliasing across all canonical VMAs
    &&& forall|c: int, owner: int, va: u64|
        0 <= c < arenas.len()
            && 0 <= owner < arenas.len()
            && spec_is_canonical_48(va) ==>
            match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => spec_pa_in_buddy_slab(#[trigger] cfg.slab_phys@[owner], tr.phys & PAGE_MASK) ==> {
                    &&& !tr.executable
                    &&& !tr.pwt
                    &&& !tr.pcd
                    &&& (c == owner ==> (
                        (BUDDY_TX_PUB_VMA as u64) <= va
                            && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                    ))
                    &&& (c != owner ==> (
                        spec_same_pod(c, owner)
                            && !tr.writable
                            && (BUDDY_RX_PUB_VMA as u64) <= va
                            && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                    ))
                },
                None => true,
            }
    &&& ((cfg.num_cores as int) % 2 == 1 ==>
        forall|c: int, va: u64|
            0 <= c < arenas.len() && spec_is_canonical_48(va) ==>
                match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                    Some(tr) => spec_pa_in_buddy_slab(cfg.standalone_rx_dummy_pa, tr.phys & PAGE_MASK) ==> {
                        &&& c == arenas.len() - 1
                        &&& !tr.writable
                        &&& !tr.executable
                        &&& !tr.pwt
                        &&& !tr.pcd
                        &&& (BUDDY_RX_PUB_VMA as u64) <= va
                        &&& (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                    },
                    None => true,
                })
    // (B-3) Disjointness from all page-table ARENA frames, shared-RO, and MMIO frames
    &&& forall|owner: int, pa: u64|
        0 <= owner < arenas.len()
            && #[trigger] spec_pa_in_buddy_slab(cfg.slab_phys@[owner], pa) ==> (
            !spec_is_any_arena_pt_frame(arenas, pa)
                && !shared_ro_frames.contains(pa)
                && !mmio_frames.contains(pa)
        )
    &&& ((cfg.num_cores as int) % 2 == 1 ==>
        forall|pa: u64|
            #[trigger] spec_pa_in_buddy_slab(cfg.standalone_rx_dummy_pa, pa) ==> (
                !spec_is_any_arena_pt_frame(arenas, pa)
                    && !shared_ro_frames.contains(pa)
                    && !mmio_frames.contains(pa)
            ))
}

/// Master Theorem: Stage 2 Buddy Pod intra-pod single-writer & cross-pod hardware isolation,
/// composed with [`theorem_smp_same_vma_cr3_isolation`] `(I-1)..(I-5)`.
pub proof fn theorem_smp_buddy_pod_isolation(
    arenas: Seq<&PageTableArena>,
    cfg: &BuddyPodConfig,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
)
    requires
        spec_buddy_pods_isolated(arenas, cfg, shared_ro_frames, single_writer_frames, mmio_frames),
    ensures
        // 1. All (I-1)..(I-5) guarantees from `theorem_smp_same_vma_cr3_isolation`
        forall|c: int, va: u64| 0 <= c < arenas.len() ==> {
            &&& spec_arena_ad_preset(arenas[c])
            &&& match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => {
                    &&& !(tr.writable && tr.executable)
                    &&& !tr.user
                    &&& !tr.global
                    &&& !tr.is_huge
                    &&& tr.phys != 0
                    &&& (tr.phys as int) < spec_phys_limit(arenas[c].max_phys_bits)
                },
                None => true,
            }
        },
        // 2. Intra-pod single-writer discipline: `slab_phys[owner]` is writable ONLY at
        //    `BUDDY_TX_*_VMA` in `CR3[owner]` and readable ONLY at `BUDDY_RX_*_VMA` in
        //    buddy `CR3[owner ^ 1]` (never writable or executable by any other core)
        forall|c: int, owner: int, va: u64|
            0 <= c < arenas.len()
                && 0 <= owner < arenas.len()
                && spec_is_canonical_48(va) ==>
                match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                    Some(tr) => spec_pa_in_buddy_slab(#[trigger] cfg.slab_phys@[owner], tr.phys & PAGE_MASK) ==> {
                        &&& !tr.executable
                        &&& (tr.writable ==> (
                            c == owner
                                && (BUDDY_TX_PUB_VMA as u64) <= va
                                && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                        ))
                        &&& (c != owner ==> (
                            c == spec_buddy_peer(owner)
                                && !tr.writable
                                && (BUDDY_RX_PUB_VMA as u64) <= va
                                && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                        ))
                    },
                    None => true,
                },
        // 3. Cross-pod non-aliasing: if `(c1 / 2) != (c2 / 2)`, `CR3[c1]` maps ZERO pages of
        //    `slab_phys[c2]` (neither readable nor writable!)
        forall|c1: int, c2: int, va: u64|
            0 <= c1 < arenas.len()
                && 0 <= c2 < arenas.len()
                && !spec_same_pod(c1, c2)
                && spec_is_canonical_48(va) ==>
                match #[trigger] spec_translate_4level_arena(arenas[c1], va) {
                    Some(tr) => !spec_pa_in_buddy_slab(#[trigger] cfg.slab_phys@[c2], tr.phys & PAGE_MASK),
                    None => true,
                },
        // 4. Unmapped 1,768 KiB guard (`0x1_6024_6000..0x1_6040_0000`) on every core
        forall|c: int, va: u64|
            0 <= c < arenas.len()
                && (BUDDY_GUARD_VMA as u64) <= va
                && va < (BUDDY_RX_PUB_VMA as u64) ==>
                #[trigger] spec_translate_4level_arena(arenas[c], va) == None::<Translation>,
        // 5. Non-aliasing with PTs, shared-RO, MMIO, and every non-buddy VMA (PE sections,
        //    stacks, `boot_seed_pa`, `core0_ctrl_pa`, etc.)
        forall|owner: int, pa: u64|
            0 <= owner < arenas.len()
                && #[trigger] spec_pa_in_buddy_slab(cfg.slab_phys@[owner], pa) ==> (
                !spec_is_any_arena_pt_frame(arenas, pa)
                    && !shared_ro_frames.contains(pa)
                    && !mmio_frames.contains(pa)
            ),
        forall|c: int, owner: int, va: u64|
            0 <= c < arenas.len()
                && 0 <= owner < arenas.len()
                && spec_is_canonical_48(va)
                && !(
                    ((BUDDY_TX_PUB_VMA as u64) <= va
                        && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int))
                    || ((BUDDY_RX_PUB_VMA as u64) <= va
                        && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int))
                ) ==>
                match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                    Some(tr) => !spec_pa_in_buddy_slab(#[trigger] cfg.slab_phys@[owner], tr.phys & PAGE_MASK),
                    None => true,
                },
{
    theorem_smp_same_vma_cr3_isolation(arenas, shared_ro_frames, single_writer_frames, mmio_frames);
    assert forall|c: int, owner: int, va: u64|
        0 <= c < arenas.len()
            && 0 <= owner < arenas.len()
            && spec_is_canonical_48(va) implies
            match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => spec_pa_in_buddy_slab(#[trigger] cfg.slab_phys@[owner], tr.phys & PAGE_MASK) ==> {
                    &&& !tr.executable
                    &&& (tr.writable ==> (
                        c == owner
                            && (BUDDY_TX_PUB_VMA as u64) <= va
                            && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                    ))
                    &&& (c != owner ==> (
                        c == spec_buddy_peer(owner)
                            && !tr.writable
                            && (BUDDY_RX_PUB_VMA as u64) <= va
                            && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                    ))
                },
                None => true,
            } by {
        if let Some(tr) = spec_translate_4level_arena(arenas[c], va) {
            if spec_pa_in_buddy_slab(cfg.slab_phys@[owner], tr.phys & PAGE_MASK) && c != owner {
                assert(spec_same_pod(c, owner));
                assert(c == spec_buddy_peer(owner));
            }
        }
    }
}

proof fn lemma_buddy_tx_indices_iff(va: u64)
    requires
        spec_is_canonical_48(va),
    ensures
        ((BUDDY_TX_PUB_VMA as u64) <= va && va < ((BUDDY_TX_PUB_VMA + BUDDY_SLAB_BYTES) as u64))
        <==>
        (spec_pml4_idx(va) == 0 && spec_pdpt_idx(va) == 5 && spec_pd_idx(va) == 257 && 0 <= spec_pt_idx(va) < 70),
{
    assert((va < 0x0000_8000_0000_0000u64 || va >= 0xffff_8000_0000_0000u64) ==> (
        (0x1_6020_0000u64 <= va && va < 0x1_6024_6000u64)
        <==>
        (((va >> 39u64) & 0x1ffu64) == 0u64
            && ((va >> 30u64) & 0x1ffu64) == 5u64
            && ((va >> 21u64) & 0x1ffu64) == 257u64
            && ((va >> 12u64) & 0x1ffu64) < 70u64)
    )) by (bit_vector);
}

proof fn lemma_buddy_rx_indices_iff(va: u64)
    requires
        spec_is_canonical_48(va),
    ensures
        ((BUDDY_RX_PUB_VMA as u64) <= va && va < ((BUDDY_RX_PUB_VMA + BUDDY_SLAB_BYTES) as u64))
        <==>
        (spec_pml4_idx(va) == 0 && spec_pdpt_idx(va) == 5 && spec_pd_idx(va) == 258 && 0 <= spec_pt_idx(va) < 70),
{
    assert((va < 0x0000_8000_0000_0000u64 || va >= 0xffff_8000_0000_0000u64) ==> (
        (0x1_6040_0000u64 <= va && va < 0x1_6044_6000u64)
        <==>
        (((va >> 39u64) & 0x1ffu64) == 0u64
            && ((va >> 30u64) & 0x1ffu64) == 5u64
            && ((va >> 21u64) & 0x1ffu64) == 258u64
            && ((va >> 12u64) & 0x1ffu64) < 70u64)
    )) by (bit_vector);
}

/// Helper: map `num_pages` contiguous 4 KiB pages `[base_va, base_va + num_pages * 4096)`
/// to `[base_pa, base_pa + num_pages * 4096)` with write-back NX flags (`RW-` or `R--`),
/// preserving `arena.wf()` and every translation outside `[base_va, base_va + num_pages * 4096)`.
fn map_contiguous_vma_to_phys(
    arena: &mut PageTableArena,
    base_va: u64,
    base_pa: u64,
    num_pages: usize,
    writable: bool,
) -> (res: Result<(), MmuError>)
    requires
        old(arena).wf(),
        (base_va & 0xfffu64) == 0,
        (base_pa & 0xfffu64) == 0,
        base_va != 0,
        base_pa != 0,
        (base_va as int) + (num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int,
        (base_pa as int) + (num_pages as int) * 4096 <= spec_phys_limit(old(arena).max_phys_bits),
    ensures
        final(arena).wf(),
        final(arena).pml4_base == old(arena).pml4_base,
        final(arena).pool_base == old(arena).pool_base,
        final(arena).max_phys_bits == old(arena).max_phys_bits,
        match res {
            Ok(()) => {
                &&& forall|va: u64|
                    base_va <= va && (va as int) < (base_va as int) + (num_pages as int) * 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va) == Some(Translation {
                            phys: ((base_pa as int) + (va as int) - (base_va as int)) as u64,
                            writable,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                &&& forall|va: u64|
                    va < base_va || (va as int) >= (base_va as int) + (num_pages as int) * 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va)
                            == spec_translate_4level_arena(old(arena), va)
            },
            Err(_) => true,
        },
{
    let flags = if writable {
        PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX
    } else {
        PTE_PRESENT | PTE_ACCESSED | PTE_NX
    };
    proof {
        lemma_fixed_leaf_flags();
        lemma_phys_limit_bounds(arena.max_phys_bits);
    }

    let mut p: usize = 0;
    while p < num_pages
        invariant
            old(arena).wf(),
            arena.wf(),
            arena.pml4_base == old(arena).pml4_base,
            arena.pool_base == old(arena).pool_base,
            arena.max_phys_bits == old(arena).max_phys_bits,
            spec_valid_leaf_flags(flags),
            ((flags & PTE_WRITABLE) != 0) == writable,
            (flags & PTE_NX) != 0,
            (flags & PTE_PWT) == 0,
            (flags & PTE_PCD) == 0,
            (base_va & 0xfffu64) == 0,
            (base_pa & 0xfffu64) == 0,
            base_va != 0,
            base_pa != 0,
            (base_va as int) + (num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int,
            (base_pa as int) + (num_pages as int) * 4096 <= spec_phys_limit(arena.max_phys_bits),
            0 <= p <= num_pages,
            forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + (p as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(arena, va) == Some(Translation {
                        phys: ((base_pa as int) + (va as int) - (base_va as int)) as u64,
                        writable,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    }),
            forall|va: u64|
                va < base_va || (va as int) >= (base_va as int) + (p as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(arena, va)
                        == spec_translate_4level_arena(old(arena), va),
        decreases num_pages - p,
    {
        let page_va = base_va + (p as u64) * 4096u64;
        let page_pa = base_pa + (p as u64) * 4096u64;
        let ghost pre_arena = *arena;
        if let Err(e) = arena.map_page_4k(page_va, page_pa, flags) {
            return Err(e);
        }
        proof {
            lemma_aligned_mod_4k(base_va);
            lemma_aligned_mod_4k(base_pa);
            assert(page_va % 4096u64 == 0u64);
            assert(page_pa % 4096u64 == 0u64);
            assert((page_va & 0xfffu64) == 0u64) by (bit_vector)
                requires page_va % 4096u64 == 0u64;
            assert((page_pa & 0xfffu64) == 0u64) by (bit_vector)
                requires page_pa % 4096u64 == 0u64;
            assert forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + ((p as int) + 1) * 4096 implies
                #[trigger] spec_translate_4level_arena(arena, va) == Some(Translation {
                    phys: ((base_pa as int) + (va as int) - (base_va as int)) as u64,
                    writable,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                }) by {
                if (va as int) < (page_va as int) {
                    PageTableArena::lemma_outside_aligned_page_shift(va, page_va);
                    assert(spec_translate_4level_arena(arena, va)
                        == spec_translate_4level_arena(&pre_arena, va));
                } else {
                    let off = (va - page_va) as u64;
                    lemma_add_off_same_page(page_va, off);
                    assert((va >> 12u64) == (page_va >> 12u64));
                    assert(spec_page_off_4k(va) == off);
                    lemma_phys_limit_bounds(arena.max_phys_bits);
                    assert((1u64 << 52u64) == 0x0010_0000_0000_0000u64) by (bit_vector);
                    lemma_or_eq_add_4k(page_pa, off);
                    assert(((page_pa + off) as int) == (base_pa as int) + (va as int) - (base_va as int));
                }
            }
            assert forall|va: u64|
                va < base_va || (va as int) >= (base_va as int) + ((p as int) + 1) * 4096 implies
                #[trigger] spec_translate_4level_arena(arena, va)
                    == spec_translate_4level_arena(old(arena), va) by {
                PageTableArena::lemma_outside_aligned_page_shift(va, page_va);
                assert(spec_translate_4level_arena(arena, va)
                    == spec_translate_4level_arena(&pre_arena, va));
            }
        }
        p += 1;
    }
    Ok(())
}

/// Helper: verify `[base_va, base_va + num_pages * 4096)` translates cleanly to
/// `[base_pa, base_pa + num_pages * 4096)` with write-back NX flags (`writable` or RO).
fn verify_vma_range_maps_to_phys(
    arena: &PageTableArena,
    base_va: u64,
    base_pa: u64,
    num_pages: usize,
    writable: bool,
) -> (ok: bool)
    requires
        arena.wf(),
        (base_va & 0xfffu64) == 0,
        (base_va as int) + (num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int,
    ensures
        ok ==> (
            (base_pa & 0xfffu64) == 0
            && (base_pa as int) + (num_pages as int) * 4096 <= (u64::MAX as int) + 1
            && forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + (num_pages as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(arena, va) == Some(Translation {
                        phys: ((base_pa as int) + (va as int) - (base_va as int)) as u64,
                        writable,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    })
        ),
{
    if (base_pa & 0xfffu64) != 0 {
        return false;
    }
    if (base_pa as u128) + (num_pages as u128) * 4096u128 > (u64::MAX as u128) + 1u128 {
        return false;
    }
    let mut p: usize = 0;
    while p < num_pages
        invariant
            arena.wf(),
            (base_va & 0xfffu64) == 0,
            (base_pa & 0xfffu64) == 0,
            (base_va as int) + (num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int,
            (base_pa as int) + (num_pages as int) * 4096 <= (u64::MAX as int) + 1,
            0 <= p <= num_pages,
            forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + (p as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(arena, va) == Some(Translation {
                        phys: ((base_pa as int) + (va as int) - (base_va as int)) as u64,
                        writable,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    }),
        decreases num_pages - p,
    {
        let page_va = base_va + (p as u64) * 4096u64;
        let page_pa = base_pa + (p as u64) * 4096u64;
        let Some(tr) = arena.lookup_effective(page_va) else {
            return false;
        };
        if tr.phys != page_pa
            || tr.writable != writable
            || tr.executable
            || tr.user
            || tr.pwt
            || tr.pcd
            || tr.global
            || tr.is_huge
        {
            return false;
        }
        proof {
            lemma_aligned_mod_4k(base_va);
            assert(page_va % 4096u64 == 0u64);
            assert((page_va & 0xfffu64) == 0u64) by (bit_vector)
                requires page_va % 4096u64 == 0u64;
            assert forall|va: u64|
                base_va <= va && (va as int) < (base_va as int) + ((p as int) + 1) * 4096 implies
                #[trigger] spec_translate_4level_arena(arena, va) == Some(Translation {
                    phys: ((base_pa as int) + (va as int) - (base_va as int)) as u64,
                    writable,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                }) by {
                if (va as int) >= (page_va as int) {
                    lemma_same_page_translation_offset(arena, page_va, va);
                }
            }
        }
        p += 1;
    }
    true
}

/// Verified Stage 2 Buddy Slab mapper for Core 0 and APs:
/// - Maps `BUDDY_TX_{PUB,SEC,CT}_VMA` (`0x1_6020_0000..0x1_6024_6000`, 70 pages) `RW- | NX`
///   to `tx_slab_pa..+0x46000`.
/// - Leaves the `1,768 KiB` guard `BUDDY_GUARD_VMA..BUDDY_RX_PUB_VMA` (`0x1_6024_6000..0x1_6040_0000`)
///   strictly unmapped.
/// - Maps `BUDDY_RX_{PUB,SEC,CT}_VMA` (`0x1_6040_0000..0x1_6044_6000`, 70 pages) `R-- | NX`
///   to `rx_slab_pa..+0x46000`.
/// - Rejects null, unaligned, `>= MAXPHYADDR`, overlapping TX/RX, kernel-image or arena-PT
///   aliasing, or pre-existing mappings inside the buddy VMA window; preserves `arena.wf()` and
///   every translation outside `BUDDY_TX_*_VMA` and `BUDDY_RX_*_VMA`.
pub fn map_buddy_slabs_checked(
    arena: &mut PageTableArena,
    tx_slab_pa: u64,
    rx_slab_pa: u64,
    kernel_img_start: usize,
    kernel_img_end: usize,
) -> (res: Result<(), MmuError>)
    requires
        old(arena).wf(),
    ensures
        final(arena).wf(),
        final(arena).pml4_base == old(arena).pml4_base,
        final(arena).pool_base == old(arena).pool_base,
        final(arena).max_phys_bits == old(arena).max_phys_bits,
        match res {
            Ok(()) => {
                &&& forall|va: u64|
                    (BUDDY_TX_PUB_VMA as u64) <= va
                        && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va) == Some(Translation {
                            phys: ((tx_slab_pa as int) + (va as int) - (BUDDY_TX_PUB_VMA as int)) as u64,
                            writable: true,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                &&& forall|va: u64|
                    (BUDDY_GUARD_VMA as u64) <= va && va < (BUDDY_RX_PUB_VMA as u64) ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va) == None::<Translation>
                &&& forall|va: u64|
                    (BUDDY_RX_PUB_VMA as u64) <= va
                        && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va) == Some(Translation {
                            phys: ((rx_slab_pa as int) + (va as int) - (BUDDY_RX_PUB_VMA as int)) as u64,
                            writable: false,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                &&& forall|va: u64|
                    !(
                        ((BUDDY_TX_PUB_VMA as u64) <= va
                            && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int))
                        || ((BUDDY_RX_PUB_VMA as u64) <= va
                            && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int))
                    ) ==>
                        #[trigger] spec_translate_4level_arena(final(arena), va)
                            == spec_translate_4level_arena(old(arena), va)
            },
            Err(_) => true,
        },
{
    if tx_slab_pa == 0 || rx_slab_pa == 0 {
        return Err(MmuError::OverlapsNullPage);
    }
    if (tx_slab_pa & 0xfffu64) != 0 || (rx_slab_pa & 0xfffu64) != 0 {
        return Err(MmuError::UnalignedAddress);
    }
    let slab_bytes = BUDDY_SLAB_BYTES as u64;
    let Some(tx_end) = tx_slab_pa.checked_add(slab_bytes) else {
        return Err(MmuError::AddressOverflow);
    };
    let Some(rx_end) = rx_slab_pa.checked_add(slab_bytes) else {
        return Err(MmuError::AddressOverflow);
    };
    let limit = phys_limit_exec(arena.max_phys_bits);
    if tx_end > limit || rx_end > limit {
        return Err(MmuError::PhysOutOfRange);
    }
    if !(tx_end <= rx_slab_pa || rx_end <= tx_slab_pa) {
        return Err(MmuError::OverlapsUnexpectedMapping);
    }
    let img_s = kernel_img_start as u64;
    let img_e = kernel_img_end as u64;
    if (BUDDY_TX_PUB_VMA as u64) < img_e
        && ((BUDDY_RX_PUB_VMA + BUDDY_SLAB_BYTES) as u64) > img_s
    {
        return Err(MmuError::OverlapsKernelImage);
    }
    if (tx_slab_pa < img_e && tx_end > img_s) || (rx_slab_pa < img_e && rx_end > img_s) {
        return Err(MmuError::OverlapsKernelImage);
    }
    let pml4_s = arena.pml4_base;
    let pml4_e = pml4_s + 4096u64;
    let pool_s = arena.pool_base;
    let pool_e = pool_s + (PT_POOL_PAGES as u64) * 4096u64;
    if (tx_slab_pa < pml4_e && tx_end > pml4_s)
        || (rx_slab_pa < pml4_e && rx_end > pml4_s)
        || (tx_slab_pa < pool_e && tx_end > pool_s)
        || (rx_slab_pa < pool_e && rx_end > pool_s)
    {
        return Err(MmuError::OverlapsUnexpectedMapping);
    }

    proof {
        assert((BUDDY_TX_PUB_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
        assert((BUDDY_GUARD_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
        assert((BUDDY_RX_PUB_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
    }
    if !ap_verify_unmapped_range(arena, BUDDY_TX_PUB_VMA as u64, BUDDY_SLAB_PAGES)
        || !ap_verify_unmapped_range(arena, BUDDY_GUARD_VMA as u64, BUDDY_GUARD_PAGES)
        || !ap_verify_unmapped_range(arena, BUDDY_RX_PUB_VMA as u64, BUDDY_SLAB_PAGES)
    {
        return Err(MmuError::OverlapsUnexpectedMapping);
    }

    if let Err(e) = map_contiguous_vma_to_phys(
        arena,
        BUDDY_TX_PUB_VMA as u64,
        tx_slab_pa,
        BUDDY_SLAB_PAGES,
        true,
    ) {
        return Err(e);
    }
    let ghost mid = *arena;
    if let Err(e) = map_contiguous_vma_to_phys(
        arena,
        BUDDY_RX_PUB_VMA as u64,
        rx_slab_pa,
        BUDDY_SLAB_PAGES,
        false,
    ) {
        return Err(e);
    }
    proof {
        assert forall|va: u64|
            (BUDDY_TX_PUB_VMA as u64) <= va
                && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) implies
            #[trigger] spec_translate_4level_arena(arena, va) == Some(Translation {
                phys: ((tx_slab_pa as int) + (va as int) - (BUDDY_TX_PUB_VMA as int)) as u64,
                writable: true,
                executable: false,
                user: false,
                pwt: false,
                pcd: false,
                global: false,
                is_huge: false,
            }) by {
            assert(va < BUDDY_RX_PUB_VMA as u64);
            assert(spec_translate_4level_arena(arena, va) == spec_translate_4level_arena(&mid, va));
        }
        assert forall|va: u64|
            (BUDDY_GUARD_VMA as u64) <= va && va < (BUDDY_RX_PUB_VMA as u64) implies
            #[trigger] spec_translate_4level_arena(arena, va) == None::<Translation> by {
            assert(spec_translate_4level_arena(arena, va) == spec_translate_4level_arena(&mid, va));
            assert(spec_translate_4level_arena(&mid, va) == spec_translate_4level_arena(old(arena), va));
        }
    }
    Ok(())
}

fn check_buddy_config_valid_exec(cfg: &BuddyPodConfig) -> (ok: bool)
    ensures
        ok ==> spec_buddy_config_valid(cfg),
{
    if cfg.num_cores == 0 || cfg.num_cores > MAX_SMP_CORES {
        return false;
    }
    let slab_bytes = BUDDY_SLAB_BYTES as u128;
    let mut c: usize = 0;
    while c < cfg.num_cores
        invariant
            1 <= cfg.num_cores <= MAX_SMP_CORES,
            slab_bytes == BUDDY_SLAB_BYTES as u128,
            0 <= c <= cfg.num_cores,
            forall|k: int| 0 <= k < c as int ==> {
                let s = #[trigger] cfg.slab_phys@[k];
                s != 0
                    && (s & 0xfffu64) == 0
                    && (s as int) + (BUDDY_SLAB_BYTES as int) <= (u64::MAX as int) + 1
            },
        decreases cfg.num_cores - c,
    {
        let s = cfg.slab_phys[c];
        if s == 0 || (s & 0xfffu64) != 0 || (s as u128) + slab_bytes > (u64::MAX as u128) + 1u128 {
            return false;
        }
        c += 1;
    }

    let mut c1: usize = 0;
    while c1 < cfg.num_cores
        invariant
            1 <= cfg.num_cores <= MAX_SMP_CORES,
            slab_bytes == BUDDY_SLAB_BYTES as u128,
            0 <= c1 <= cfg.num_cores,
            forall|k: int| 0 <= k < cfg.num_cores as int ==> {
                let s = #[trigger] cfg.slab_phys@[k];
                s != 0
                    && (s & 0xfffu64) == 0
                    && (s as int) + (BUDDY_SLAB_BYTES as int) <= (u64::MAX as int) + 1
            },
            forall|a: int, b: int|
                0 <= a < c1 as int && 0 <= b < cfg.num_cores as int && a != b ==> (
                    ((#[trigger] cfg.slab_phys@[a]) as int) + (BUDDY_SLAB_BYTES as int)
                        <= (#[trigger] cfg.slab_phys@[b]) as int
                    || (cfg.slab_phys@[b] as int) + (BUDDY_SLAB_BYTES as int)
                        <= cfg.slab_phys@[a] as int
                ),
        decreases cfg.num_cores - c1,
    {
        let s1 = cfg.slab_phys[c1] as u128;
        let e1 = s1 + slab_bytes;
        let mut c2: usize = 0;
        while c2 < cfg.num_cores
            invariant
                1 <= cfg.num_cores <= MAX_SMP_CORES,
                slab_bytes == BUDDY_SLAB_BYTES as u128,
                0 <= c1 < cfg.num_cores,
                0 <= c2 <= cfg.num_cores,
                s1 == cfg.slab_phys@[c1 as int] as u128,
                e1 == s1 + slab_bytes,
                forall|a: int, b: int|
                    0 <= a < c1 as int && 0 <= b < cfg.num_cores as int && a != b ==> (
                        ((#[trigger] cfg.slab_phys@[a]) as int) + (BUDDY_SLAB_BYTES as int)
                            <= (#[trigger] cfg.slab_phys@[b]) as int
                        || (cfg.slab_phys@[b] as int) + (BUDDY_SLAB_BYTES as int)
                            <= cfg.slab_phys@[a] as int
                    ),
                forall|b: int|
                    0 <= b < c2 as int && (c1 as int) != b ==> (
                        (cfg.slab_phys@[c1 as int] as int) + (BUDDY_SLAB_BYTES as int)
                            <= (#[trigger] cfg.slab_phys@[b]) as int
                        || (cfg.slab_phys@[b] as int) + (BUDDY_SLAB_BYTES as int)
                            <= cfg.slab_phys@[c1 as int] as int
                    ),
            decreases cfg.num_cores - c2,
        {
            if c1 != c2 {
                let s2 = cfg.slab_phys[c2] as u128;
                let e2 = s2 + slab_bytes;
                if !(e1 <= s2 || e2 <= s1) {
                    return false;
                }
            }
            c2 += 1;
        }
        c1 += 1;
    }

    if cfg.num_cores % 2 == 1 {
        let d = cfg.standalone_rx_dummy_pa;
        if d == 0 || (d & 0xfffu64) != 0 || (d as u128) + slab_bytes > (u64::MAX as u128) + 1u128 {
            return false;
        }
        let ds = d as u128;
        let de = ds + slab_bytes;
        let mut k: usize = 0;
        while k < cfg.num_cores
            invariant
                1 <= cfg.num_cores <= MAX_SMP_CORES,
                slab_bytes == BUDDY_SLAB_BYTES as u128,
                d == cfg.standalone_rx_dummy_pa,
                ds == d as u128,
                de == ds + slab_bytes,
                0 <= k <= cfg.num_cores,
                forall|j: int| 0 <= j < k as int ==> (
                    ((#[trigger] cfg.slab_phys@[j]) as int) + (BUDDY_SLAB_BYTES as int) <= d as int
                    || (d as int) + (BUDDY_SLAB_BYTES as int) <= cfg.slab_phys@[j] as int
                ),
            decreases cfg.num_cores - k,
        {
            let sk = cfg.slab_phys[k] as u128;
            let ek = sk + slab_bytes;
            if !(ek <= ds || de <= sk) {
                return false;
            }
            k += 1;
        }
    }
    true
}

fn check_one_slab_disjoint_from_meta_exec(
    arenas: &[&PageTableArena],
    slab_base: u64,
    shared_ro_ranges: &[PhysRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        (slab_base & 0xfffu64) == 0,
        (slab_base as int) + (BUDDY_SLAB_BYTES as int) <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
    ensures
        ok ==> forall|pa: u64|
            #[trigger] spec_pa_in_buddy_slab(slab_base, pa) ==> (
                !spec_is_any_arena_pt_frame(arenas@, pa)
                    && !spec_phys_ranges_to_set(shared_ro_ranges@).contains(pa)
                    && !spec_phys_ranges_to_set(mmio_ranges@).contains(pa)
            ),
{
    let s = slab_base as u128;
    let e = s + (BUDDY_SLAB_BYTES as u128);
    let mut k: usize = 0;
    while k < arenas.len()
        invariant
            (slab_base & 0xfffu64) == 0,
            s == slab_base as u128,
            e == s + (BUDDY_SLAB_BYTES as u128),
            (slab_base as int) + (BUDDY_SLAB_BYTES as int) <= (u64::MAX as int) + 1,
            0 <= k <= arenas@.len(),
            forall|j: int| 0 <= j < arenas@.len() ==> (#[trigger] arenas@[j]).wf(),
            forall|j: int, pa: u64|
                0 <= j < k as int && spec_pa_in_buddy_slab(slab_base, pa) ==>
                    !#[trigger] spec_is_arena_pt_frame(arenas@[j], pa),
        decreases arenas@.len() - k,
    {
        let a = arenas[k];
        let pml4_s = a.pml4_base as u128;
        let pml4_e = pml4_s + 4096u128;
        let pool_s = a.pool_base as u128;
        let pool_e = pool_s + (PT_POOL_PAGES as u128) * 4096u128;
        if !(e <= pml4_s || pml4_e <= s) || !(e <= pool_s || pool_e <= s) {
            return false;
        }
        k += 1;
    }

    let mut ri: usize = 0;
    while ri < shared_ro_ranges.len()
        invariant
            (slab_base & 0xfffu64) == 0,
            s == slab_base as u128,
            e == s + (BUDDY_SLAB_BYTES as u128),
            0 <= ri <= shared_ro_ranges@.len(),
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int, pa: u64|
                0 <= i < ri as int && spec_pa_in_buddy_slab(slab_base, pa) ==>
                    !#[trigger] spec_pa_in_phys_range(shared_ro_ranges@[i], pa),
        decreases shared_ro_ranges@.len() - ri,
    {
        let r = shared_ro_ranges[ri];
        let rs = r.start_phys as u128;
        let re = rs + (r.num_pages as u128) * 4096u128;
        if !(e <= rs || re <= s) {
            return false;
        }
        ri += 1;
    }

    let mut mi: usize = 0;
    while mi < mmio_ranges.len()
        invariant
            (slab_base & 0xfffu64) == 0,
            s == slab_base as u128,
            e == s + (BUDDY_SLAB_BYTES as u128),
            0 <= mi <= mmio_ranges@.len(),
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            forall|i: int, pa: u64|
                0 <= i < mi as int && spec_pa_in_buddy_slab(slab_base, pa) ==>
                    !#[trigger] spec_pa_in_phys_range(mmio_ranges@[i], pa),
        decreases mmio_ranges@.len() - mi,
    {
        let r = mmio_ranges[mi];
        let rs = r.start_phys as u128;
        let re = rs + (r.num_pages as u128) * 4096u128;
        if !(e <= rs || re <= s) {
            return false;
        }
        mi += 1;
    }
    true
}

fn check_buddy_slabs_disjoint_from_meta_exec(
    arenas: &[&PageTableArena],
    cfg: &BuddyPodConfig,
    shared_ro_ranges: &[PhysRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        arenas@.len() == cfg.num_cores as int,
        spec_buddy_config_valid(cfg),
        forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
        forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
        forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
    ensures
        ok ==> (
            (forall|owner: int, pa: u64|
                0 <= owner < arenas@.len()
                    && #[trigger] spec_pa_in_buddy_slab(cfg.slab_phys@[owner], pa) ==> (
                    !spec_is_any_arena_pt_frame(arenas@, pa)
                        && !spec_phys_ranges_to_set(shared_ro_ranges@).contains(pa)
                        && !spec_phys_ranges_to_set(mmio_ranges@).contains(pa)
                ))
            && ((cfg.num_cores as int) % 2 == 1 ==>
                forall|pa: u64|
                    #[trigger] spec_pa_in_buddy_slab(cfg.standalone_rx_dummy_pa, pa) ==> (
                        !spec_is_any_arena_pt_frame(arenas@, pa)
                            && !spec_phys_ranges_to_set(shared_ro_ranges@).contains(pa)
                            && !spec_phys_ranges_to_set(mmio_ranges@).contains(pa)
                    ))
        ),
{
    let mut owner: usize = 0;
    while owner < cfg.num_cores
        invariant
            arenas@.len() == cfg.num_cores as int,
            spec_buddy_config_valid(cfg),
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            forall|i: int| 0 <= i < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[i]),
            forall|i: int| 0 <= i < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[i]),
            0 <= owner <= cfg.num_cores,
            forall|o: int, pa: u64|
                0 <= o < owner as int
                    && #[trigger] spec_pa_in_buddy_slab(cfg.slab_phys@[o], pa) ==> (
                    !spec_is_any_arena_pt_frame(arenas@, pa)
                        && !spec_phys_ranges_to_set(shared_ro_ranges@).contains(pa)
                        && !spec_phys_ranges_to_set(mmio_ranges@).contains(pa)
                ),
        decreases cfg.num_cores - owner,
    {
        if !check_one_slab_disjoint_from_meta_exec(arenas, cfg.slab_phys[owner], shared_ro_ranges, mmio_ranges) {
            return false;
        }
        owner += 1;
    }
    if cfg.num_cores % 2 == 1 {
        if !check_one_slab_disjoint_from_meta_exec(arenas, cfg.standalone_rx_dummy_pa, shared_ro_ranges, mmio_ranges) {
            return false;
        }
    }
    true
}

/// Per-leaf buddy exclusivity predicate at 4-level path `(i4, i3, i2, i1)` in `CR3[c]`.
spec fn spec_buddy_leaf_ok(
    cfg: &BuddyPodConfig,
    c: int,
    i4: int,
    i3: int,
    i2: int,
    i1: int,
    pte: u64,
) -> bool {
    let pa = pte & PAGE_MASK;
    let w = (pte & PTE_WRITABLE) != 0;
    let x = (pte & PTE_NX) == 0;
    let pwt = (pte & PTE_PWT) != 0;
    let pcd = (pte & PTE_PCD) != 0;
    let in_tx_vma = i4 == 0 && i3 == 5 && i2 == 257 && 0 <= i1 < 70;
    let in_rx_vma = i4 == 0 && i3 == 5 && i2 == 258 && 0 <= i1 < 70;
    &&& forall|owner: int|
        0 <= owner < cfg.num_cores as int
            && spec_pa_in_buddy_slab(#[trigger] cfg.slab_phys@[owner], pa) ==> {
            &&& !x
            &&& !pwt
            &&& !pcd
            &&& (c == owner ==> in_tx_vma)
            &&& (c != owner ==> (spec_same_pod(c, owner) && !w && in_rx_vma))
        }
    &&& ((cfg.num_cores as int) % 2 == 1 && spec_pa_in_buddy_slab(cfg.standalone_rx_dummy_pa, pa) ==> {
        &&& c == (cfg.num_cores as int) - 1
        &&& !w
        &&& !x
        &&& !pwt
        &&& !pcd
        &&& in_rx_vma
    })
}

fn check_buddy_leaf_exec(
    cfg: &BuddyPodConfig,
    c: usize,
    i4: usize,
    i3: usize,
    i2: usize,
    i1: usize,
    pte: u64,
) -> (ok: bool)
    requires
        spec_buddy_config_valid(cfg),
        c < cfg.num_cores,
    ensures
        ok ==> spec_buddy_leaf_ok(cfg, c as int, i4 as int, i3 as int, i2 as int, i1 as int, pte),
{
    let pa = pte & PAGE_MASK;
    proof { lemma_pte_mask_aligned(pte); }
    let w = (pte & PTE_WRITABLE) != 0;
    let x = (pte & PTE_NX) == 0;
    let pwt = (pte & PTE_PWT) != 0;
    let pcd = (pte & PTE_PCD) != 0;
    let in_tx_vma = i4 == 0 && i3 == 5 && i2 == 257 && i1 < BUDDY_SLAB_PAGES;
    let in_rx_vma = i4 == 0 && i3 == 5 && i2 == 258 && i1 < BUDDY_SLAB_PAGES;
    let slab_bytes = BUDDY_SLAB_BYTES as u128;

    let mut owner: usize = 0;
    while owner < cfg.num_cores
        invariant
            spec_buddy_config_valid(cfg),
            c < cfg.num_cores,
            pa == (pte & PAGE_MASK),
            (pa & 0xfffu64) == 0,
            w == ((pte & PTE_WRITABLE) != 0),
            x == ((pte & PTE_NX) == 0),
            pwt == ((pte & PTE_PWT) != 0),
            pcd == ((pte & PTE_PCD) != 0),
            in_tx_vma == (i4 == 0 && i3 == 5 && i2 == 257 && i1 < 70),
            in_rx_vma == (i4 == 0 && i3 == 5 && i2 == 258 && i1 < 70),
            slab_bytes == BUDDY_SLAB_BYTES as u128,
            0 <= owner <= cfg.num_cores,
            forall|o: int|
                0 <= o < owner as int
                    && spec_pa_in_buddy_slab(#[trigger] cfg.slab_phys@[o], pa) ==> {
                    &&& !x
                    &&& !pwt
                    &&& !pcd
                    &&& ((c as int) == o ==> in_tx_vma)
                    &&& ((c as int) != o ==> (spec_same_pod(c as int, o) && !w && in_rx_vma))
                },
        decreases cfg.num_cores - owner,
    {
        let sb = cfg.slab_phys[owner];
        if sb <= pa && (pa as u128) < (sb as u128) + slab_bytes {
            if x || pwt || pcd {
                return false;
            }
            if c == owner {
                if !in_tx_vma {
                    return false;
                }
            } else if (c / 2) != (owner / 2) || w || !in_rx_vma {
                return false;
            }
        }
        owner += 1;
    }

    if cfg.num_cores % 2 == 1 {
        let db = cfg.standalone_rx_dummy_pa;
        if db <= pa && (pa as u128) < (db as u128) + slab_bytes {
            if c != cfg.num_cores - 1 || w || x || pwt || pcd || !in_rx_vma {
                return false;
            }
        }
    }
    true
}

fn check_core_buddy_leaves_pt(
    arena: &PageTableArena,
    c: usize,
    cfg: &BuddyPodConfig,
    i4: usize,
    i3: usize,
    i2: usize,
    pt_idx: usize,
) -> (ok: bool)
    requires
        arena.wf(),
        spec_buddy_config_valid(cfg),
        c < cfg.num_cores,
        pt_idx < arena.pool_used,
        arena.meta@[pt_idx as int].level == NodeLevel::Pt,
    ensures
        ok ==> forall|i1: int|
            0 <= i1 < PT_ENTRIES
                && (#[trigger] arena.pool@[pt_idx as int].entries@[i1] & PTE_PRESENT) != 0 ==>
                spec_buddy_leaf_ok(
                    cfg,
                    c as int,
                    i4 as int,
                    i3 as int,
                    i2 as int,
                    i1,
                    arena.pool@[pt_idx as int].entries@[i1],
                ),
{
    let mut i1: usize = 0;
    while i1 < PT_ENTRIES
        invariant
            arena.wf(),
            spec_buddy_config_valid(cfg),
            c < cfg.num_cores,
            pt_idx < arena.pool_used,
            0 <= i1 <= PT_ENTRIES,
            forall|j1: int|
                0 <= j1 < i1 as int
                    && (#[trigger] arena.pool@[pt_idx as int].entries@[j1] & PTE_PRESENT) != 0 ==>
                    spec_buddy_leaf_ok(
                        cfg,
                        c as int,
                        i4 as int,
                        i3 as int,
                        i2 as int,
                        j1,
                        arena.pool@[pt_idx as int].entries@[j1],
                    ),
        decreases PT_ENTRIES - i1,
    {
        let pte = arena.pool[pt_idx].entries[i1];
        if (pte & PTE_PRESENT) != 0 {
            if !check_buddy_leaf_exec(cfg, c, i4, i3, i2, i1, pte) {
                return false;
            }
        }
        i1 += 1;
    }
    true
}

fn check_core_buddy_leaves_pd(
    arena: &PageTableArena,
    c: usize,
    cfg: &BuddyPodConfig,
    i4: usize,
    i3: usize,
    pd_idx: usize,
) -> (ok: bool)
    requires
        arena.wf(),
        spec_buddy_config_valid(cfg),
        c < cfg.num_cores,
        pd_idx < arena.pool_used,
        arena.meta@[pd_idx as int].level == NodeLevel::Pd,
    ensures
        ok ==> forall|i2: int, i1: int|
            match #[trigger] spec_pd_leaf(arena, pd_idx as int, i2, i1) {
                Some(pte) => spec_buddy_leaf_ok(cfg, c as int, i4 as int, i3 as int, i2, i1, pte),
                None => true,
            },
{
    let mut i2: usize = 0;
    while i2 < PT_ENTRIES
        invariant
            arena.wf(),
            spec_buddy_config_valid(cfg),
            c < cfg.num_cores,
            pd_idx < arena.pool_used,
            arena.meta@[pd_idx as int].level == NodeLevel::Pd,
            0 <= i2 <= PT_ENTRIES,
            forall|j2: int, i1: int|
                0 <= j2 < i2 as int ==>
                match #[trigger] spec_pd_leaf(arena, pd_idx as int, j2, i1) {
                    Some(pte) => spec_buddy_leaf_ok(cfg, c as int, i4 as int, i3 as int, j2, i1, pte),
                    None => true,
                },
        decreases PT_ENTRIES - i2,
    {
        let e2 = arena.pool[pd_idx].entries[i2];
        if (e2 & PTE_PRESENT) != 0 {
            let pt_idx = arena.resolve_pd_child(pd_idx, i2);
            if !check_core_buddy_leaves_pt(arena, c, cfg, i4, i3, i2, pt_idx) {
                return false;
            }
        }
        i2 += 1;
    }
    true
}

fn check_core_buddy_leaves_pdpt(
    arena: &PageTableArena,
    c: usize,
    cfg: &BuddyPodConfig,
    i4: usize,
    pdpt_idx: usize,
) -> (ok: bool)
    requires
        arena.wf(),
        spec_buddy_config_valid(cfg),
        c < cfg.num_cores,
        pdpt_idx < arena.pool_used,
        arena.meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
    ensures
        ok ==> forall|i3: int, i2: int, i1: int|
            match #[trigger] spec_pdpt_leaf(arena, pdpt_idx as int, i3, i2, i1) {
                Some(pte) => spec_buddy_leaf_ok(cfg, c as int, i4 as int, i3, i2, i1, pte),
                None => true,
            },
{
    let mut i3: usize = 0;
    while i3 < PT_ENTRIES
        invariant
            arena.wf(),
            spec_buddy_config_valid(cfg),
            c < cfg.num_cores,
            pdpt_idx < arena.pool_used,
            arena.meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
            0 <= i3 <= PT_ENTRIES,
            forall|j3: int, i2: int, i1: int|
                0 <= j3 < i3 as int ==>
                match #[trigger] spec_pdpt_leaf(arena, pdpt_idx as int, j3, i2, i1) {
                    Some(pte) => spec_buddy_leaf_ok(cfg, c as int, i4 as int, j3, i2, i1, pte),
                    None => true,
                },
        decreases PT_ENTRIES - i3,
    {
        let e3 = arena.pool[pdpt_idx].entries[i3];
        if (e3 & PTE_PRESENT) != 0 {
            let pd_idx = arena.resolve_pdpt_child(pdpt_idx, i3);
            if !check_core_buddy_leaves_pd(arena, c, cfg, i4, i3, pd_idx) {
                return false;
            }
        }
        i3 += 1;
    }
    true
}

fn check_core_buddy_leaves_pml4(
    arena: &PageTableArena,
    c: usize,
    cfg: &BuddyPodConfig,
) -> (ok: bool)
    requires
        arena.wf(),
        spec_buddy_config_valid(cfg),
        c < cfg.num_cores,
    ensures
        ok ==> forall|i4: int, i3: int, i2: int, i1: int|
            match #[trigger] spec_leaf_entry_at(arena, i4, i3, i2, i1) {
                Some(pte) => spec_buddy_leaf_ok(cfg, c as int, i4, i3, i2, i1, pte),
                None => true,
            },
{
    let mut i4: usize = 0;
    while i4 < 256
        invariant
            arena.wf(),
            spec_buddy_config_valid(cfg),
            c < cfg.num_cores,
            0 <= i4 <= 256,
            forall|j4: int, i3: int, i2: int, i1: int|
                0 <= j4 < i4 as int ==>
                match #[trigger] spec_leaf_entry_at(arena, j4, i3, i2, i1) {
                    Some(pte) => spec_buddy_leaf_ok(cfg, c as int, j4, i3, i2, i1, pte),
                    None => true,
                },
        decreases 256 - i4,
    {
        let e4 = arena.pml4.entries[i4];
        if (e4 & PTE_PRESENT) != 0 {
            let pdpt_idx = arena.resolve_pml4_child(i4);
            if !check_core_buddy_leaves_pdpt(arena, c, cfg, i4, pdpt_idx) {
                return false;
            }
        }
        i4 += 1;
    }
    true
}

/// Executable post-build verifier proving [`spec_buddy_pods_isolated`] across all `1..=64`
/// cores and all `2^48` canonical virtual addresses, discharging the preconditions of
/// [`theorem_smp_buddy_pod_isolation`] (including `(I-1)..(I-5)` + intra-pod single-writer
/// discipline + cross-pod non-aliasing + unmapped `1,768 KiB` guard + PT/RO/MMIO disjointness).
pub fn verify_buddy_pods_isolated_exec(
    arenas: &[&PageTableArena],
    cfg: &BuddyPodConfig,
    shared_ro_ranges: &[PhysRange],
    single_writer_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        forall|c: int| 0 <= c < arenas@.len() ==> (#[trigger] arenas@[c]).wf(),
    ensures
        ok ==> spec_buddy_pods_isolated(
            arenas@,
            cfg,
            spec_phys_ranges_to_set(shared_ro_ranges@),
            spec_sw_ranges_to_seq(single_writer_ranges@),
            spec_phys_ranges_to_set(mmio_ranges@),
        ),
{
    if arenas.len() == 0 || arenas.len() > MAX_SMP_CORES || arenas.len() != cfg.num_cores {
        return false;
    }
    if !check_buddy_config_valid_exec(cfg) {
        return false;
    }
    if !verify_smp_arenas_isolated_exec(arenas, shared_ro_ranges, single_writer_ranges, mmio_ranges) {
        return false;
    }

    // Re-validate `shared_ro_ranges` and `mmio_ranges` alignment/bounds for meta-disjointness check.
    let mut ri: usize = 0;
    while ri < shared_ro_ranges.len()
        invariant
            0 <= ri <= shared_ro_ranges@.len(),
            forall|k: int| 0 <= k < ri as int ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[k]),
        decreases shared_ro_ranges@.len() - ri,
    {
        let r = shared_ro_ranges[ri];
        if (r.start_phys & 0xfffu64) != 0
            || (r.start_phys as u128) + (r.num_pages as u128) * 4096u128 > (u64::MAX as u128) + 1u128
        {
            return false;
        }
        ri += 1;
    }
    let mut mi: usize = 0;
    while mi < mmio_ranges.len()
        invariant
            0 <= mi <= mmio_ranges@.len(),
            forall|k: int| 0 <= k < mi as int ==> spec_phys_range_valid(#[trigger] mmio_ranges@[k]),
        decreases mmio_ranges@.len() - mi,
    {
        let r = mmio_ranges[mi];
        if (r.start_phys & 0xfffu64) != 0
            || (r.start_phys as u128) + (r.num_pages as u128) * 4096u128 > (u64::MAX as u128) + 1u128
        {
            return false;
        }
        mi += 1;
    }
    if !check_buddy_slabs_disjoint_from_meta_exec(arenas, cfg, shared_ro_ranges, mmio_ranges) {
        return false;
    }

    proof {
        assert((BUDDY_TX_PUB_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
        assert((BUDDY_GUARD_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
        assert((BUDDY_RX_PUB_VMA as u64 & 0xfffu64) == 0u64) by (bit_vector);
    }

    let mut c: usize = 0;
    while c < arenas.len()
        invariant
            arenas@.len() == cfg.num_cores as int,
            spec_buddy_config_valid(cfg),
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            (BUDDY_TX_PUB_VMA as u64 & 0xfffu64) == 0u64,
            (BUDDY_GUARD_VMA as u64 & 0xfffu64) == 0u64,
            (BUDDY_RX_PUB_VMA as u64 & 0xfffu64) == 0u64,
            0 <= c <= arenas@.len(),
            forall|k: int, va: u64|
                0 <= k < c as int
                    && (BUDDY_TX_PUB_VMA as u64) <= va
                    && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) ==>
                    #[trigger] spec_translate_4level_arena(arenas@[k], va) == Some(Translation {
                        phys: ((cfg.slab_phys@[k] as int) + (va as int) - (BUDDY_TX_PUB_VMA as int)) as u64,
                        writable: true,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    }),
            forall|k: int, va: u64|
                0 <= k < c as int
                    && (BUDDY_GUARD_VMA as u64) <= va
                    && va < (BUDDY_RX_PUB_VMA as u64) ==>
                    #[trigger] spec_translate_4level_arena(arenas@[k], va) == None::<Translation>,
            forall|k: int, va: u64|
                0 <= k < c as int
                    && (BUDDY_RX_PUB_VMA as u64) <= va
                    && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int) ==>
                    #[trigger] spec_translate_4level_arena(arenas@[k], va) == Some(Translation {
                        phys: ((spec_core_rx_slab_pa(cfg, k) as int) + (va as int) - (BUDDY_RX_PUB_VMA as int)) as u64,
                        writable: false,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    }),
            forall|k: int, i4: int, i3: int, i2: int, i1: int|
                0 <= k < c as int ==>
                match #[trigger] spec_leaf_entry_at(arenas@[k], i4, i3, i2, i1) {
                    Some(pte) => spec_buddy_leaf_ok(cfg, k, i4, i3, i2, i1, pte),
                    None => true,
                },
        decreases arenas@.len() - c,
    {
        let peer = if c % 2 != 1 { c + 1 } else { c - 1 };
        let rx_pa = if peer < cfg.num_cores {
            cfg.slab_phys[peer]
        } else {
            cfg.standalone_rx_dummy_pa
        };
        if !verify_vma_range_maps_to_phys(
            arenas[c],
            BUDDY_TX_PUB_VMA as u64,
            cfg.slab_phys[c],
            BUDDY_SLAB_PAGES,
            true,
        ) {
            return false;
        }
        if !ap_verify_unmapped_range(arenas[c], BUDDY_GUARD_VMA as u64, BUDDY_GUARD_PAGES) {
            return false;
        }
        if !verify_vma_range_maps_to_phys(
            arenas[c],
            BUDDY_RX_PUB_VMA as u64,
            rx_pa,
            BUDDY_SLAB_PAGES,
            false,
        ) {
            return false;
        }
        if !check_core_buddy_leaves_pml4(arenas[c], c, cfg) {
            return false;
        }
        c += 1;
    }

    // Lift leaf-level buddy exclusivity to all 48-bit canonical virtual addresses.
    proof {
        assert forall|k: int, owner: int, va: u64|
            0 <= k < arenas@.len()
                && 0 <= owner < arenas@.len()
                && spec_is_canonical_48(va) implies
                match #[trigger] spec_translate_4level_arena(arenas@[k], va) {
                    Some(tr) => spec_pa_in_buddy_slab(#[trigger] cfg.slab_phys@[owner], tr.phys & PAGE_MASK) ==> {
                        &&& !tr.executable
                        &&& !tr.pwt
                        &&& !tr.pcd
                        &&& (k == owner ==> (
                            (BUDDY_TX_PUB_VMA as u64) <= va
                                && (va as int) < (BUDDY_TX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                        ))
                        &&& (k != owner ==> (
                            spec_same_pod(k, owner)
                                && !tr.writable
                                && (BUDDY_RX_PUB_VMA as u64) <= va
                                && (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                        ))
                    },
                    None => true,
                } by {
            if spec_translate_4level_arena(arenas@[k], va).is_some() {
                lemma_translate_to_leaf_entry(arenas@[k], va);
                lemma_buddy_tx_indices_iff(va);
                lemma_buddy_rx_indices_iff(va);
                let i4 = spec_pml4_idx(va);
                let i3 = spec_pdpt_idx(va);
                let i2 = spec_pd_idx(va);
                let i1 = spec_pt_idx(va);
                let pte = spec_leaf_entry_at(arenas@[k], i4, i3, i2, i1).unwrap();
                assert(spec_buddy_leaf_ok(cfg, k, i4, i3, i2, i1, pte));
            }
        }

        if (cfg.num_cores as int) % 2 == 1 {
            assert forall|k: int, va: u64|
                0 <= k < arenas@.len() && spec_is_canonical_48(va) implies
                    match #[trigger] spec_translate_4level_arena(arenas@[k], va) {
                        Some(tr) => spec_pa_in_buddy_slab(cfg.standalone_rx_dummy_pa, tr.phys & PAGE_MASK) ==> {
                            &&& k == arenas@.len() - 1
                            &&& !tr.writable
                            &&& !tr.executable
                            &&& !tr.pwt
                            &&& !tr.pcd
                            &&& (BUDDY_RX_PUB_VMA as u64) <= va
                            &&& (va as int) < (BUDDY_RX_PUB_VMA as int) + (BUDDY_SLAB_BYTES as int)
                        },
                        None => true,
                    } by {
                if spec_translate_4level_arena(arenas@[k], va).is_some() {
                    lemma_translate_to_leaf_entry(arenas@[k], va);
                    lemma_buddy_rx_indices_iff(va);
                    let i4 = spec_pml4_idx(va);
                    let i3 = spec_pdpt_idx(va);
                    let i2 = spec_pd_idx(va);
                    let i1 = spec_pt_idx(va);
                    let pte = spec_leaf_entry_at(arenas@[k], i4, i3, i2, i1).unwrap();
                    assert(spec_buddy_leaf_ok(cfg, k, i4, i3, i2, i1, pte));
                }
            }
        }
    }
    true
}

// ============================================================================
// Stage 2.5 Pod Key-Vault Privilege Separation (`--features pod-vault`)
// ============================================================================

/// Maximum number of contiguous NIC/MMIO/network-parser VMA ranges unmapped on Vault Cores.
pub const MAX_POD_VAULT_UNMAPPED_RANGES: usize = 8;

/// Contiguous 4 KiB-aligned virtual memory range `[start_va, start_va + num_pages * 4096)`.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VmaRange {
    pub start_va: u64,
    pub num_pages: usize,
}

/// Hardware-MMU Pod Key-Vault privilege-separation configuration (`--features pod-vault`).
///
/// Requires `num_cores >= 2` and `num_cores % 2 == 0` (paired pods `(2p, 2p + 1)`):
/// - **Frontend Core `2p`**: `[vault_page_va .. +4096)` (`LIVE_TLS_CFG + 0x2000`) is UNMAPPED!
/// - **Vault Core `2p + 1`**: `[vault_page_va .. +4096)` is mapped `RW- | NX` (private RAM),
///   while every range in `nic_unmapped_ranges[0..num_nic_ranges]` (`MMIO_NOTIFY_BASE`,
///   `MMIO_ISR_BASE`, `LIVE_NET`, `BUFFERS`, `RX_QUEUE_MEM`, `TX_QUEUE_MEM`, `SG_TX_HDRS`)
///   is UNMAPPED!
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PodVaultConfig {
    pub vault_page_va: u64,
    pub nic_unmapped_ranges: [VmaRange; MAX_POD_VAULT_UNMAPPED_RANGES],
    pub num_nic_ranges: usize,
}

/// Valid 4 KiB-aligned canonical-lower virtual address range.
pub open spec fn spec_vma_range_valid(r: VmaRange) -> bool {
    (r.start_va & 0xfffu64) == 0
        && (r.start_va as int) + (r.num_pages as int) * 4096 <= CANONICAL_LOWER_LIMIT as int
}

/// Valid [`PodVaultConfig`] (aligned canonical `vault_page_va` and aligned canonical NIC ranges).
pub open spec fn spec_pod_vault_config_valid(pv: &PodVaultConfig) -> bool {
    &&& pv.vault_page_va != 0
    &&& (pv.vault_page_va & 0xfffu64) == 0
    &&& (pv.vault_page_va as int) + 4096 <= CANONICAL_LOWER_LIMIT as int
    &&& pv.num_nic_ranges <= MAX_POD_VAULT_UNMAPPED_RANGES
    &&& forall|i: int| 0 <= i < pv.num_nic_ranges as int ==>
        spec_vma_range_valid(#[trigger] pv.nic_unmapped_ranges@[i])
}

/// Master Stage 2.5 Pod Key-Vault hardware-MMU isolation specification, composed cleanly on top
/// of [`spec_buddy_pods_isolated`] and [`spec_smp_arenas_isolated`] `(I-1)..(I-5)`:
///
/// - `(PV-1)` Even core count `>= 2` (at least one `(Frontend 2p, Vault 2p + 1)` pod).
/// - `(PV-2)` Frontend Key-Vault Unmapping: on every Frontend Core `c = 2p`, every byte in
///   `[pv.vault_page_va .. +4096)` translates to `None` (hardware `#PF` on any vault access).
/// - `(PV-3)` Vault Key-Vault Mapping & Private-Frame Isolation: on every Vault Core `c = 2p + 1`,
///   `[pv.vault_page_va .. +4096)` translates `RW- | NX` (write-back, supervisor-only, non-huge)
///   to a core-private RAM frame (so by `(I-5)` NO other core maps that physical vault frame at
///   ANY canonical VMA!).
/// - `(PV-4)` Vault NIC/MMIO/Network-Parser Unmapping: on every Vault Core `c = 2p + 1`, every
///   byte in every `pv.nic_unmapped_ranges[0..pv.num_nic_ranges]` translates to `None`.
pub open spec fn spec_pod_vault_isolated(
    arenas: Seq<&PageTableArena>,
    buddy_cfg: &BuddyPodConfig,
    pv: &PodVaultConfig,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
) -> bool {
    &&& spec_buddy_pods_isolated(arenas, buddy_cfg, shared_ro_frames, single_writer_frames, mmio_frames)
    &&& arenas.len() >= 2
    &&& arenas.len() % 2 == 0
    &&& spec_pod_vault_config_valid(pv)
    // (PV-2) Frontend Core `2p`: vault page strictly unmapped
    &&& forall|c: int, va: u64|
        0 <= c < arenas.len()
            && c % 2 == 0
            && pv.vault_page_va <= va
            && (va as int) < (pv.vault_page_va as int) + 4096 ==>
            #[trigger] spec_translate_4level_arena(arenas[c], va) == None::<Translation>
    // (PV-3) Vault Core `2p + 1`: vault page mapped RW- | NX to a core-private frame
    &&& forall|c: int, va: u64|
        0 <= c < arenas.len()
            && c % 2 == 1
            && pv.vault_page_va <= va
            && (va as int) < (pv.vault_page_va as int) + 4096 ==>
            match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => {
                    &&& tr.writable
                    &&& !tr.executable
                    &&& !tr.user
                    &&& !tr.pwt
                    &&& !tr.pcd
                    &&& !tr.global
                    &&& !tr.is_huge
                    &&& spec_is_private_frame(
                        shared_ro_frames,
                        single_writer_frames,
                        mmio_frames,
                        tr.phys & PAGE_MASK,
                    )
                },
                None => false,
            }
    // (PV-4) Vault Core `2p + 1`: all NIC/MMIO/network-parser VMA ranges strictly unmapped
    &&& forall|c: int, ri: int, va: u64|
        0 <= c < arenas.len()
            && c % 2 == 1
            && 0 <= ri < pv.num_nic_ranges as int
            && (#[trigger] pv.nic_unmapped_ranges@[ri]).start_va <= va
            && (va as int) < (pv.nic_unmapped_ranges@[ri].start_va as int)
                + (pv.nic_unmapped_ranges@[ri].num_pages as int) * 4096 ==>
            #[trigger] spec_translate_4level_arena(arenas[c], va) == None::<Translation>
}

/// Master Theorem: Stage 2.5 Hardware-MMU Pod Key-Vault Privilege Separation.
///
/// Proves that across all paired `(Frontend 2p, Vault 2p + 1)` pods:
/// 1. All `(I-1)..(I-5)` and Buddy-Pod isolation invariants hold;
/// 2. Every Frontend Core `2p` has `[vault_page_va .. +4096)` unmapped AND maps ZERO
///    canonical VMAs to ANY Vault Core `2q + 1`'s physical `LongTermKeyVault` frame;
/// 3. Every Vault Core `2p + 1` has `vault_page_va` mapped `RW- | NX` and has EVERY NIC/MMIO
///    and network-parser VMA range (`MMIO_NOTIFY_BASE`, `MMIO_ISR_BASE`, `LIVE_NET`, `BUFFERS`,
///    `RX_QUEUE_MEM`, `TX_QUEUE_MEM`, `SG_TX_HDRS`) strictly unmapped.
pub proof fn theorem_smp_pod_vault_isolation(
    arenas: Seq<&PageTableArena>,
    buddy_cfg: &BuddyPodConfig,
    pv: &PodVaultConfig,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
)
    requires
        spec_pod_vault_isolated(arenas, buddy_cfg, pv, shared_ro_frames, single_writer_frames, mmio_frames),
    ensures
        // 1. Frontend Core `2p` cannot access `vault_page_va`
        forall|c: int, va: u64|
            0 <= c < arenas.len()
                && c % 2 == 0
                && pv.vault_page_va <= va
                && (va as int) < (pv.vault_page_va as int) + 4096 ==>
                #[trigger] spec_translate_4level_arena(arenas[c], va) == None::<Translation>,
        // 2. NO other core `c != v` (in particular NO Frontend Core `2p`) maps Vault Core `v`'s
        //    physical `LongTermKeyVault` frame at ANY of the `2^48` canonical VMAs!
        forall|c: int, v: int, va_other: u64|
            0 <= c < arenas.len()
                && 0 <= v < arenas.len()
                && v % 2 == 1
                && c != v
                && spec_is_canonical_48(va_other) ==>
                match (
                    #[trigger] spec_translate_4level_arena(arenas[c], va_other),
                    #[trigger] spec_translate_4level_arena(arenas[v], pv.vault_page_va),
                ) {
                    (Some(tr_c), Some(tr_v)) => (tr_c.phys & PAGE_MASK) != (tr_v.phys & PAGE_MASK),
                    _ => true,
                },
        // 3. Vault Core `2p + 1` has every NIC/MMIO/network-parser VMA range unmapped
        forall|c: int, ri: int, va: u64|
            0 <= c < arenas.len()
                && c % 2 == 1
                && 0 <= ri < pv.num_nic_ranges as int
                && (#[trigger] pv.nic_unmapped_ranges@[ri]).start_va <= va
                && (va as int) < (pv.nic_unmapped_ranges@[ri].start_va as int)
                    + (pv.nic_unmapped_ranges@[ri].num_pages as int) * 4096 ==>
                #[trigger] spec_translate_4level_arena(arenas[c], va) == None::<Translation>,
{
    theorem_smp_buddy_pod_isolation(arenas, buddy_cfg, shared_ro_frames, single_writer_frames, mmio_frames);
    assert forall|c: int, v: int, va_other: u64|
        0 <= c < arenas.len()
            && 0 <= v < arenas.len()
            && v % 2 == 1
            && c != v
            && spec_is_canonical_48(va_other) implies
            match (
                #[trigger] spec_translate_4level_arena(arenas[c], va_other),
                #[trigger] spec_translate_4level_arena(arenas[v], pv.vault_page_va),
            ) {
                (Some(tr_c), Some(tr_v)) => (tr_c.phys & PAGE_MASK) != (tr_v.phys & PAGE_MASK),
                _ => true,
            } by {
        match (
            spec_translate_4level_arena(arenas[c], va_other),
            spec_translate_4level_arena(arenas[v], pv.vault_page_va),
        ) {
            (Some(tr_c), Some(tr_v)) => {
                if (tr_c.phys & PAGE_MASK) == (tr_v.phys & PAGE_MASK) {
                    assert(spec_is_canonical_48(pv.vault_page_va));
                    let pa = tr_v.phys & PAGE_MASK;
                    assert(spec_is_private_frame(shared_ro_frames, single_writer_frames, mmio_frames, pa));
                    if c < v {
                        assert(
                            shared_ro_frames.contains(pa)
                                || (exists|k: int|
                                        0 <= k < single_writer_frames.len()
                                            && (#[trigger] single_writer_frames[k]).1 == pa)
                                || mmio_frames.contains(pa)
                        );
                    } else {
                        assert(v < c);
                        assert(
                            shared_ro_frames.contains(pa)
                                || (exists|k: int|
                                        0 <= k < single_writer_frames.len()
                                            && (#[trigger] single_writer_frames[k]).1 == pa)
                                || mmio_frames.contains(pa)
                        );
                    }
                    assert(false);
                }
            },
            _ => {},
        }
    }
}

/// Executable post-build verifier proving [`spec_pod_vault_isolated`] across all paired
/// `(Frontend 2p, Vault 2p + 1)` pods at runtime before locking `ARENA` and releasing APs,
/// discharging the preconditions of [`theorem_smp_pod_vault_isolation`].
#[allow(clippy::manual_is_multiple_of)]
pub fn verify_pod_vault_isolated_exec(
    arenas: &[&PageTableArena],
    buddy_cfg: &BuddyPodConfig,
    pv: &PodVaultConfig,
    shared_ro_ranges: &[PhysRange],
    single_writer_ranges: &[SingleWriterRange],
    mmio_ranges: &[PhysRange],
) -> (ok: bool)
    requires
        forall|c: int| 0 <= c < arenas@.len() ==> (#[trigger] arenas@[c]).wf(),
    ensures
        ok ==> spec_pod_vault_isolated(
            arenas@,
            buddy_cfg,
            pv,
            spec_phys_ranges_to_set(shared_ro_ranges@),
            spec_sw_ranges_to_seq(single_writer_ranges@),
            spec_phys_ranges_to_set(mmio_ranges@),
        ),
{
    if arenas.len() < 2 || arenas.len() % 2 != 0 {
        return false;
    }
    if pv.vault_page_va == 0
        || (pv.vault_page_va & 0xfffu64) != 0
        || (pv.vault_page_va as u128) + 4096u128 > (CANONICAL_LOWER_LIMIT as u128)
        || pv.num_nic_ranges > MAX_POD_VAULT_UNMAPPED_RANGES
    {
        return false;
    }
    let mut ri: usize = 0;
    while ri < pv.num_nic_ranges
        invariant
            pv.num_nic_ranges <= MAX_POD_VAULT_UNMAPPED_RANGES,
            0 <= ri <= pv.num_nic_ranges,
            forall|k: int| 0 <= k < ri as int ==> spec_vma_range_valid(#[trigger] pv.nic_unmapped_ranges@[k]),
        decreases pv.num_nic_ranges - ri,
    {
        let r = pv.nic_unmapped_ranges[ri];
        if (r.start_va & 0xfffu64) != 0
            || (r.start_va as u128) + (r.num_pages as u128) * 4096u128
                > (CANONICAL_LOWER_LIMIT as u128)
        {
            return false;
        }
        ri += 1;
    }

    if !verify_buddy_pods_isolated_exec(
        arenas,
        buddy_cfg,
        shared_ro_ranges,
        single_writer_ranges,
        mmio_ranges,
    ) {
        return false;
    }

    let mut sri: usize = 0;
    while sri < shared_ro_ranges.len()
        invariant
            0 <= sri <= shared_ro_ranges@.len(),
            forall|k: int| 0 <= k < sri as int ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[k]),
        decreases shared_ro_ranges@.len() - sri,
    {
        let r = shared_ro_ranges[sri];
        if (r.start_phys & 0xfffu64) != 0
            || (r.start_phys as u128) + (r.num_pages as u128) * 4096u128 > (u64::MAX as u128) + 1u128
        {
            return false;
        }
        sri += 1;
    }
    let mut swi: usize = 0;
    while swi < single_writer_ranges.len()
        invariant
            0 <= swi <= single_writer_ranges@.len(),
            forall|k: int| 0 <= k < swi as int ==>
                (#[trigger] single_writer_ranges@[k].start_phys & 0xfffu64) == 0
                    && (single_writer_ranges@[k].start_phys as int)
                        + (single_writer_ranges@[k].num_pages as int) * 4096
                        <= (u64::MAX as int) + 1,
        decreases single_writer_ranges@.len() - swi,
    {
        let r = single_writer_ranges[swi];
        if (r.start_phys & 0xfffu64) != 0
            || (r.start_phys as u128) + (r.num_pages as u128) * 4096u128 > (u64::MAX as u128) + 1u128
        {
            return false;
        }
        swi += 1;
    }
    let mut mmi: usize = 0;
    while mmi < mmio_ranges.len()
        invariant
            0 <= mmi <= mmio_ranges@.len(),
            forall|k: int| 0 <= k < mmi as int ==> spec_phys_range_valid(#[trigger] mmio_ranges@[k]),
        decreases mmio_ranges@.len() - mmi,
    {
        let r = mmio_ranges[mmi];
        if (r.start_phys & 0xfffu64) != 0
            || (r.start_phys as u128) + (r.num_pages as u128) * 4096u128 > (u64::MAX as u128) + 1u128
        {
            return false;
        }
        mmi += 1;
    }

    let mut c: usize = 0;
    while c < arenas.len()
        invariant
            arenas@.len() >= 2,
            arenas@.len() % 2 == 0,
            spec_pod_vault_config_valid(pv),
            forall|k: int| 0 <= k < arenas@.len() ==> (#[trigger] arenas@[k]).wf(),
            forall|k: int| 0 <= k < shared_ro_ranges@.len() ==> spec_phys_range_valid(#[trigger] shared_ro_ranges@[k]),
            forall|k: int| 0 <= k < single_writer_ranges@.len() ==>
                (#[trigger] single_writer_ranges@[k].start_phys & 0xfffu64) == 0
                    && (single_writer_ranges@[k].start_phys as int)
                        + (single_writer_ranges@[k].num_pages as int) * 4096
                        <= (u64::MAX as int) + 1,
            forall|k: int| 0 <= k < mmio_ranges@.len() ==> spec_phys_range_valid(#[trigger] mmio_ranges@[k]),
            0 <= c <= arenas@.len(),
            forall|k: int, va: u64|
                0 <= k < c as int
                    && k % 2 == 0
                    && pv.vault_page_va <= va
                    && (va as int) < (pv.vault_page_va as int) + 4096 ==>
                    #[trigger] spec_translate_4level_arena(arenas@[k], va) == None::<Translation>,
            forall|k: int, va: u64|
                0 <= k < c as int
                    && k % 2 == 1
                    && pv.vault_page_va <= va
                    && (va as int) < (pv.vault_page_va as int) + 4096 ==>
                    match #[trigger] spec_translate_4level_arena(arenas@[k], va) {
                        Some(tr) => {
                            &&& tr.writable
                            &&& !tr.executable
                            &&& !tr.user
                            &&& !tr.pwt
                            &&& !tr.pcd
                            &&& !tr.global
                            &&& !tr.is_huge
                            &&& spec_is_private_frame(
                                spec_phys_ranges_to_set(shared_ro_ranges@),
                                spec_sw_ranges_to_seq(single_writer_ranges@),
                                spec_phys_ranges_to_set(mmio_ranges@),
                                tr.phys & PAGE_MASK,
                            )
                        },
                        None => false,
                    },
            forall|k: int, idx: int, va: u64|
                0 <= k < c as int
                    && k % 2 == 1
                    && 0 <= idx < pv.num_nic_ranges as int
                    && (#[trigger] pv.nic_unmapped_ranges@[idx]).start_va <= va
                    && (va as int) < (pv.nic_unmapped_ranges@[idx].start_va as int)
                        + (pv.nic_unmapped_ranges@[idx].num_pages as int) * 4096 ==>
                    #[trigger] spec_translate_4level_arena(arenas@[k], va) == None::<Translation>,
        decreases arenas@.len() - c,
    {
        if c % 2 == 0 {
            if !ap_verify_unmapped_range(arenas[c], pv.vault_page_va, 1) {
                return false;
            }
        } else {
            let Some(tr) = arenas[c].lookup_effective(pv.vault_page_va) else {
                return false;
            };
            if !tr.writable
                || tr.executable
                || tr.user
                || tr.pwt
                || tr.pcd
                || tr.global
                || tr.is_huge
            {
                return false;
            }
            let vault_pa = tr.phys & PAGE_MASK;
            proof { lemma_pte_mask_aligned(tr.phys); }
            let in_ro = pa_in_phys_ranges_exec(shared_ro_ranges, vault_pa);
            let (_, in_sw) = check_pa_single_writer_exec(single_writer_ranges, c, vault_pa, false, false);
            let in_mmio = pa_in_phys_ranges_exec(mmio_ranges, vault_pa);
            if in_ro || in_sw || in_mmio {
                return false;
            }
            proof {
                assert forall|va: u64|
                    pv.vault_page_va <= va && (va as int) < (pv.vault_page_va as int) + 4096 implies
                    match #[trigger] spec_translate_4level_arena(arenas@[c as int], va) {
                        Some(tr_va) => {
                            &&& tr_va.writable
                            &&& !tr_va.executable
                            &&& !tr_va.user
                            &&& !tr_va.pwt
                            &&& !tr_va.pcd
                            &&& !tr_va.global
                            &&& !tr_va.is_huge
                            &&& spec_is_private_frame(
                                spec_phys_ranges_to_set(shared_ro_ranges@),
                                spec_sw_ranges_to_seq(single_writer_ranges@),
                                spec_phys_ranges_to_set(mmio_ranges@),
                                tr_va.phys & PAGE_MASK,
                            )
                        },
                        None => false,
                    } by {
                    lemma_same_page_translation_offset(arenas@[c as int], pv.vault_page_va, va);
                    let tr_va = spec_translate_4level_arena(arenas@[c as int], va).unwrap();
                    let off = (va - pv.vault_page_va) as u64;
                    assert(tr.phys == vault_pa && vault_pa < (1u64 << 52u64)) by {
                        lemma_aligned_mod_4k(pv.vault_page_va);
                        assert((pv.vault_page_va & 0xfffu64) == 0u64);
                        lemma_translate_to_leaf_entry(arenas@[c as int], pv.vault_page_va);
                        let pte = spec_leaf_entry_at(
                            arenas@[c as int],
                            spec_pml4_idx(pv.vault_page_va),
                            spec_pdpt_idx(pv.vault_page_va),
                            spec_pd_idx(pv.vault_page_va),
                            spec_pt_idx(pv.vault_page_va),
                        ).unwrap();
                        let p = pte & PAGE_MASK;
                        assert((p & PAGE_MASK) == p && p < (1u64 << 52u64) && (p | 0u64) == p) by (bit_vector)
                            requires p == (pte & PAGE_MASK);
                        assert(tr.phys == (p | 0u64));
                    }
                    lemma_or_eq_add_4k(vault_pa, off);
                    lemma_phys_or_off_mask(vault_pa, off);
                    assert((tr_va.phys & PAGE_MASK) == vault_pa);
                }
            }

            let mut idx: usize = 0;
            while idx < pv.num_nic_ranges
                invariant
                    0 <= c < arenas@.len(),
                    arenas@[c as int].wf(),
                    spec_pod_vault_config_valid(pv),
                    0 <= idx <= pv.num_nic_ranges,
                    forall|j: int, va: u64|
                        0 <= j < idx as int
                            && (#[trigger] pv.nic_unmapped_ranges@[j]).start_va <= va
                            && (va as int) < (pv.nic_unmapped_ranges@[j].start_va as int)
                                + (pv.nic_unmapped_ranges@[j].num_pages as int) * 4096 ==>
                            #[trigger] spec_translate_4level_arena(arenas@[c as int], va) == None::<Translation>,
                decreases pv.num_nic_ranges - idx,
            {
                let r = pv.nic_unmapped_ranges[idx];
                if !ap_verify_unmapped_range(arenas[c], r.start_va, r.num_pages) {
                    return false;
                }
                idx += 1;
            }
        }
        c += 1;
    }
    true
}

} // verus!
