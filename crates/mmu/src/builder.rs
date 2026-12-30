//! Verified 4-level `x86_64` `W^X` page-table arena and kernel layout builder.
//!
//! Zero heap, zero `unsafe`, zero `assume`/`admit`, zero `external_body`, zero
//! `broadcast use`. The arena holds `PML4` and `PT_POOL` inline so the kernel
//! places it directly in `.bss` as a single `const`-initialized static.

use vstd::prelude::*;

use crate::walk::*;

verus! {

/// Maximum number of PE32+ sections accepted by [`PageTableArena::build_kernel_page_tables`].
pub const MAX_PE_SECTIONS: usize = 64;

/// Maximum number of entries in `mapped_ranges` (1 header span + `MAX_PE_SECTIONS`).
const MAX_MAPPED_RANGES: usize = MAX_PE_SECTIONS + 1;

/// Validated description of one non-empty or empty PE32+ section in memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PeSectionSpec {
    pub start: usize,
    pub len: usize,
    pub is_exec: bool,
    pub is_write: bool,
}

/// Complete kernel memory layout passed from the thin PE-parsing shim in `crates/kernel`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KernelMemoryLayout {
    pub image_base: usize,
    pub headers_len: usize,
    pub k_guard: usize,
    pub k_stack_usable_start: usize,
    pub k_stack_usable_pages: usize,
    pub k_home_page: usize,
    pub k_top_guard: usize,
    pub df_guard: usize,
    pub df_stack_usable_start: usize,
    pub df_stack_usable_pages: usize,
    pub code_anchor: usize,
    pub content_start: usize,
    pub content_len: usize,
}

/// Page counts and bounding span produced by [`PageTableArena::build_kernel_page_tables`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BuildSummary {
    pub image_start: usize,
    pub image_end: usize,
    pub rx_pages: usize,
    pub ro_pages: usize,
    pub rw_pages: usize,
    pub pool_used: usize,
}

/// 4-level `x86_64` page-table arena stored directly in `.bss` (`0` heap allocations).
pub struct PageTableArena {
    pub pml4: PageTable,
    pub pool: [PageTable; PT_POOL_PAGES],
    pub pool_used: usize,
    pub pml4_base: u64,
    pub pool_base: u64,
    pub max_phys_bits: u8,
    pub meta: Ghost<Seq<ParentRef>>,
}

/// Convenience spec wrapper calling [`spec_translate_4level`] on an arena.
pub open spec fn spec_translate_4level_arena(
    arena: &PageTableArena,
    vaddr: u64,
) -> Option<Translation> {
    spec_translate_4level(
        &arena.pml4,
        &arena.pool,
        arena.pool_base,
        arena.pool_used as int,
        vaddr,
    )
}

/// Exact leaf PTE flags emitted for a PE section (`R-X`, `RW- | NX`, or `R--`).
/// Pre-sets `PTE_ACCESSED` on all leaves and `PTE_DIRTY` on writable leaves so hardware
/// page walks perform zero writes to `ARENA` (Intel SDM Vol. 3A §4.8).
pub open spec fn spec_flags_for_section(is_exec: bool, is_write: bool) -> u64 {
    if is_exec {
        PTE_PRESENT | PTE_ACCESSED
    } else if is_write {
        PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX
    } else {
        PTE_PRESENT | PTE_ACCESSED | PTE_NX
    }
}

/// Exact leaf PTE flags emitted for `MMIO_NOTIFY_BASE` (pre-setting `PTE_ACCESSED | PTE_DIRTY`).
pub open spec fn spec_notify_flags(uncacheable: bool) -> u64 {
    if uncacheable {
        PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX
    } else {
        PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX
    }
}

/// Exact leaf PTE flags emitted for `MMIO_ISR_BASE` (read-only, non-executable,
/// supervisor-only; pre-setting `PTE_ACCESSED` with NO `PTE_WRITABLE` and NO `PTE_DIRTY`,
/// since Virtio ISR status is read-to-clear).
pub open spec fn spec_isr_flags(uncacheable: bool) -> u64 {
    if uncacheable {
        PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX
    } else {
        PTE_PRESENT | PTE_ACCESSED | PTE_NX
    }
}

/// True iff the 4 KiB page containing `va` lies inside `[start, start + page_ceil(len))`.
pub open spec fn spec_page_in_range(va: u64, start: int, len: int) -> bool {
    let page_end = ((start + len + 4095) / 4096) * 4096;
    len > 0 && start <= (va as int) && (va as int) < page_end
}

/// Helper: decode `spec_flags_for_section` for non-RWX sections.
proof fn lemma_section_flags_decode(is_exec: bool, is_write: bool)
    requires
        !(is_exec && is_write),
    ensures
        ({
            let flags = spec_flags_for_section(is_exec, is_write);
            &&& spec_valid_leaf_flags(flags)
            &&& ((flags & PTE_WRITABLE) != 0) == is_write
            &&& ((flags & PTE_NX) == 0) == is_exec
            &&& (flags & PTE_PWT) == 0
            &&& (flags & PTE_PCD) == 0
        }),
{
    lemma_fixed_leaf_flags();
    assert((0x8000_0000_0000_0021u64 & 0x8u64) == 0u64
        && (0x8000_0000_0000_0021u64 & 0x10u64) == 0u64
        && (0x8000_0000_0000_0021u64 & 0x2u64) == 0u64
        && (0x8000_0000_0000_0021u64 & 0x8000_0000_0000_0000u64) != 0u64) by (bit_vector);
    assert((0x21u64 & 0x8u64) == 0u64
        && (0x21u64 & 0x10u64) == 0u64
        && (0x21u64 & 0x2u64) == 0u64
        && (0x21u64 & 0x8000_0000_0000_0000u64) == 0u64) by (bit_vector);
    assert((0x1u64 | 0x20u64 | 0x8000_0000_0000_0000u64) == 0x8000_0000_0000_0021u64) by (bit_vector);
    assert((0x1u64 | 0x20u64) == 0x21u64) by (bit_vector);
}

/// Private spec: PE headers translate identity `R--`.
spec fn spec_hdrs_mapped(arena: &PageTableArena, layout: &KernelMemoryLayout) -> bool {
    forall|va: u64|
        #[trigger] spec_page_in_range(va, layout.image_base as int, layout.headers_len as int) ==>
            spec_translate_4level_arena(arena, va) == Some(Translation {
                phys: va,
                writable: false,
                executable: false,
                user: false,
                pwt: false,
                pcd: false,
                global: false,
                is_huge: false,
            })
}

/// Private spec: non-empty sections `0..count` translate identity with exact section flags
/// and non-writable sections avoid `0x0` and all 3 stack guard pages.
spec fn spec_secs_mapped(
    arena: &PageTableArena,
    layout: &KernelMemoryLayout,
    sections: &[PeSectionSpec],
    count: int,
) -> bool {
    forall|k: int, va: u64|
        0 <= k < count
            && sections@[k].len > 0
            && #[trigger] spec_page_in_range(
                va,
                sections@[k].start as int,
                sections@[k].len as int,
            ) ==> (
                (va & !0xfffu64) != 0u64
                && (!sections@[k].is_write ==> (
                    (va & !0xfffu64) != layout.k_guard as u64
                    && (va & !0xfffu64) != layout.k_top_guard as u64
                    && (va & !0xfffu64) != layout.df_guard as u64
                ))
                && spec_translate_4level_arena(arena, va) == Some(Translation {
                    phys: va,
                    writable: (spec_flags_for_section(
                        sections@[k].is_exec,
                        sections@[k].is_write,
                    ) & PTE_WRITABLE) != 0,
                    executable: (spec_flags_for_section(
                        sections@[k].is_exec,
                        sections@[k].is_write,
                    ) & PTE_NX) == 0,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                })
            )
}

/// Helper: preserve PE header & prior section translation invariants across mapping one
/// disjoint non-empty section `[ms, me)`.
proof fn lemma_preserve_pe_invariants(
    pre_arena: &PageTableArena,
    post_arena: &PageTableArena,
    layout: &KernelMemoryLayout,
    sections: &[PeSectionSpec],
    i: int,
    ms: usize,
    me: usize,
    mapped_starts: Seq<usize>,
    mapped_ends: Seq<usize>,
    sec_to_map: Seq<int>,
    mapped_count: int,
)
    requires
        0 <= i < sections@.len(),
        sections@[i].len > 0,
        !(sections@[i].is_exec && sections@[i].is_write),
        ms == sections@[i].start,
        me as int == (((sections@[i].start as int + sections@[i].len as int + 4095) / 4096) * 4096),
        ms < me,
        (ms & 0xfffusize) == 0,
        (me & 0xfffusize) == 0,
        ms >= layout.image_base,
        layout.image_base >= 4096,
        layout.headers_len > 0,
        layout.k_guard != 0 && (layout.k_guard & 0xfffusize) == 0,
        layout.k_top_guard != 0 && (layout.k_top_guard & 0xfffusize) == 0,
        layout.df_guard != 0 && (layout.df_guard & 0xfffusize) == 0,
        !sections@[i].is_write ==> (
            (layout.k_guard < ms || layout.k_guard >= me)
            && (layout.k_top_guard < ms || layout.k_top_guard >= me)
            && (layout.df_guard < ms || layout.df_guard >= me)
        ),
        mapped_count >= 1,
        mapped_starts.len() >= mapped_count,
        mapped_ends.len() >= mapped_count,
        sec_to_map.len() == i,
        mapped_starts[0] == layout.image_base,
        mapped_ends[0] as int
            == (((layout.image_base as int + layout.headers_len as int + 4095) / 4096) * 4096),
        forall|m: int| 0 <= m < mapped_count ==> me <= mapped_starts[m] || ms >= mapped_ends[m],
        forall|k: int| 0 <= k < i && (#[trigger] sections@[k]).len > 0 ==> (
            1 <= sec_to_map[k] < mapped_count
            && mapped_starts[sec_to_map[k]] == sections@[k].start
            && mapped_ends[sec_to_map[k]] as int
                == (((sections@[k].start as int + sections@[k].len as int + 4095) / 4096) * 4096)
        ),
        forall|va: u64| ms as int <= (va as int) && (va as int) < me as int ==>
            #[trigger] spec_translate_4level_arena(post_arena, va) == Some(Translation {
                phys: va,
                writable: (spec_flags_for_section(sections@[i].is_exec, sections@[i].is_write) & PTE_WRITABLE) != 0,
                executable: (spec_flags_for_section(sections@[i].is_exec, sections@[i].is_write) & PTE_NX) == 0,
                user: false,
                pwt: false,
                pcd: false,
                global: false,
                is_huge: false,
            }),
        forall|va: u64| (va as int) < ms as int || (va as int) >= me as int ==>
            #[trigger] spec_translate_4level_arena(post_arena, va)
                == spec_translate_4level_arena(pre_arena, va),
        forall|va: u64|
            #[trigger] spec_page_in_range(va, layout.image_base as int, layout.headers_len as int) ==>
                spec_translate_4level_arena(pre_arena, va) == Some(Translation {
                    phys: va,
                    writable: false,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                }),
        forall|k: int, va: u64|
            0 <= k < i
                && sections@[k].len > 0
                && #[trigger] spec_page_in_range(
                    va,
                    sections@[k].start as int,
                    sections@[k].len as int,
                ) ==> (
                    (va & !0xfffu64) != 0u64
                    && (!sections@[k].is_write ==> (
                        (va & !0xfffu64) != layout.k_guard as u64
                        && (va & !0xfffu64) != layout.k_top_guard as u64
                        && (va & !0xfffu64) != layout.df_guard as u64
                    ))
                    && spec_translate_4level_arena(pre_arena, va) == Some(Translation {
                        phys: va,
                        writable: (spec_flags_for_section(
                            sections@[k].is_exec,
                            sections@[k].is_write,
                        ) & PTE_WRITABLE) != 0,
                        executable: (spec_flags_for_section(
                            sections@[k].is_exec,
                            sections@[k].is_write,
                        ) & PTE_NX) == 0,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    })
                ),
    ensures
        forall|va: u64|
            #[trigger] spec_page_in_range(va, layout.image_base as int, layout.headers_len as int) ==>
                spec_translate_4level_arena(post_arena, va) == Some(Translation {
                    phys: va,
                    writable: false,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                }),
        forall|k: int, va: u64|
            0 <= k < i + 1
                && sections@[k].len > 0
                && #[trigger] spec_page_in_range(
                    va,
                    sections@[k].start as int,
                    sections@[k].len as int,
                ) ==> (
                    (va & !0xfffu64) != 0u64
                    && (!sections@[k].is_write ==> (
                        (va & !0xfffu64) != layout.k_guard as u64
                        && (va & !0xfffu64) != layout.k_top_guard as u64
                        && (va & !0xfffu64) != layout.df_guard as u64
                    ))
                    && spec_translate_4level_arena(post_arena, va) == Some(Translation {
                        phys: va,
                        writable: (spec_flags_for_section(
                            sections@[k].is_exec,
                            sections@[k].is_write,
                        ) & PTE_WRITABLE) != 0,
                        executable: (spec_flags_for_section(
                            sections@[k].is_exec,
                            sections@[k].is_write,
                        ) & PTE_NX) == 0,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    })
                ),
{
    assert((0u64 & 0xfffu64) == 0u64) by (bit_vector);
    assert forall|va: u64|
        #[trigger] spec_page_in_range(va, layout.image_base as int, layout.headers_len as int) implies
            spec_translate_4level_arena(post_arena, va) == Some(Translation {
                phys: va,
                writable: false,
                executable: false,
                user: false,
                pwt: false,
                pcd: false,
                global: false,
                is_huge: false,
            }) by {
        assert(me <= mapped_starts[0] || ms >= mapped_ends[0]);
        assert((va as int) < ms as int || (va as int) >= me as int);
        assert(spec_translate_4level_arena(post_arena, va)
            == spec_translate_4level_arena(pre_arena, va));
    }

    assert forall|k: int, va: u64|
        0 <= k < i + 1
            && sections@[k].len > 0
            && #[trigger] spec_page_in_range(
                va,
                sections@[k].start as int,
                sections@[k].len as int,
            ) implies (
                (va & !0xfffu64) != 0u64
                && (!sections@[k].is_write ==> (
                    (va & !0xfffu64) != layout.k_guard as u64
                    && (va & !0xfffu64) != layout.k_top_guard as u64
                    && (va & !0xfffu64) != layout.df_guard as u64
                ))
                && spec_translate_4level_arena(post_arena, va) == Some(Translation {
                    phys: va,
                    writable: (spec_flags_for_section(
                        sections@[k].is_exec,
                        sections@[k].is_write,
                    ) & PTE_WRITABLE) != 0,
                    executable: (spec_flags_for_section(
                        sections@[k].is_exec,
                        sections@[k].is_write,
                    ) & PTE_NX) == 0,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                })
            ) by {
        if k < i {
            let m = sec_to_map[k];
            assert(me <= mapped_starts[m] || ms >= mapped_ends[m]);
            assert((va as int) < ms as int || (va as int) >= me as int);
            assert(spec_translate_4level_arena(post_arena, va)
                == spec_translate_4level_arena(pre_arena, va));
        } else {
            assert(k == i);
            assert(ms as int <= (va as int) && (va as int) < me as int);
            lemma_aligned_outside_range_diff_page(va, 0u64, ms as u64, me as u64);
            if !sections@[i].is_write {
                lemma_aligned_outside_range_diff_page(va, layout.k_guard as u64, ms as u64, me as u64);
                lemma_aligned_outside_range_diff_page(va, layout.k_top_guard as u64, ms as u64, me as u64);
                lemma_aligned_outside_range_diff_page(va, layout.df_guard as u64, ms as u64, me as u64);
            }
        }
    }
}

/// Helper: bit-vector bridge `(ep & !0xfff) == (ep / 4096) * 4096`.
proof fn lemma_mask_4k_eq_div_mul(ep: u64)
    ensures
        (ep & !0xfffu64) == mul(ep / 4096u64, 4096u64),
{
    assert((ep & !0xfffu64) == mul(ep / 4096u64, 4096u64)) by (bit_vector);
}

/// Helper: an aligned `guard` outside aligned `[start, end)` cannot share a page with `va in [start, end)`.
proof fn lemma_aligned_outside_range_diff_page(va: u64, guard: u64, start: u64, end: u64)
    requires
        (guard & 0xfffu64) == 0,
        (start & 0xfffu64) == 0,
        (end & 0xfffu64) == 0,
        start <= va && va < end,
        guard < start || guard >= end,
    ensures
        (va & !0xfffu64) != guard,
{
    assert((guard & 0xfffu64) == 0
        && (start & 0xfffu64) == 0
        && (end & 0xfffu64) == 0
        && start <= va && va < end
        && (guard < start || guard >= end)
        ==> (va & !0xfffu64) != guard) by (bit_vector);
}

/// Helper: for 4 KiB-aligned `t`, `(va & !0xfff) != t` implies `(va >> 12) != (t >> 12)`.
proof fn lemma_align_neq_implies_shift_neq(va: u64, t: u64)
    requires
        (t & 0xfffu64) == 0,
        (va & !0xfffu64) != t,
    ensures
        (va >> 12u64) != (t >> 12u64),
{
    assert((t & 0xfffu64) == 0 && (va & !0xfffu64) != t
        ==> (va >> 12u64) != (t >> 12u64)) by (bit_vector);
}

/// Global `W^X` invariant directly on a `PageTableArena` (covering all 48-bit canonical addresses).
pub proof fn lemma_wf_implies_global_wx(arena: &PageTableArena, vaddr: u64)
    requires
        arena.wf(),
    ensures
        match spec_translate_4level_arena(arena, vaddr) {
            Some(tr) => !(tr.writable && tr.executable),
            None => true,
        },
{
    if spec_is_canonical_48(vaddr) {
        lemma_indices_in_bounds(vaddr);
        let i4 = spec_pml4_idx(vaddr);
        let pml4e = arena.pml4.entries@[i4];
        if (pml4e & PTE_PRESENT) != 0 {
            lemma_present_nonzero(pml4e);
            let pdpt_idx = spec_phys_to_idx(arena.pool_base, pml4e & PAGE_MASK);
            assert(0 <= pdpt_idx < arena.pool_used as int);
            assert((pml4e & PTE_PS) == 0);
            let i3 = spec_pdpt_idx(vaddr);
            let pdpte = arena.pool@[pdpt_idx].entries@[i3];
            if (pdpte & PTE_PRESENT) != 0 {
                lemma_present_nonzero(pdpte);
                let pd_idx = spec_phys_to_idx(arena.pool_base, pdpte & PAGE_MASK);
                assert(0 <= pd_idx < arena.pool_used as int);
                assert((pdpte & PTE_PS) == 0);
                let i2 = spec_pd_idx(vaddr);
                let pde = arena.pool@[pd_idx].entries@[i2];
                if (pde & PTE_PRESENT) != 0 {
                    lemma_present_nonzero(pde);
                    let pt_idx = spec_phys_to_idx(arena.pool_base, pde & PAGE_MASK);
                    assert(0 <= pt_idx < arena.pool_used as int);
                    assert((pde & PTE_PS) == 0);
                    let i1 = spec_pt_idx(vaddr);
                    let pte = arena.pool@[pt_idx].entries@[i1];
                    if (pte & PTE_PRESENT) != 0 {
                        lemma_present_nonzero(pte);
                        assert(arena.meta@[pt_idx].level == NodeLevel::Pt);
                        assert(spec_leaf_wx_ok(pte));
                    }
                }
            }
        }
    }
}

/// Supervisor-only, non-global, non-huge, non-null, and `MAXPHYADDR`-bounded theorem.
pub proof fn lemma_wf_implies_supervisor_only(arena: &PageTableArena, vaddr: u64)
    requires
        arena.wf(),
    ensures
        match spec_translate_4level_arena(arena, vaddr) {
            Some(tr) => {
                &&& !tr.user
                &&& !tr.global
                &&& !tr.is_huge
                &&& tr.phys != 0
                &&& (tr.phys as int) < spec_phys_limit(arena.max_phys_bits)
            },
            None => true,
        },
{
    if spec_is_canonical_48(vaddr) {
        lemma_indices_in_bounds(vaddr);
        let i4 = spec_pml4_idx(vaddr);
        let pml4e = arena.pml4.entries@[i4];
        if (pml4e & PTE_PRESENT) != 0 {
            lemma_present_nonzero(pml4e);
            let pdpt_idx = spec_phys_to_idx(arena.pool_base, pml4e & PAGE_MASK);
            assert(0 <= pdpt_idx < arena.pool_used as int);
            let i3 = spec_pdpt_idx(vaddr);
            let pdpte = arena.pool@[pdpt_idx].entries@[i3];
            if (pdpte & PTE_PRESENT) != 0 {
                lemma_present_nonzero(pdpte);
                let pd_idx = spec_phys_to_idx(arena.pool_base, pdpte & PAGE_MASK);
                assert(0 <= pd_idx < arena.pool_used as int);
                let i2 = spec_pd_idx(vaddr);
                let pde = arena.pool@[pd_idx].entries@[i2];
                if (pde & PTE_PRESENT) != 0 {
                    lemma_present_nonzero(pde);
                    let pt_idx = spec_phys_to_idx(arena.pool_base, pde & PAGE_MASK);
                    assert(0 <= pt_idx < arena.pool_used as int);
                    let i1 = spec_pt_idx(vaddr);
                    let pte = arena.pool@[pt_idx].entries@[i1];
                    if (pte & PTE_PRESENT) != 0 {
                        lemma_present_nonzero(pte);
                        let base = pte & PAGE_MASK;
                        let off = spec_page_off_4k(vaddr);
                        assert((base & 0xfffu64) == 0);
                        assert(base != 0);
                        assert((base as int) < spec_phys_limit(arena.max_phys_bits));
                        lemma_aligned_mod_4k(base);
                        lemma_phys_limit_mod_4k(arena.max_phys_bits);
                        lemma_or_eq_add_4k(base, off);
                        assert((base as int) + (off as int) < spec_phys_limit(arena.max_phys_bits));
                    }
                }
            }
        }
    }
}

/// Corollary packaging universal `W^X` across all `vaddr: u64`.
pub proof fn lemma_build_preserves_global_wx(arena: &PageTableArena)
    requires
        arena.wf(),
    ensures
        forall|va: u64|
            match #[trigger] spec_translate_4level_arena(arena, va) {
                Some(tr) => !(tr.writable && tr.executable),
                None => true,
            },
{
    assert forall|va: u64|
        match #[trigger] spec_translate_4level_arena(arena, va) {
            Some(tr) => !(tr.writable && tr.executable),
            None => true,
        } by {
        lemma_wf_implies_global_wx(arena, va);
    }
}

/// Corollary packaging universal `W^X` after `map_notify_page_fixed_checked`.
pub proof fn lemma_notify_preserves_global_wx(arena: &PageTableArena)
    requires
        arena.wf(),
    ensures
        forall|va: u64|
            match #[trigger] spec_translate_4level_arena(arena, va) {
                Some(tr) => !(tr.writable && tr.executable),
                None => true,
            },
{
    lemma_build_preserves_global_wx(arena);
}

/// Corollary packaging universal `W^X` after `map_isr_page_fixed_checked`.
pub proof fn lemma_isr_preserves_global_wx(arena: &PageTableArena)
    requires
        arena.wf(),
    ensures
        forall|va: u64|
            match #[trigger] spec_translate_4level_arena(arena, va) {
                Some(tr) => !(tr.writable && tr.executable),
                None => true,
            },
{
    lemma_build_preserves_global_wx(arena);
}

/// Build the 512 4 KiB PTEs corresponding to splitting a 2 MiB `PTE_PS` PDE entry.
///
/// Rejects non-`PS`, non-present, reserved-bit (20:13), and 2 MiB `PAT` (bit 12) PDEs so
/// no `#PF(RSVD)` or cache-attribute loss can occur silently. Leaves parent PDE flags to
/// be replaced with `INTER_FLAGS` (`P | W`, `NX = 0`, `PS = 0`) so each 4 KiB subpage can
/// subsequently be re-protected independently.
pub fn build_split_2mb_pt(pde: u64) -> (res: Result<PageTable, MmuError>)
    ensures
        match res {
            Ok(pt) => {
                &&& (pde & PTE_PS) != 0
                &&& (pde & PTE_PRESENT) != 0
                &&& (pde & PD_HUGE_RSVD_OR_PAT_MASK) == 0
                &&& forall|i: int| 0 <= i < PT_ENTRIES ==> pt.entries@[i] == (
                    (((pde & PD_HUGE_MASK) + (i * 4096)) as u64)
                        | (pde & 0x8000_0000_0000_011fu64)
                )
            },
            Err(MmuError::HugePageEncountered) => {
                (pde & PTE_PS) == 0
                    || (pde & PTE_PRESENT) == 0
                    || (pde & PD_HUGE_RSVD_OR_PAT_MASK) != 0
            },
            Err(_) => false,
        },
{
    if (pde & PTE_PS) == 0
        || (pde & PTE_PRESENT) == 0
        || (pde & PD_HUGE_RSVD_OR_PAT_MASK) != 0
    {
        return Err(MmuError::HugePageEncountered);
    }
    let base = pde & PD_HUGE_MASK;
    let flags = pde & 0x8000_0000_0000_011fu64;
    assert((base & 0x1f_ffffu64) == 0 && base < 0x0010_0000_0000_0000u64) by (bit_vector)
        requires base == (pde & 0x000f_ffff_ffe0_0000u64);
    let mut pt = PageTable::zeroed();
    let mut i: usize = 0;
    while i < PT_ENTRIES
        invariant
            0 <= i <= PT_ENTRIES,
            base == (pde & PD_HUGE_MASK),
            base < 0x0010_0000_0000_0000u64,
            (base & 0x1f_ffffu64) == 0,
            flags == (pde & 0x8000_0000_0000_011fu64),
            forall|j: int| 0 <= j < i ==>
                pt.entries@[j] == (((base as int + j * 4096) as u64) | flags),
        decreases PT_ENTRIES - i,
    {
        let sub_phys = base + (i as u64) * 4096u64;
        pt.entries[i] = sub_phys | flags;
        i += 1;
    }
    Ok(pt)
}

/// Soundness theorem for 2 MiB hugepage splitting: replacing a supervisor-only 2 MiB `PTE_PS`
/// PDE (`U == 0`) with a permissive parent PDE (`INTER_FLAGS`, `PS = 0`, `NX = 0`, `U = 0`)
/// pointing to `pt` built by [`build_split_2mb_pt`] preserves every 4 KiB translation
/// inside that 2 MiB window identically.
///
/// Notice two architectural subtleties caught directly by Verus:
/// 1. `INTER_FLAGS` sets `W = 1, NX = 0` on the parent PDE so child 4 KiB PTEs can later be
///    re-protected independently to `R-X`, `R--`, or `RW- | NX`.
/// 2. `INTER_FLAGS` sets `U = 0`, which preserves `user == false` for supervisor hugepages
///    (`(old_pde & PTE_USER) == 0`); splitting a user hugepage (`U = 1`) must also set `PTE_USER`
///    on the parent PDE.
pub proof fn lemma_split_2mb_preserves_translation(
    pml4: &PageTable,
    pool_before: &[PageTable; PT_POOL_PAGES],
    pool_after: &[PageTable; PT_POOL_PAGES],
    pool_base: u64,
    pool_used_before: int,
    pool_used_after: int,
    pd_idx: int,
    pd_slot: int,
    new_pt_idx: int,
    vaddr: u64,
)
    requires
        spec_is_canonical_48(vaddr),
        0 <= pd_idx < pool_used_before,
        pool_used_before <= new_pt_idx < pool_used_after <= PT_POOL_PAGES,
        (pool_base & 0xfffu64) == 0,
        pool_base as int + PT_POOL_PAGES * 4096 <= 0x0010_0000_0000_0000,
        ({
            let pml4e = pml4.entries@[spec_pml4_idx(vaddr)];
            let pdpt_idx = spec_phys_to_idx(pool_base, pml4e & PAGE_MASK);
            &&& (pml4e & PTE_PRESENT) != 0
            &&& (pml4e & PTE_PS) == 0
            &&& 0 <= pdpt_idx < pool_used_before
            &&& (pool_before@[pdpt_idx].entries@[spec_pdpt_idx(vaddr)] & PTE_PRESENT) != 0
            &&& (pool_before@[pdpt_idx].entries@[spec_pdpt_idx(vaddr)] & PTE_PS) == 0
            &&& spec_phys_to_idx(
                pool_base,
                pool_before@[pdpt_idx].entries@[spec_pdpt_idx(vaddr)] & PAGE_MASK,
            ) == pd_idx
            &&& spec_pd_idx(vaddr) == pd_slot
        }),
        ({
            let old_pde = pool_before@[pd_idx].entries@[pd_slot];
            let flags = old_pde & 0x8000_0000_0000_011fu64;
            &&& (old_pde & PTE_PRESENT) != 0
            &&& (old_pde & PTE_PS) != 0
            &&& (old_pde & PTE_USER) == 0
            &&& (old_pde & PD_HUGE_RSVD_OR_PAT_MASK) == 0
            &&& pool_after@[pd_idx].entries@[pd_slot]
                == (spec_arena_table_phys(pool_base, new_pt_idx) | INTER_FLAGS)
            &&& forall|i: int| 0 <= i < PT_ENTRIES ==> pool_after@[new_pt_idx].entries@[i]
                == (((old_pde & PD_HUGE_MASK) + (i * 4096)) as u64) | flags
            &&& ({
                let pml4e = pml4.entries@[spec_pml4_idx(vaddr)];
                let pdpt_idx = spec_phys_to_idx(pool_base, pml4e & PAGE_MASK);
                pool_after@[pdpt_idx].entries@[spec_pdpt_idx(vaddr)]
                    == pool_before@[pdpt_idx].entries@[spec_pdpt_idx(vaddr)]
            })
        }),
    ensures
        spec_translate_4level(pml4, pool_after, pool_base, pool_used_after, vaddr)
            == Some(
                Translation {
                    is_huge: false,
                    ..spec_translate_4level(
                        pml4,
                        pool_before,
                        pool_base,
                        pool_used_before,
                        vaddr,
                    ).unwrap()
                },
            ),
{
    lemma_indices_in_bounds(vaddr);
    let old_pde = pool_before@[pd_idx].entries@[pd_slot];
    assert((old_pde & PD_HUGE_RSVD_MASK) == 0u64) by (bit_vector)
        requires (old_pde & 0x0000_0000_001f_f000u64) == 0u64;
    let pt_phys = spec_arena_table_phys(pool_base, new_pt_idx);
    let idx_u64 = new_pt_idx as u64;
    assert((1u64 << 52u64) == 0x0010_0000_0000_0000u64) by (bit_vector);
    assert((pt_phys & 0xfffu64) == 0) by (bit_vector)
        requires
            (pool_base & 0xfffu64) == 0,
            idx_u64 < 128u64,
            pt_phys == add(pool_base, mul(idx_u64, 4096u64)),
            pool_base <= 0x0010_0000_0000_0000u64 - 128u64 * 4096u64;
    lemma_combine_inter_flags(pt_phys);
    lemma_split_2mb_bits(old_pde, vaddr);
    assert(spec_phys_to_idx(pool_base, pt_phys) == new_pt_idx);
    let i1 = spec_pt_idx(vaddr);
    let flags = old_pde & 0x8000_0000_0000_011fu64;
    assert(pool_after@[new_pt_idx].entries@[i1]
        == (((old_pde & PD_HUGE_MASK) + (i1 * 4096)) as u64) | flags);
    assert(((old_pde & PD_HUGE_MASK) + (i1 as u64) * 4096u64) as u64
        == ((old_pde & PD_HUGE_MASK) + (i1 * 4096)) as u64);
    assert(spec_translate_4level(pml4, pool_after, pool_base, pool_used_after, vaddr).is_some());
    assert(spec_translate_4level(pml4, pool_before, pool_base, pool_used_before, vaddr).is_some());
    let before = spec_translate_4level(pml4, pool_before, pool_base, pool_used_before, vaddr).unwrap();
    let after = spec_translate_4level(pml4, pool_after, pool_base, pool_used_after, vaddr).unwrap();
    assert(after.phys == before.phys);
    assert(after.writable == before.writable);
    assert(after.executable == before.executable);
    assert(after.user == before.user);
    assert(after.pwt == before.pwt);
    assert(after.pcd == before.pcd);
    assert(after.global == before.global);
    assert(!after.is_huge);
}

impl PageTableArena {
    /// Zero-initialized arena suitable for `static mut` `.bss` placement.
    pub const fn empty() -> (a: PageTableArena)
        ensures
            a.pool_used == 0,
            a.pml4_base == 0,
            a.pool_base == 0,
            a.max_phys_bits == MIN_PHYS_BITS,
    {
        PageTableArena {
            pml4: PageTable::zeroed(),
            pool: [
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
                PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(), PageTable::zeroed(),
            ],
            pool_used: 0,
            pml4_base: 0,
            pool_base: 0,
            max_phys_bits: MIN_PHYS_BITS,
            meta: Ghost(Seq::empty()),
        }
    }

    /// Structural well-formedness invariant covering bounds, `CR3` (`pml4_base`) validity and
    /// pool disjointness, empty upper-half `PML4[256..512]`, non-aliasing, unique parent
    /// ownership, zero hugepages, supervisor-only `U/S == 0`, non-global `G == 0`,
    /// `MAXPHYADDR` bounds, non-null leaves, and global `W^X`.
    pub open spec fn wf(&self) -> bool {
        &&& self.pool_used <= PT_POOL_PAGES
        &&& self.pml4_base != 0
        &&& (self.pml4_base & 0xfffu64) == 0
        &&& self.pool_base != 0
        &&& (self.pool_base & 0xfffu64) == 0
        &&& MIN_PHYS_BITS <= self.max_phys_bits <= MAX_PHYS_BITS
        &&& (self.pml4_base as int) + 4096 <= spec_phys_limit(self.max_phys_bits)
        &&& (self.pool_base as int) + (PT_POOL_PAGES as int) * 4096
            <= spec_phys_limit(self.max_phys_bits)
        &&& ((self.pml4_base as int) + 4096 <= self.pool_base as int
            || (self.pool_base as int) + (PT_POOL_PAGES as int) * 4096 <= self.pml4_base as int)
        &&& self.meta@.len() == self.pool_used as int
        &&& forall|i: int| 256 <= i < PT_ENTRIES ==> (#[trigger] self.pml4.entries@[i]) == 0u64
        &&& forall|i: int| 0 <= i < PT_ENTRIES ==> (#[trigger] self.pml4.entries@[i]) == 0u64 || {
            let e = self.pml4.entries@[i];
            let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
            &&& (e & PTE_PRESENT) != 0
            &&& (e & PTE_PS) == 0
            &&& (e & PTE_USER) == 0
            &&& (e & PTE_GLOBAL) == 0
            &&& (e & PTE_WRITABLE) != 0
            &&& (e & PTE_NX) == 0
            &&& 0 <= c < self.pool_used as int
            &&& (e & !(PTE_ACCESSED | PTE_DIRTY))
                == (spec_arena_table_phys(self.pool_base, c) | INTER_BASE_FLAGS)
            &&& self.meta@[c] == ParentRef {
                level: NodeLevel::Pdpt,
                parent_idx: -1,
                slot: i,
            }
        }
        &&& forall|p: int, i: int|
            0 <= p < self.pool_used as int && self.meta@[p].level == NodeLevel::Pdpt
                && 0 <= i < PT_ENTRIES ==> (#[trigger] self.pool@[p].entries@[i]) == 0u64 || {
                let e = self.pool@[p].entries@[i];
                let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
                &&& (e & PTE_PRESENT) != 0
                &&& (e & PTE_PS) == 0
                &&& (e & PTE_USER) == 0
                &&& (e & PTE_GLOBAL) == 0
                &&& (e & PTE_WRITABLE) != 0
                &&& (e & PTE_NX) == 0
                &&& 0 <= c < self.pool_used as int
                &&& (e & !(PTE_ACCESSED | PTE_DIRTY))
                    == (spec_arena_table_phys(self.pool_base, c) | INTER_BASE_FLAGS)
                &&& self.meta@[c] == ParentRef {
                    level: NodeLevel::Pd,
                    parent_idx: p,
                    slot: i,
                }
            }
        &&& forall|p: int, i: int|
            0 <= p < self.pool_used as int && self.meta@[p].level == NodeLevel::Pd
                && 0 <= i < PT_ENTRIES ==> (#[trigger] self.pool@[p].entries@[i]) == 0u64 || {
                let e = self.pool@[p].entries@[i];
                let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
                &&& (e & PTE_PRESENT) != 0
                &&& (e & PTE_PS) == 0
                &&& (e & PTE_USER) == 0
                &&& (e & PTE_GLOBAL) == 0
                &&& (e & PTE_WRITABLE) != 0
                &&& (e & PTE_NX) == 0
                &&& 0 <= c < self.pool_used as int
                &&& (e & !(PTE_ACCESSED | PTE_DIRTY))
                    == (spec_arena_table_phys(self.pool_base, c) | INTER_BASE_FLAGS)
                &&& self.meta@[c] == ParentRef {
                    level: NodeLevel::Pt,
                    parent_idx: p,
                    slot: i,
                }
            }
        &&& forall|p: int, i: int|
            0 <= p < self.pool_used as int && self.meta@[p].level == NodeLevel::Pt
                && 0 <= i < PT_ENTRIES ==> (#[trigger] self.pool@[p].entries@[i]) == 0u64 || {
                let e = self.pool@[p].entries@[i];
                let phys = e & PAGE_MASK;
                &&& (e & PTE_PRESENT) != 0
                &&& (e & PTE_USER) == 0
                &&& (e & PTE_GLOBAL) == 0
                &&& (e & PTE_PAT_4K) == 0
                &&& (e & !ALLOWED_LEAF_FLAGS & !PAGE_MASK) == 0
                &&& phys != 0u64
                &&& (phys & 0xfffu64) == 0u64
                &&& (phys as int) < spec_phys_limit(self.max_phys_bits)
                &&& spec_leaf_wx_ok(e)
            }
    }

    /// Initialize an empty arena with the physical addresses of `self.pml4` (`CR3`) and
    /// `self.pool[0]`, plus CPU `MAXPHYADDR`.
    pub fn init(
        &mut self,
        pml4_base: u64,
        pool_base: u64,
        max_phys_bits: u8,
    ) -> (res: Result<(), MmuError>)
        ensures
            match res {
                Ok(()) => {
                    &&& final(self).wf()
                    &&& final(self).pool_used == 0
                    &&& final(self).pml4_base == pml4_base
                    &&& final(self).pool_base == pool_base
                    &&& final(self).max_phys_bits == max_phys_bits
                    &&& forall|va: u64| #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>
                },
                Err(_) => true,
            },
    {
        if max_phys_bits < MIN_PHYS_BITS || max_phys_bits > MAX_PHYS_BITS {
            return Err(MmuError::InvalidPhysBits);
        }
        if pml4_base == 0 || (pml4_base & 0xfffu64) != 0 {
            return Err(MmuError::InvalidPoolBase);
        }
        if pool_base == 0 || (pool_base & 0xfffu64) != 0 {
            return Err(MmuError::InvalidPoolBase);
        }
        let limit = phys_limit_exec(max_phys_bits);
        let Some(pml4_end) = pml4_base.checked_add(PAGE_SIZE as u64) else {
            return Err(MmuError::InvalidPoolBase);
        };
        if pml4_end > limit {
            return Err(MmuError::InvalidPoolBase);
        }
        let pool_bytes = (PT_POOL_PAGES as u64) * (PAGE_SIZE as u64);
        let Some(pool_end) = pool_base.checked_add(pool_bytes) else {
            return Err(MmuError::InvalidPoolBase);
        };
        if pool_end > limit {
            return Err(MmuError::InvalidPoolBase);
        }
        if !(pml4_end <= pool_base || pool_end <= pml4_base) {
            return Err(MmuError::InvalidPoolBase);
        }

        // Zero PML4 explicitly so `init` works cleanly even when re-invoked in tests.
        let mut i: usize = 0;
        while i < PT_ENTRIES
            invariant
                0 <= i <= PT_ENTRIES,
                forall|j: int| 0 <= j < i ==> self.pml4.entries@[j] == 0u64,
            decreases PT_ENTRIES - i,
        {
            self.pml4.entries[i] = 0u64;
            i += 1;
        }
        self.pool_used = 0;
        self.pml4_base = pml4_base;
        self.pool_base = pool_base;
        self.max_phys_bits = max_phys_bits;
        self.meta = Ghost(Seq::empty());

        proof {
            assert forall|va: u64|
                #[trigger] spec_translate_4level_arena(self, va) == None::<Translation> by {
                lemma_indices_in_bounds(va);
            }
        }
        Ok(())
    }

    proof fn lemma_pool_slot_phys_props(&self, idx: int)
        requires
            self.pool_base != 0,
            (self.pool_base & 0xfffu64) == 0,
            MIN_PHYS_BITS <= self.max_phys_bits <= MAX_PHYS_BITS,
            (self.pool_base as int) + (PT_POOL_PAGES as int) * 4096
                <= spec_phys_limit(self.max_phys_bits),
            0 <= idx < PT_POOL_PAGES as int,
        ensures
            (spec_arena_table_phys(self.pool_base, idx) & 0xfffu64) == 0,
            spec_arena_table_phys(self.pool_base, idx) < (1u64 << 52u64),
            spec_phys_to_idx(self.pool_base, spec_arena_table_phys(self.pool_base, idx)) == idx,
    {
        lemma_phys_limit_bounds(self.max_phys_bits);
        assert((1u64 << 52u64) == 0x0010_0000_0000_0000u64) by (bit_vector);
        let p = spec_arena_table_phys(self.pool_base, idx);
        let base = self.pool_base;
        let idx_u64 = idx as u64;
        assert((p & 0xfffu64) == 0 && p < 0x0010_0000_0000_0000u64) by (bit_vector)
            requires
                (base & 0xfffu64) == 0,
                idx_u64 < 128u64,
                p == add(base, mul(idx_u64, 4096u64)),
                base <= 0x0010_0000_0000_0000u64 - 128u64 * 4096u64;
    }

    fn zero_pool_slot(&mut self, idx: usize)
        requires
            idx < PT_POOL_PAGES,
        ensures
            forall|j: int| 0 <= j < PT_ENTRIES ==> final(self).pool@[idx as int].entries@[j] == 0u64,
            final(self).pml4 == old(self).pml4,
            final(self).pool_used == old(self).pool_used,
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).meta == old(self).meta,
            forall|p: int| 0 <= p < PT_POOL_PAGES && p != idx as int ==>
                final(self).pool@[p] == old(self).pool@[p],
    {
        let mut i: usize = 0;
        while i < PT_ENTRIES
            invariant
                idx < PT_POOL_PAGES,
                0 <= i <= PT_ENTRIES,
                self.pml4 == old(self).pml4,
                self.pool_used == old(self).pool_used,
                self.pml4_base == old(self).pml4_base,
                self.pool_base == old(self).pool_base,
                self.max_phys_bits == old(self).max_phys_bits,
                self.meta == old(self).meta,
                forall|j: int| 0 <= j < i ==> self.pool@[idx as int].entries@[j] == 0u64,
                forall|p: int| 0 <= p < PT_POOL_PAGES && p != idx as int ==>
                    self.pool@[p] == old(self).pool@[p],
            decreases PT_ENTRIES - i,
        {
            self.pool[idx].entries[i] = 0u64;
            i += 1;
        }
    }

    proof fn lemma_child_entry_idx(&self, e: u64)
        requires
            self.wf(),
            e != 0u64,
            ({
                let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
                0 <= c < self.pool_used as int
                    && (e & !(PTE_ACCESSED | PTE_DIRTY))
                        == (spec_arena_table_phys(self.pool_base, c) | INTER_BASE_FLAGS)
            }),
        ensures
            self.pool_base <= (e & PAGE_MASK),
            0 <= spec_phys_to_idx(self.pool_base, e & PAGE_MASK) < self.pool_used as int,
            ((e & PAGE_MASK) - self.pool_base) / 4096
                == spec_phys_to_idx(self.pool_base, e & PAGE_MASK),
    {
        let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
        self.lemma_pool_slot_phys_props(c);
        lemma_inter_entry_phys_mask(e, spec_arena_table_phys(self.pool_base, c));
        assert((e & PAGE_MASK) == spec_arena_table_phys(self.pool_base, c));
    }

    fn phys_to_idx_exec(&self, e: u64) -> (idx: usize)
        requires
            self.wf(),
            e != 0u64,
            ({
                let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
                0 <= c < self.pool_used as int
                    && (e & !(PTE_ACCESSED | PTE_DIRTY))
                        == (spec_arena_table_phys(self.pool_base, c) | INTER_BASE_FLAGS)
            }),
        ensures
            idx as int == spec_phys_to_idx(self.pool_base, e & PAGE_MASK),
            idx < self.pool_used,
    {
        proof { self.lemma_child_entry_idx(e); }
        let phys = e & PAGE_MASK;
        ((phys - self.pool_base) / 4096u64) as usize
    }

    pub(crate) fn resolve_pml4_child(&self, i4: usize) -> (idx: usize)
        requires
            self.wf(),
            i4 < PT_ENTRIES,
            (self.pml4.entries@[i4 as int] & PTE_PRESENT) != 0,
        ensures
            idx as int == spec_phys_to_idx(self.pool_base, self.pml4.entries@[i4 as int] & PAGE_MASK),
            idx < self.pool_used,
            self.meta@[idx as int].level == NodeLevel::Pdpt,
    {
        let e = self.pml4.entries[i4];
        proof { lemma_present_nonzero(e); }
        self.phys_to_idx_exec(e)
    }

    pub(crate) fn resolve_pdpt_child(&self, pdpt_idx: usize, i3: usize) -> (idx: usize)
        requires
            self.wf(),
            pdpt_idx < self.pool_used,
            self.meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
            i3 < PT_ENTRIES,
            (self.pool@[pdpt_idx as int].entries@[i3 as int] & PTE_PRESENT) != 0,
        ensures
            idx as int == spec_phys_to_idx(
                self.pool_base,
                self.pool@[pdpt_idx as int].entries@[i3 as int] & PAGE_MASK,
            ),
            idx < self.pool_used,
            self.meta@[idx as int].level == NodeLevel::Pd,
    {
        let e = self.pool[pdpt_idx].entries[i3];
        proof { lemma_present_nonzero(e); }
        self.phys_to_idx_exec(e)
    }

    pub(crate) fn resolve_pd_child(&self, pd_idx: usize, i2: usize) -> (idx: usize)
        requires
            self.wf(),
            pd_idx < self.pool_used,
            self.meta@[pd_idx as int].level == NodeLevel::Pd,
            i2 < PT_ENTRIES,
            (self.pool@[pd_idx as int].entries@[i2 as int] & PTE_PRESENT) != 0,
        ensures
            idx as int == spec_phys_to_idx(
                self.pool_base,
                self.pool@[pd_idx as int].entries@[i2 as int] & PAGE_MASK,
            ),
            idx < self.pool_used,
            self.meta@[idx as int].level == NodeLevel::Pt,
    {
        let e = self.pool[pd_idx].entries[i2];
        proof { lemma_present_nonzero(e); }
        self.phys_to_idx_exec(e)
    }

    /// Translate `vaddr` through all 4 levels in exec code, matching [`spec_translate_4level_arena`]
    /// identically across all 48-bit canonical addresses (lower and upper halves).
    pub fn lookup_effective(&self, vaddr: u64) -> (res: Option<Translation>)
        requires
            self.wf(),
        ensures
            res == spec_translate_4level_arena(self, vaddr),
    {
        if !(vaddr < CANONICAL_LOWER_LIMIT || vaddr >= CANONICAL_UPPER_START) {
            return None;
        }
        let (i4, i3, i2, i1) = split_indices(vaddr);
        let pml4e = self.pml4.entries[i4];
        if (pml4e & PTE_PRESENT) == 0 {
            return None;
        }
        let pdpt_idx = self.resolve_pml4_child(i4);
        let pdpte = self.pool[pdpt_idx].entries[i3];
        if (pdpte & PTE_PRESENT) == 0 {
            return None;
        }
        let pd_idx = self.resolve_pdpt_child(pdpt_idx, i3);
        let pde = self.pool[pd_idx].entries[i2];
        if (pde & PTE_PRESENT) == 0 {
            return None;
        }
        let pt_idx = self.resolve_pd_child(pd_idx, i2);
        let pte = self.pool[pt_idx].entries[i1];
        if (pte & PTE_PRESENT) == 0 {
            return None;
        }
        proof {
            lemma_present_nonzero(pml4e);
            lemma_present_nonzero(pdpte);
            lemma_present_nonzero(pde);
            lemma_present_nonzero(pte);
            assert((pml4e & PTE_PS) == 0 && (pml4e & PTE_USER) == 0
                && (pml4e & PTE_WRITABLE) != 0 && (pml4e & PTE_NX) == 0);
            assert((pdpte & PTE_PS) == 0 && (pdpte & PTE_USER) == 0
                && (pdpte & PTE_WRITABLE) != 0 && (pdpte & PTE_NX) == 0);
            assert((pde & PTE_PS) == 0 && (pde & PTE_USER) == 0
                && (pde & PTE_WRITABLE) != 0 && (pde & PTE_NX) == 0);
            assert((pte & PTE_USER) == 0 && (pte & PTE_GLOBAL) == 0);
        }
        let w = ((pml4e & PTE_WRITABLE) != 0)
            && ((pdpte & PTE_WRITABLE) != 0)
            && ((pde & PTE_WRITABLE) != 0)
            && ((pte & PTE_WRITABLE) != 0);
        let x = ((pml4e & PTE_NX) == 0)
            && ((pdpte & PTE_NX) == 0)
            && ((pde & PTE_NX) == 0)
            && ((pte & PTE_NX) == 0);
        let u = ((pml4e & PTE_USER) != 0)
            && ((pdpte & PTE_USER) != 0)
            && ((pde & PTE_USER) != 0)
            && ((pte & PTE_USER) != 0);
        Some(Translation {
            phys: (pte & PAGE_MASK) | (vaddr & 0xfffu64),
            writable: w,
            executable: x,
            user: u,
            pwt: (pte & PTE_PWT) != 0,
            pcd: (pte & PTE_PCD) != 0,
            global: (pte & PTE_GLOBAL) != 0,
            is_huge: false,
        })
    }

    /// Helper: if two canonical paths reach the same `Pt` node `pt_idx`, they share `(i4, i3, i2)`.
    proof fn lemma_same_pt_same_upper_indices(&self, va: u64, vb: u64, pt_idx: int)
        requires
            self.wf(),
            spec_is_canonical_48(va),
            spec_is_canonical_48(vb),
            0 <= pt_idx < self.pool_used as int,
            self.meta@[pt_idx].level == NodeLevel::Pt,
            ({
                let e4 = self.pml4.entries@[spec_pml4_idx(va)];
                let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                let e3 = self.pool@[q3].entries@[spec_pdpt_idx(va)];
                let q2 = spec_phys_to_idx(self.pool_base, e3 & PAGE_MASK);
                let e2 = self.pool@[q2].entries@[spec_pd_idx(va)];
                let q1 = spec_phys_to_idx(self.pool_base, e2 & PAGE_MASK);
                (e4 & PTE_PRESENT) != 0 && (e3 & PTE_PRESENT) != 0 && (e2 & PTE_PRESENT) != 0
                    && q1 == pt_idx
            }),
            ({
                let e4 = self.pml4.entries@[spec_pml4_idx(vb)];
                let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                let e3 = self.pool@[q3].entries@[spec_pdpt_idx(vb)];
                let q2 = spec_phys_to_idx(self.pool_base, e3 & PAGE_MASK);
                let e2 = self.pool@[q2].entries@[spec_pd_idx(vb)];
                let q1 = spec_phys_to_idx(self.pool_base, e2 & PAGE_MASK);
                (e4 & PTE_PRESENT) != 0 && (e3 & PTE_PRESENT) != 0 && (e2 & PTE_PRESENT) != 0
                    && q1 == pt_idx
            }),
        ensures
            spec_pml4_idx(va) == spec_pml4_idx(vb),
            spec_pdpt_idx(va) == spec_pdpt_idx(vb),
            spec_pd_idx(va) == spec_pd_idx(vb),
    {
        lemma_indices_in_bounds(va);
        lemma_indices_in_bounds(vb);
        let a4 = self.pml4.entries@[spec_pml4_idx(va)];
        let b4 = self.pml4.entries@[spec_pml4_idx(vb)];
        lemma_present_nonzero(a4);
        lemma_present_nonzero(b4);
        let qa3 = spec_phys_to_idx(self.pool_base, a4 & PAGE_MASK);
        let qb3 = spec_phys_to_idx(self.pool_base, b4 & PAGE_MASK);
        let a3 = self.pool@[qa3].entries@[spec_pdpt_idx(va)];
        let b3 = self.pool@[qb3].entries@[spec_pdpt_idx(vb)];
        lemma_present_nonzero(a3);
        lemma_present_nonzero(b3);
        let qa2 = spec_phys_to_idx(self.pool_base, a3 & PAGE_MASK);
        let qb2 = spec_phys_to_idx(self.pool_base, b3 & PAGE_MASK);
        let a2 = self.pool@[qa2].entries@[spec_pd_idx(va)];
        let b2 = self.pool@[qb2].entries@[spec_pd_idx(vb)];
        lemma_present_nonzero(a2);
        lemma_present_nonzero(b2);
        assert(self.meta@[pt_idx].parent_idx == qa2 && self.meta@[pt_idx].slot == spec_pd_idx(va));
        assert(self.meta@[pt_idx].parent_idx == qb2 && self.meta@[pt_idx].slot == spec_pd_idx(vb));
        assert(qa2 == qb2);
        assert(self.meta@[qa2].parent_idx == qa3 && self.meta@[qa2].slot == spec_pdpt_idx(va));
        assert(self.meta@[qb2].parent_idx == qb3 && self.meta@[qb2].slot == spec_pdpt_idx(vb));
        assert(qa3 == qb3);
        assert(self.meta@[qa3].slot == spec_pml4_idx(va));
        assert(self.meta@[qb3].slot == spec_pml4_idx(vb));
    }

    /// Helper: if two canonical paths reach the same `Pd` node `pd_idx`, they share `(i4, i3)`.
    proof fn lemma_same_pd_same_upper_indices(&self, va: u64, vb: u64, pd_idx: int)
        requires
            self.wf(),
            spec_is_canonical_48(va),
            spec_is_canonical_48(vb),
            0 <= pd_idx < self.pool_used as int,
            self.meta@[pd_idx].level == NodeLevel::Pd,
            ({
                let e4 = self.pml4.entries@[spec_pml4_idx(va)];
                let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                let e3 = self.pool@[q3].entries@[spec_pdpt_idx(va)];
                let q2 = spec_phys_to_idx(self.pool_base, e3 & PAGE_MASK);
                (e4 & PTE_PRESENT) != 0 && (e3 & PTE_PRESENT) != 0 && q2 == pd_idx
            }),
            ({
                let e4 = self.pml4.entries@[spec_pml4_idx(vb)];
                let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                let e3 = self.pool@[q3].entries@[spec_pdpt_idx(vb)];
                let q2 = spec_phys_to_idx(self.pool_base, e3 & PAGE_MASK);
                (e4 & PTE_PRESENT) != 0 && (e3 & PTE_PRESENT) != 0 && q2 == pd_idx
            }),
        ensures
            spec_pml4_idx(va) == spec_pml4_idx(vb),
            spec_pdpt_idx(va) == spec_pdpt_idx(vb),
    {
        lemma_indices_in_bounds(va);
        lemma_indices_in_bounds(vb);
        let a4 = self.pml4.entries@[spec_pml4_idx(va)];
        let b4 = self.pml4.entries@[spec_pml4_idx(vb)];
        lemma_present_nonzero(a4);
        lemma_present_nonzero(b4);
        let qa3 = spec_phys_to_idx(self.pool_base, a4 & PAGE_MASK);
        let qb3 = spec_phys_to_idx(self.pool_base, b4 & PAGE_MASK);
        let a3 = self.pool@[qa3].entries@[spec_pdpt_idx(va)];
        let b3 = self.pool@[qb3].entries@[spec_pdpt_idx(vb)];
        lemma_present_nonzero(a3);
        lemma_present_nonzero(b3);
        assert(self.meta@[pd_idx].parent_idx == qa3 && self.meta@[pd_idx].slot == spec_pdpt_idx(va));
        assert(self.meta@[pd_idx].parent_idx == qb3 && self.meta@[pd_idx].slot == spec_pdpt_idx(vb));
        assert(qa3 == qb3);
        assert(self.meta@[qa3].slot == spec_pml4_idx(va));
        assert(self.meta@[qb3].slot == spec_pml4_idx(vb));
    }

    /// Helper: if two canonical paths reach the same `Pdpt` node `pdpt_idx`, they share `i4`.
    proof fn lemma_same_pdpt_same_upper_index(&self, va: u64, vb: u64, pdpt_idx: int)
        requires
            self.wf(),
            spec_is_canonical_48(va),
            spec_is_canonical_48(vb),
            0 <= pdpt_idx < self.pool_used as int,
            self.meta@[pdpt_idx].level == NodeLevel::Pdpt,
            ({
                let e4 = self.pml4.entries@[spec_pml4_idx(va)];
                let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                (e4 & PTE_PRESENT) != 0 && q3 == pdpt_idx
            }),
            ({
                let e4 = self.pml4.entries@[spec_pml4_idx(vb)];
                let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                (e4 & PTE_PRESENT) != 0 && q3 == pdpt_idx
            }),
        ensures
            spec_pml4_idx(va) == spec_pml4_idx(vb),
    {
        lemma_indices_in_bounds(va);
        lemma_indices_in_bounds(vb);
        let a4 = self.pml4.entries@[spec_pml4_idx(va)];
        let b4 = self.pml4.entries@[spec_pml4_idx(vb)];
        lemma_present_nonzero(a4);
        lemma_present_nonzero(b4);
        assert(self.meta@[pdpt_idx].slot == spec_pml4_idx(va));
        assert(self.meta@[pdpt_idx].slot == spec_pml4_idx(vb));
    }

    /// Allocate a fresh zeroed PDPT and install it at `pml4.entries[i4]` (lower half only: `i4 < 256`).
    fn alloc_pdpt(&mut self, i4: usize) -> (idx: usize)
        requires
            old(self).wf(),
            i4 < 256,
            (old(self).pml4.entries@[i4 as int] & PTE_PRESENT) == 0,
            old(self).pool_used < PT_POOL_PAGES,
        ensures
            final(self).wf(),
            idx == old(self).pool_used,
            idx < PT_POOL_PAGES,
            final(self).pool_used == old(self).pool_used + 1,
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).meta@[idx as int].level == NodeLevel::Pdpt,
            (final(self).pml4.entries@[i4 as int] & PTE_PRESENT) != 0,
            (final(self).pml4.entries@[i4 as int] & PTE_PS) == 0,
            (final(self).pml4.entries@[i4 as int] & PTE_WRITABLE) != 0,
            (final(self).pml4.entries@[i4 as int] & PTE_USER) == 0,
            (final(self).pml4.entries@[i4 as int] & PTE_NX) == 0,
            spec_phys_to_idx(
                final(self).pool_base,
                final(self).pml4.entries@[i4 as int] & PAGE_MASK,
            ) == idx as int,
            forall|j: int| 0 <= j < PT_ENTRIES && j != i4 as int ==>
                final(self).pml4.entries@[j] == old(self).pml4.entries@[j],
            forall|p: int| 0 <= p < old(self).pool_used as int ==>
                final(self).pool@[p] == old(self).pool@[p],
            forall|j: int| 0 <= j < PT_ENTRIES ==>
                final(self).pool@[idx as int].entries@[j] == 0u64,
            forall|va: u64| #[trigger] spec_translate_4level_arena(final(self), va)
                == spec_translate_4level_arena(old(self), va),
    {
        let idx = self.pool_used;
        self.zero_pool_slot(idx);
        let child_phys = self.pool_base + (idx as u64) * 4096u64;
        proof {
            self.lemma_pool_slot_phys_props(idx as int);
            lemma_combine_inter_flags(child_phys);
        }
        self.pml4.entries[i4] = child_phys | INTER_FLAGS;
        self.pool_used = idx + 1;
        self.meta = Ghost(self.meta@.push(ParentRef {
            level: NodeLevel::Pdpt,
            parent_idx: -1,
            slot: i4 as int,
        }));
        proof {
            assert(self.pml4.entries@[i4 as int] == (spec_arena_table_phys(self.pool_base, idx as int) | INTER_FLAGS));
            assert(spec_phys_to_idx(self.pool_base, self.pml4.entries@[i4 as int] & PAGE_MASK) == idx as int);
            assert(self.meta@[idx as int] == ParentRef {
                level: NodeLevel::Pdpt,
                parent_idx: -1,
                slot: i4 as int,
            });
            assert forall|k: int| 0 <= k < PT_ENTRIES implies
                (#[trigger] self.pml4.entries@[k]) == 0u64 || {
                    let e = self.pml4.entries@[k];
                    let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
                    &&& (e & PTE_PRESENT) != 0
                    &&& (e & PTE_PS) == 0
                    &&& (e & PTE_USER) == 0
                    &&& (e & PTE_GLOBAL) == 0
                    &&& (e & PTE_WRITABLE) != 0
                    &&& (e & PTE_NX) == 0
                    &&& 0 <= c < self.pool_used as int
                    &&& (e & !(PTE_ACCESSED | PTE_DIRTY))
                        == (spec_arena_table_phys(self.pool_base, c) | INTER_BASE_FLAGS)
                    &&& self.meta@[c] == ParentRef {
                        level: NodeLevel::Pdpt,
                        parent_idx: -1,
                        slot: k,
                    }
                } by {
                if k != i4 as int {
                    assert(self.pml4.entries@[k] == old(self).pml4.entries@[k]);
                    if old(self).pml4.entries@[k] != 0u64 {
                        let c = spec_phys_to_idx(self.pool_base, old(self).pml4.entries@[k] & PAGE_MASK);
                        assert(self.meta@[c] == old(self).meta@[c]);
                    }
                }
            }
            assert forall|va: u64|
                #[trigger] spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(old(self), va) by {
                lemma_indices_in_bounds(va);
                if spec_is_canonical_48(va) {
                    let j4 = spec_pml4_idx(va);
                    if j4 == i4 as int {
                        assert((0u64 & PTE_PRESENT) == 0u64) by (bit_vector);
                        assert(self.pool@[idx as int].entries@[spec_pdpt_idx(va)] == 0u64);
                    } else {
                        assert(self.pml4.entries@[j4] == old(self).pml4.entries@[j4]);
                        let e4 = old(self).pml4.entries@[j4];
                        if (e4 & PTE_PRESENT) != 0 {
                            lemma_present_nonzero(e4);
                            let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                            let e3 = old(self).pool@[q3].entries@[spec_pdpt_idx(va)];
                            if (e3 & PTE_PRESENT) != 0 {
                                lemma_present_nonzero(e3);
                                let q2 = spec_phys_to_idx(self.pool_base, e3 & PAGE_MASK);
                                let e2 = old(self).pool@[q2].entries@[spec_pd_idx(va)];
                                if (e2 & PTE_PRESENT) != 0 {
                                    lemma_present_nonzero(e2);
                                }
                            }
                        }
                    }
                }
            }
        }
        idx
    }

    /// Allocate a fresh zeroed PD and install it at `pool[pdpt_idx].entries[i3]`.
    fn alloc_pd(&mut self, pdpt_idx: usize, i3: usize) -> (idx: usize)
        requires
            old(self).wf(),
            pdpt_idx < old(self).pool_used,
            old(self).meta@[pdpt_idx as int].level == NodeLevel::Pdpt,
            i3 < PT_ENTRIES,
            (old(self).pool@[pdpt_idx as int].entries@[i3 as int] & PTE_PRESENT) == 0,
            old(self).pool_used < PT_POOL_PAGES,
        ensures
            final(self).wf(),
            idx == old(self).pool_used,
            idx < PT_POOL_PAGES,
            final(self).pool_used == old(self).pool_used + 1,
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).pml4 == old(self).pml4,
            final(self).meta@[idx as int].level == NodeLevel::Pd,
            final(self).meta@[pdpt_idx as int] == old(self).meta@[pdpt_idx as int],
            (final(self).pool@[pdpt_idx as int].entries@[i3 as int] & PTE_PRESENT) != 0,
            (final(self).pool@[pdpt_idx as int].entries@[i3 as int] & PTE_PS) == 0,
            (final(self).pool@[pdpt_idx as int].entries@[i3 as int] & PTE_WRITABLE) != 0,
            (final(self).pool@[pdpt_idx as int].entries@[i3 as int] & PTE_USER) == 0,
            (final(self).pool@[pdpt_idx as int].entries@[i3 as int] & PTE_NX) == 0,
            spec_phys_to_idx(
                final(self).pool_base,
                final(self).pool@[pdpt_idx as int].entries@[i3 as int] & PAGE_MASK,
            ) == idx as int,
            forall|j: int| 0 <= j < PT_ENTRIES && j != i3 as int ==>
                final(self).pool@[pdpt_idx as int].entries@[j]
                    == old(self).pool@[pdpt_idx as int].entries@[j],
            forall|p: int| 0 <= p < old(self).pool_used as int && p != pdpt_idx as int ==>
                final(self).pool@[p] == old(self).pool@[p],
            forall|j: int| 0 <= j < PT_ENTRIES ==>
                final(self).pool@[idx as int].entries@[j] == 0u64,
            forall|va: u64| #[trigger] spec_translate_4level_arena(final(self), va)
                == spec_translate_4level_arena(old(self), va),
    {
        let idx = self.pool_used;
        self.zero_pool_slot(idx);
        let child_phys = self.pool_base + (idx as u64) * 4096u64;
        proof {
            self.lemma_pool_slot_phys_props(idx as int);
            lemma_combine_inter_flags(child_phys);
        }
        self.pool[pdpt_idx].entries[i3] = child_phys | INTER_FLAGS;
        self.pool_used = idx + 1;
        self.meta = Ghost(self.meta@.push(ParentRef {
            level: NodeLevel::Pd,
            parent_idx: pdpt_idx as int,
            slot: i3 as int,
        }));
        proof {
            assert(self.pool@[pdpt_idx as int].entries@[i3 as int]
                == (spec_arena_table_phys(self.pool_base, idx as int) | INTER_FLAGS));
            assert(spec_phys_to_idx(
                self.pool_base,
                self.pool@[pdpt_idx as int].entries@[i3 as int] & PAGE_MASK,
            ) == idx as int);
            assert(self.meta@[idx as int] == ParentRef {
                level: NodeLevel::Pd,
                parent_idx: pdpt_idx as int,
                slot: i3 as int,
            });
            assert forall|p: int, k: int|
                0 <= p < self.pool_used as int && self.meta@[p].level == NodeLevel::Pdpt
                    && 0 <= k < PT_ENTRIES implies
                (#[trigger] self.pool@[p].entries@[k]) == 0u64 || {
                    let e = self.pool@[p].entries@[k];
                    let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
                    &&& (e & PTE_PRESENT) != 0
                    &&& (e & PTE_PS) == 0
                    &&& (e & PTE_USER) == 0
                    &&& (e & PTE_GLOBAL) == 0
                    &&& (e & PTE_WRITABLE) != 0
                    &&& (e & PTE_NX) == 0
                    &&& 0 <= c < self.pool_used as int
                    &&& (e & !(PTE_ACCESSED | PTE_DIRTY))
                        == (spec_arena_table_phys(self.pool_base, c) | INTER_BASE_FLAGS)
                    &&& self.meta@[c] == ParentRef {
                        level: NodeLevel::Pd,
                        parent_idx: p,
                        slot: k,
                    }
                } by {
                if p < idx as int && !(p == pdpt_idx as int && k == i3 as int) {
                    assert(self.pool@[p].entries@[k] == old(self).pool@[p].entries@[k]);
                    if old(self).pool@[p].entries@[k] != 0u64 {
                        let c = spec_phys_to_idx(self.pool_base, old(self).pool@[p].entries@[k] & PAGE_MASK);
                        assert(self.meta@[c] == old(self).meta@[c]);
                    }
                }
            }
            assert forall|va: u64|
                #[trigger] spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(old(self), va) by {
                lemma_indices_in_bounds(va);
                if spec_is_canonical_48(va) {
                    let j4 = spec_pml4_idx(va);
                    let e4 = old(self).pml4.entries@[j4];
                    if (e4 & PTE_PRESENT) != 0 {
                        lemma_present_nonzero(e4);
                        let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                        let j3 = spec_pdpt_idx(va);
                        if q3 == pdpt_idx as int && j3 == i3 as int {
                            assert((0u64 & PTE_PRESENT) == 0u64) by (bit_vector);
                            assert(self.pool@[idx as int].entries@[spec_pd_idx(va)] == 0u64);
                        } else {
                            let e3 = old(self).pool@[q3].entries@[j3];
                            assert(self.pool@[q3].entries@[j3] == e3);
                            if (e3 & PTE_PRESENT) != 0 {
                                lemma_present_nonzero(e3);
                                let q2 = spec_phys_to_idx(self.pool_base, e3 & PAGE_MASK);
                                assert(q2 != pdpt_idx as int);
                                let e2 = old(self).pool@[q2].entries@[spec_pd_idx(va)];
                                if (e2 & PTE_PRESENT) != 0 {
                                    lemma_present_nonzero(e2);
                                    let q1 = spec_phys_to_idx(self.pool_base, e2 & PAGE_MASK);
                                    assert(q1 != pdpt_idx as int);
                                }
                            }
                        }
                    }
                }
            }
        }
        idx
    }

    /// Allocate a fresh zeroed PT and install it at `pool[pd_idx].entries[i2]`.
    fn alloc_pt(&mut self, pd_idx: usize, i2: usize) -> (idx: usize)
        requires
            old(self).wf(),
            pd_idx < old(self).pool_used,
            old(self).meta@[pd_idx as int].level == NodeLevel::Pd,
            i2 < PT_ENTRIES,
            (old(self).pool@[pd_idx as int].entries@[i2 as int] & PTE_PRESENT) == 0,
            old(self).pool_used < PT_POOL_PAGES,
        ensures
            final(self).wf(),
            idx == old(self).pool_used,
            idx < PT_POOL_PAGES,
            final(self).pool_used == old(self).pool_used + 1,
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).pml4 == old(self).pml4,
            final(self).meta@[idx as int].level == NodeLevel::Pt,
            final(self).meta@[pd_idx as int] == old(self).meta@[pd_idx as int],
            (final(self).pool@[pd_idx as int].entries@[i2 as int] & PTE_PRESENT) != 0,
            (final(self).pool@[pd_idx as int].entries@[i2 as int] & PTE_PS) == 0,
            (final(self).pool@[pd_idx as int].entries@[i2 as int] & PTE_WRITABLE) != 0,
            (final(self).pool@[pd_idx as int].entries@[i2 as int] & PTE_USER) == 0,
            (final(self).pool@[pd_idx as int].entries@[i2 as int] & PTE_NX) == 0,
            spec_phys_to_idx(
                final(self).pool_base,
                final(self).pool@[pd_idx as int].entries@[i2 as int] & PAGE_MASK,
            ) == idx as int,
            forall|j: int| 0 <= j < PT_ENTRIES && j != i2 as int ==>
                final(self).pool@[pd_idx as int].entries@[j]
                    == old(self).pool@[pd_idx as int].entries@[j],
            forall|p: int| 0 <= p < old(self).pool_used as int && p != pd_idx as int ==>
                final(self).pool@[p] == old(self).pool@[p],
            forall|j: int| 0 <= j < PT_ENTRIES ==>
                final(self).pool@[idx as int].entries@[j] == 0u64,
            forall|va: u64| #[trigger] spec_translate_4level_arena(final(self), va)
                == spec_translate_4level_arena(old(self), va),
    {
        let idx = self.pool_used;
        self.zero_pool_slot(idx);
        let child_phys = self.pool_base + (idx as u64) * 4096u64;
        proof {
            self.lemma_pool_slot_phys_props(idx as int);
            lemma_combine_inter_flags(child_phys);
        }
        self.pool[pd_idx].entries[i2] = child_phys | INTER_FLAGS;
        self.pool_used = idx + 1;
        self.meta = Ghost(self.meta@.push(ParentRef {
            level: NodeLevel::Pt,
            parent_idx: pd_idx as int,
            slot: i2 as int,
        }));
        proof {
            assert(self.pool@[pd_idx as int].entries@[i2 as int]
                == (spec_arena_table_phys(self.pool_base, idx as int) | INTER_FLAGS));
            assert(spec_phys_to_idx(
                self.pool_base,
                self.pool@[pd_idx as int].entries@[i2 as int] & PAGE_MASK,
            ) == idx as int);
            assert(self.meta@[idx as int] == ParentRef {
                level: NodeLevel::Pt,
                parent_idx: pd_idx as int,
                slot: i2 as int,
            });
            assert forall|p: int, k: int|
                0 <= p < self.pool_used as int && self.meta@[p].level == NodeLevel::Pd
                    && 0 <= k < PT_ENTRIES implies
                (#[trigger] self.pool@[p].entries@[k]) == 0u64 || {
                    let e = self.pool@[p].entries@[k];
                    let c = spec_phys_to_idx(self.pool_base, e & PAGE_MASK);
                    &&& (e & PTE_PRESENT) != 0
                    &&& (e & PTE_PS) == 0
                    &&& (e & PTE_USER) == 0
                    &&& (e & PTE_GLOBAL) == 0
                    &&& (e & PTE_WRITABLE) != 0
                    &&& (e & PTE_NX) == 0
                    &&& 0 <= c < self.pool_used as int
                    &&& (e & !(PTE_ACCESSED | PTE_DIRTY))
                        == (spec_arena_table_phys(self.pool_base, c) | INTER_BASE_FLAGS)
                    &&& self.meta@[c] == ParentRef {
                        level: NodeLevel::Pt,
                        parent_idx: p,
                        slot: k,
                    }
                } by {
                if p < idx as int && !(p == pd_idx as int && k == i2 as int) {
                    assert(self.pool@[p].entries@[k] == old(self).pool@[p].entries@[k]);
                    if old(self).pool@[p].entries@[k] != 0u64 {
                        let c = spec_phys_to_idx(self.pool_base, old(self).pool@[p].entries@[k] & PAGE_MASK);
                        assert(self.meta@[c] == old(self).meta@[c]);
                    }
                }
            }
            assert forall|va: u64|
                #[trigger] spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(old(self), va) by {
                lemma_indices_in_bounds(va);
                if spec_is_canonical_48(va) {
                    let j4 = spec_pml4_idx(va);
                    let e4 = old(self).pml4.entries@[j4];
                    if (e4 & PTE_PRESENT) != 0 {
                        lemma_present_nonzero(e4);
                        let q3 = spec_phys_to_idx(self.pool_base, e4 & PAGE_MASK);
                        assert(q3 != pd_idx as int);
                        let e3 = old(self).pool@[q3].entries@[spec_pdpt_idx(va)];
                        if (e3 & PTE_PRESENT) != 0 {
                            lemma_present_nonzero(e3);
                            let q2 = spec_phys_to_idx(self.pool_base, e3 & PAGE_MASK);
                            let j2 = spec_pd_idx(va);
                            if q2 == pd_idx as int && j2 == i2 as int {
                                assert((0u64 & PTE_PRESENT) == 0u64) by (bit_vector);
                                assert(self.pool@[idx as int].entries@[spec_pt_idx(va)] == 0u64);
                            } else {
                                let e2 = old(self).pool@[q2].entries@[j2];
                                assert(self.pool@[q2].entries@[j2] == e2);
                                if (e2 & PTE_PRESENT) != 0 {
                                    lemma_present_nonzero(e2);
                                    let q1 = spec_phys_to_idx(self.pool_base, e2 & PAGE_MASK);
                                    assert(q1 != pd_idx as int);
                                }
                            }
                        }
                    }
                }
            }
        }
        idx
    }

    /// Write a validated 4 KiB leaf entry at `pool[pt_idx].entries[i1]`.
    fn write_leaf_pte(&mut self, pt_idx: usize, i1: usize, phys: u64, flags: u64)
        requires
            old(self).wf(),
            pt_idx < old(self).pool_used,
            old(self).meta@[pt_idx as int].level == NodeLevel::Pt,
            i1 < PT_ENTRIES,
            phys != 0,
            (phys & 0xfffu64) == 0,
            (phys as int) < spec_phys_limit(old(self).max_phys_bits),
            spec_valid_leaf_flags(flags),
        ensures
            final(self).wf(),
            final(self).pml4 == old(self).pml4,
            final(self).pool_used == old(self).pool_used,
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).meta == old(self).meta,
            final(self).pool@[pt_idx as int].entries@[i1 as int] == (phys | flags),
            forall|j: int| 0 <= j < PT_ENTRIES && j != i1 as int ==>
                final(self).pool@[pt_idx as int].entries@[j]
                    == old(self).pool@[pt_idx as int].entries@[j],
            forall|p: int| 0 <= p < old(self).pool_used as int && p != pt_idx as int ==>
                final(self).pool@[p] == old(self).pool@[p],
    {
        proof {
            lemma_phys_limit_bounds(self.max_phys_bits);
            lemma_combine_phys_and_flags(phys, flags);
        }
        self.pool[pt_idx].entries[i1] = phys | flags;
        proof {
            let e = self.pool@[pt_idx as int].entries@[i1 as int];
            assert((e & PAGE_MASK) == phys);
            assert((e & !ALLOWED_LEAF_FLAGS & !PAGE_MASK) == 0);
            assert(spec_leaf_wx_ok(e));
        }
    }

    /// Clear a 4 KiB leaf entry at `pool[pt_idx].entries[i1]`.
    fn clear_leaf_pte(&mut self, pt_idx: usize, i1: usize)
        requires
            old(self).wf(),
            pt_idx < old(self).pool_used,
            old(self).meta@[pt_idx as int].level == NodeLevel::Pt,
            i1 < PT_ENTRIES,
        ensures
            final(self).wf(),
            final(self).pml4 == old(self).pml4,
            final(self).pool_used == old(self).pool_used,
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).meta == old(self).meta,
            final(self).pool@[pt_idx as int].entries@[i1 as int] == 0u64,
            forall|j: int| 0 <= j < PT_ENTRIES && j != i1 as int ==>
                final(self).pool@[pt_idx as int].entries@[j]
                    == old(self).pool@[pt_idx as int].entries@[j],
            forall|p: int| 0 <= p < old(self).pool_used as int && p != pt_idx as int ==>
                final(self).pool@[p] == old(self).pool@[p],
    {
        self.pool[pt_idx].entries[i1] = 0u64;
    }

    /// Ensure the 3-level intermediate path `(i4, i3, i2)` exists without changing any translation.
    fn ensure_pt_for_page(&mut self, i4: usize, i3: usize, i2: usize) -> (path: (usize, usize, usize))
        requires
            old(self).wf(),
            i4 < 256,
            i3 < PT_ENTRIES,
            i2 < PT_ENTRIES,
            ({
                let e4 = old(self).pml4.entries@[i4 as int];
                let need: int = if (e4 & PTE_PRESENT) == 0 {
                    3
                } else {
                    let q3 = spec_phys_to_idx(old(self).pool_base, e4 & PAGE_MASK);
                    let e3 = old(self).pool@[q3].entries@[i3 as int];
                    if (e3 & PTE_PRESENT) == 0 {
                        2
                    } else {
                        let q2 = spec_phys_to_idx(old(self).pool_base, e3 & PAGE_MASK);
                        let e2 = old(self).pool@[q2].entries@[i2 as int];
                        if (e2 & PTE_PRESENT) == 0 { 1 } else { 0 }
                    }
                };
                need <= PT_POOL_PAGES - old(self).pool_used
            }),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).pool_used >= old(self).pool_used,
            final(self).pool_used <= old(self).pool_used + 3,
            path.0 < final(self).pool_used,
            path.1 < final(self).pool_used,
            path.2 < final(self).pool_used,
            final(self).meta@[path.0 as int].level == NodeLevel::Pdpt,
            final(self).meta@[path.1 as int].level == NodeLevel::Pd,
            final(self).meta@[path.2 as int].level == NodeLevel::Pt,
            (final(self).pml4.entries@[i4 as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                final(self).pool_base,
                final(self).pml4.entries@[i4 as int] & PAGE_MASK,
            ) == path.0 as int,
            (final(self).pool@[path.0 as int].entries@[i3 as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                final(self).pool_base,
                final(self).pool@[path.0 as int].entries@[i3 as int] & PAGE_MASK,
            ) == path.1 as int,
            (final(self).pool@[path.1 as int].entries@[i2 as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                final(self).pool_base,
                final(self).pool@[path.1 as int].entries@[i2 as int] & PAGE_MASK,
            ) == path.2 as int,
            forall|va: u64| #[trigger] spec_translate_4level_arena(final(self), va)
                == spec_translate_4level_arena(old(self), va),
    {
        let pdpt_idx: usize = if (self.pml4.entries[i4] & PTE_PRESENT) == 0 {
            self.alloc_pdpt(i4)
        } else {
            self.resolve_pml4_child(i4)
        };
        let ghost s1 = *self;
        let pd_idx: usize = if (self.pool[pdpt_idx].entries[i3] & PTE_PRESENT) == 0 {
            self.alloc_pd(pdpt_idx, i3)
        } else {
            self.resolve_pdpt_child(pdpt_idx, i3)
        };
        let ghost s2 = *self;
        let pt_idx: usize = if (self.pool[pd_idx].entries[i2] & PTE_PRESENT) == 0 {
            self.alloc_pt(pd_idx, i2)
        } else {
            self.resolve_pd_child(pd_idx, i2)
        };
        proof {
            assert forall|va: u64|
                #[trigger] spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(old(self), va) by {
                assert(spec_translate_4level_arena(&s1, va) == spec_translate_4level_arena(old(self), va));
                assert(spec_translate_4level_arena(&s2, va) == spec_translate_4level_arena(&s1, va));
            }
        }
        (pdpt_idx, pd_idx, pt_idx)
    }

    /// Write a leaf PTE on an already-materialized path and prove exact single-page framing.
    fn write_leaf_with_frame(
        &mut self,
        _vaddr: Ghost<u64>,
        _pdpt_idx: Ghost<usize>,
        _pd_idx: Ghost<usize>,
        pt_idx: usize,
        _i4: Ghost<usize>,
        _i3: Ghost<usize>,
        _i2: Ghost<usize>,
        i1: usize,
        phys: u64,
        flags: u64,
    )
        requires
            old(self).wf(),
            spec_is_canonical_lower(_vaddr@),
            (_vaddr@ & 0xfffu64) == 0,
            phys != 0,
            (phys & 0xfffu64) == 0,
            (phys as int) < spec_phys_limit(old(self).max_phys_bits),
            spec_valid_leaf_flags(flags),
            _i4@ as int == spec_pml4_idx(_vaddr@),
            _i3@ as int == spec_pdpt_idx(_vaddr@),
            _i2@ as int == spec_pd_idx(_vaddr@),
            i1 as int == spec_pt_idx(_vaddr@),
            _i4@ < PT_ENTRIES && _i3@ < PT_ENTRIES && _i2@ < PT_ENTRIES && i1 < PT_ENTRIES,
            _pdpt_idx@ < old(self).pool_used,
            _pd_idx@ < old(self).pool_used,
            pt_idx < old(self).pool_used,
            old(self).meta@[_pdpt_idx@ as int].level == NodeLevel::Pdpt,
            old(self).meta@[_pd_idx@ as int].level == NodeLevel::Pd,
            old(self).meta@[pt_idx as int].level == NodeLevel::Pt,
            (old(self).pml4.entries@[_i4@ as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                old(self).pool_base,
                old(self).pml4.entries@[_i4@ as int] & PAGE_MASK,
            ) == _pdpt_idx@ as int,
            (old(self).pool@[_pdpt_idx@ as int].entries@[_i3@ as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                old(self).pool_base,
                old(self).pool@[_pdpt_idx@ as int].entries@[_i3@ as int] & PAGE_MASK,
            ) == _pd_idx@ as int,
            (old(self).pool@[_pd_idx@ as int].entries@[_i2@ as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                old(self).pool_base,
                old(self).pool@[_pd_idx@ as int].entries@[_i2@ as int] & PAGE_MASK,
            ) == pt_idx as int,
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).pool_used == old(self).pool_used,
            forall|va: u64| (va >> 12u64) == (_vaddr@ >> 12u64) ==>
                #[trigger] spec_translate_4level_arena(final(self), va) == Some(Translation {
                    phys: (phys + spec_page_off_4k(va)) as u64,
                    writable: (flags & PTE_WRITABLE) != 0,
                    executable: (flags & PTE_NX) == 0,
                    user: false,
                    pwt: (flags & PTE_PWT) != 0,
                    pcd: (flags & PTE_PCD) != 0,
                    global: false,
                    is_huge: false,
                }),
            forall|va: u64| (va >> 12u64) != (_vaddr@ >> 12u64) ==>
                #[trigger] spec_translate_4level_arena(final(self), va)
                    == spec_translate_4level_arena(old(self), va),
    {
        let ghost pre_pool = self.pool;
        self.write_leaf_pte(pt_idx, i1, phys, flags);
        proof {
            lemma_phys_limit_bounds(self.max_phys_bits);
            lemma_combine_phys_and_flags(phys, flags);
            let e4_w = self.pml4.entries@[_i4@ as int];
            let e3_w = self.pool@[_pdpt_idx@ as int].entries@[_i3@ as int];
            let e2_w = self.pool@[_pd_idx@ as int].entries@[_i2@ as int];
            lemma_present_nonzero(e4_w);
            lemma_present_nonzero(e3_w);
            lemma_present_nonzero(e2_w);
            assert forall|va: u64| (va >> 12u64) == (_vaddr@ >> 12u64) implies
                #[trigger] spec_translate_4level_arena(self, va) == Some(Translation {
                    phys: (phys + spec_page_off_4k(va)) as u64,
                    writable: (flags & PTE_WRITABLE) != 0,
                    executable: (flags & PTE_NX) == 0,
                    user: false,
                    pwt: (flags & PTE_PWT) != 0,
                    pcd: (flags & PTE_PCD) != 0,
                    global: false,
                    is_huge: false,
                }) by {
                lemma_same_page_same_indices(va, _vaddr@);
                lemma_indices_in_bounds(va);
                let vv = _vaddr@;
                assert(va < CANONICAL_LOWER_LIMIT) by (bit_vector)
                    requires
                        (va >> 12u64) == (vv >> 12u64),
                        vv < 0x0000_8000_0000_0000u64;
                lemma_or_eq_add_4k(phys, spec_page_off_4k(va));
            }
            assert forall|va: u64| (va >> 12u64) != (_vaddr@ >> 12u64) implies
                #[trigger] spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(old(self), va) by {
                if spec_is_canonical_48(va) {
                    lemma_distinct_pages_differ_in_index(va, _vaddr@);
                    lemma_indices_in_bounds(va);
                    let a4 = self.pml4.entries@[spec_pml4_idx(va)];
                    if (a4 & PTE_PRESENT) != 0 {
                        lemma_present_nonzero(a4);
                        let q3 = spec_phys_to_idx(self.pool_base, a4 & PAGE_MASK);
                        assert(q3 != pt_idx as int);
                        let a3 = self.pool@[q3].entries@[spec_pdpt_idx(va)];
                        if (a3 & PTE_PRESENT) != 0 {
                            lemma_present_nonzero(a3);
                            let q2 = spec_phys_to_idx(self.pool_base, a3 & PAGE_MASK);
                            assert(q2 != pt_idx as int);
                            let a2 = self.pool@[q2].entries@[spec_pd_idx(va)];
                            if (a2 & PTE_PRESENT) != 0 {
                                lemma_present_nonzero(a2);
                                let q1 = spec_phys_to_idx(self.pool_base, a2 & PAGE_MASK);
                                if q1 == pt_idx as int {
                                    self.lemma_same_pt_same_upper_indices(va, _vaddr@, pt_idx as int);
                                    assert(spec_pt_idx(va) != i1 as int);
                                    assert(self.pool@[q1].entries@[spec_pt_idx(va)]
                                        == pre_pool@[q1].entries@[spec_pt_idx(va)]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// Map a single 4 KiB page `vaddr -> phys` with strictly validated `W^X` leaf flags.
    ///
    /// Preserves `self.wf()` and leaves every other 4 KiB page's translation completely unchanged.
    pub fn map_page_4k(&mut self, vaddr: u64, phys: u64, flags: u64) -> (res: Result<(), MmuError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).pool_used >= old(self).pool_used,
            final(self).pool_used <= old(self).pool_used + 3,
            match res {
                Ok(()) => {
                    &&& spec_is_canonical_lower(vaddr)
                    &&& (vaddr & 0xfffu64) == 0
                    &&& phys != 0
                    &&& (phys & 0xfffu64) == 0
                    &&& (phys as int) < spec_phys_limit(final(self).max_phys_bits)
                    &&& spec_valid_leaf_flags(flags)
                    &&& forall|va: u64| (va >> 12u64) == (vaddr >> 12u64) ==>
                        #[trigger] spec_translate_4level_arena(final(self), va) == Some(Translation {
                            phys: (phys + spec_page_off_4k(va)) as u64,
                            writable: (flags & PTE_WRITABLE) != 0,
                            executable: (flags & PTE_NX) == 0,
                            user: false,
                            pwt: (flags & PTE_PWT) != 0,
                            pcd: (flags & PTE_PCD) != 0,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|va: u64| (va >> 12u64) != (vaddr >> 12u64) ==>
                        #[trigger] spec_translate_4level_arena(final(self), va)
                            == spec_translate_4level_arena(old(self), va)
                },
                Err(_) => {
                    forall|va: u64| #[trigger] spec_translate_4level_arena(final(self), va)
                        == spec_translate_4level_arena(old(self), va)
                },
            },
    {
        if vaddr >= CANONICAL_LOWER_LIMIT {
            return Err(MmuError::NonCanonicalAddress);
        }
        if (vaddr & 0xfffu64) != 0 || (phys & 0xfffu64) != 0 {
            return Err(MmuError::UnalignedAddress);
        }
        if phys == 0 {
            return Err(MmuError::OverlapsNullPage);
        }
        let limit = phys_limit_exec(self.max_phys_bits);
        if phys >= limit {
            return Err(MmuError::PhysOutOfRange);
        }
        if (flags & PTE_PRESENT) == 0 || (flags & !ALLOWED_LEAF_FLAGS) != 0 {
            return Err(MmuError::InvalidFlags);
        }
        if (flags & PTE_WRITABLE) != 0 && (flags & PTE_NX) == 0 {
            return Err(MmuError::WxViolation);
        }

        let (i4, i3, i2, i1) = split_indices(vaddr);
        proof { lemma_lower_canonical_pml4_lt_256(vaddr); }

        // Pre-check exact number of missing intermediate tables so we fail atomically
        // without allocating partial tables if the pool is full.
        let mut need: usize = 0;
        let pml4e_init = self.pml4.entries[i4];
        if (pml4e_init & PTE_PRESENT) == 0 {
            need = 3;
        } else {
            let pdpt_idx = self.resolve_pml4_child(i4);
            let pdpte_init = self.pool[pdpt_idx].entries[i3];
            if (pdpte_init & PTE_PRESENT) == 0 {
                need = 2;
            } else {
                let pd_idx = self.resolve_pdpt_child(pdpt_idx, i3);
                let pde_init = self.pool[pd_idx].entries[i2];
                if (pde_init & PTE_PRESENT) == 0 {
                    need = 1;
                }
            }
        }
        if need > PT_POOL_PAGES - self.pool_used {
            return Err(MmuError::PoolExhausted);
        }

        let (_pdpt_idx, _pd_idx, pt_idx) = self.ensure_pt_for_page(i4, i3, i2);
        self.write_leaf_with_frame(
            Ghost(vaddr),
            Ghost(_pdpt_idx),
            Ghost(_pd_idx),
            pt_idx,
            Ghost(i4),
            Ghost(i3),
            Ghost(i2),
            i1,
            phys,
            flags,
        );
        Ok(())
    }

    /// Clear a leaf PTE on an already-materialized path and prove exact single-page framing.
    fn clear_leaf_with_frame(
        &mut self,
        _aligned: Ghost<u64>,
        _pdpt_idx: Ghost<usize>,
        _pd_idx: Ghost<usize>,
        pt_idx: usize,
        _i4: Ghost<usize>,
        _i3: Ghost<usize>,
        _i2: Ghost<usize>,
        i1: usize,
    )
        requires
            old(self).wf(),
            spec_is_canonical_lower(_aligned@),
            (_aligned@ & 0xfffu64) == 0,
            _i4@ as int == spec_pml4_idx(_aligned@),
            _i3@ as int == spec_pdpt_idx(_aligned@),
            _i2@ as int == spec_pd_idx(_aligned@),
            i1 as int == spec_pt_idx(_aligned@),
            _i4@ < PT_ENTRIES && _i3@ < PT_ENTRIES && _i2@ < PT_ENTRIES && i1 < PT_ENTRIES,
            _pdpt_idx@ < old(self).pool_used,
            _pd_idx@ < old(self).pool_used,
            pt_idx < old(self).pool_used,
            old(self).meta@[_pdpt_idx@ as int].level == NodeLevel::Pdpt,
            old(self).meta@[_pd_idx@ as int].level == NodeLevel::Pd,
            old(self).meta@[pt_idx as int].level == NodeLevel::Pt,
            (old(self).pml4.entries@[_i4@ as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                old(self).pool_base,
                old(self).pml4.entries@[_i4@ as int] & PAGE_MASK,
            ) == _pdpt_idx@ as int,
            (old(self).pool@[_pdpt_idx@ as int].entries@[_i3@ as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                old(self).pool_base,
                old(self).pool@[_pdpt_idx@ as int].entries@[_i3@ as int] & PAGE_MASK,
            ) == _pd_idx@ as int,
            (old(self).pool@[_pd_idx@ as int].entries@[_i2@ as int] & PTE_PRESENT) != 0,
            spec_phys_to_idx(
                old(self).pool_base,
                old(self).pool@[_pd_idx@ as int].entries@[_i2@ as int] & PAGE_MASK,
            ) == pt_idx as int,
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).pool_used == old(self).pool_used,
            forall|va: u64| (va >> 12u64) == (_aligned@ >> 12u64) ==>
                #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>,
            forall|va: u64| (va >> 12u64) != (_aligned@ >> 12u64) ==>
                #[trigger] spec_translate_4level_arena(final(self), va)
                    == spec_translate_4level_arena(old(self), va),
    {
        let ghost pre_pool = self.pool;
        let ghost pml4e = self.pml4.entries@[_i4@ as int];
        let ghost pdpte = self.pool@[_pdpt_idx@ as int].entries@[_i3@ as int];
        let ghost pde = self.pool@[_pd_idx@ as int].entries@[_i2@ as int];
        self.clear_leaf_pte(pt_idx, i1);
        proof {
            assert((0u64 & PTE_PRESENT) == 0u64) by (bit_vector);
            lemma_present_nonzero(pml4e);
            lemma_present_nonzero(pdpte);
            lemma_present_nonzero(pde);
            assert forall|va: u64| (va >> 12u64) == (_aligned@ >> 12u64) implies
                #[trigger] spec_translate_4level_arena(self, va) == None::<Translation> by {
                lemma_same_page_same_indices(va, _aligned@);
                lemma_indices_in_bounds(va);
                if spec_is_canonical_48(va) {
                    assert(self.pml4.entries@[_i4@ as int] == pml4e);
                    assert(self.pool@[_pdpt_idx@ as int].entries@[_i3@ as int] == pdpte);
                    assert(self.pool@[_pd_idx@ as int].entries@[_i2@ as int] == pde);
                    assert(self.pool@[pt_idx as int].entries@[i1 as int] == 0u64);
                }
            }
            assert forall|va: u64| (va >> 12u64) != (_aligned@ >> 12u64) implies
                #[trigger] spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(old(self), va) by {
                if spec_is_canonical_48(va) {
                    lemma_distinct_pages_differ_in_index(va, _aligned@);
                    lemma_indices_in_bounds(va);
                    let a4 = self.pml4.entries@[spec_pml4_idx(va)];
                    if (a4 & PTE_PRESENT) != 0 {
                        lemma_present_nonzero(a4);
                        let q3 = spec_phys_to_idx(self.pool_base, a4 & PAGE_MASK);
                        assert(q3 != pt_idx as int);
                        let a3 = self.pool@[q3].entries@[spec_pdpt_idx(va)];
                        if (a3 & PTE_PRESENT) != 0 {
                            lemma_present_nonzero(a3);
                            let q2 = spec_phys_to_idx(self.pool_base, a3 & PAGE_MASK);
                            assert(q2 != pt_idx as int);
                            let a2 = self.pool@[q2].entries@[spec_pd_idx(va)];
                            if (a2 & PTE_PRESENT) != 0 {
                                lemma_present_nonzero(a2);
                                let q1 = spec_phys_to_idx(self.pool_base, a2 & PAGE_MASK);
                                if q1 == pt_idx as int {
                                    self.lemma_same_pt_same_upper_indices(va, _aligned@, pt_idx as int);
                                    assert(spec_pt_idx(va) != i1 as int);
                                    assert(self.pool@[q1].entries@[spec_pt_idx(va)]
                                        == pre_pool@[q1].entries@[spec_pt_idx(va)]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// Unmap the 4 KiB page containing `page_addr` without allocating pool pages.
    /// Returns `true` iff a present leaf entry was cleared (so caller can run `invlpg`).
    pub fn unmap_page_4k(&mut self, page_addr: u64) -> (res: Result<bool, MmuError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            final(self).pool_used == old(self).pool_used,
            match res {
                Ok(_) => {
                    &&& spec_is_canonical_lower(page_addr)
                    &&& forall|va: u64| (va >> 12u64) == (page_addr >> 12u64) ==>
                        #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>
                    &&& forall|va: u64| (va >> 12u64) != (page_addr >> 12u64) ==>
                        #[trigger] spec_translate_4level_arena(final(self), va)
                            == spec_translate_4level_arena(old(self), va)
                },
                Err(_) => {
                    forall|va: u64| #[trigger] spec_translate_4level_arena(final(self), va)
                        == spec_translate_4level_arena(old(self), va)
                },
            },
    {
        if page_addr >= CANONICAL_LOWER_LIMIT {
            return Err(MmuError::NonCanonicalAddress);
        }
        let aligned = page_addr & !0xfffu64;
        proof { lemma_align_down_4k_props(page_addr); }
        let (i4, i3, i2, i1) = split_indices(aligned);

        let pml4e = self.pml4.entries[i4];
        if (pml4e & PTE_PRESENT) == 0 {
            proof {
                assert forall|va: u64| (va >> 12u64) == (page_addr >> 12u64) implies
                    #[trigger] spec_translate_4level_arena(self, va) == None::<Translation> by {
                    lemma_same_page_same_indices(va, aligned);
                }
            }
            return Ok(false);
        }
        let pdpt_idx = self.resolve_pml4_child(i4);
        let pdpte = self.pool[pdpt_idx].entries[i3];
        if (pdpte & PTE_PRESENT) == 0 {
            proof {
                assert forall|va: u64| (va >> 12u64) == (page_addr >> 12u64) implies
                    #[trigger] spec_translate_4level_arena(self, va) == None::<Translation> by {
                    lemma_same_page_same_indices(va, aligned);
                }
            }
            return Ok(false);
        }
        let pd_idx = self.resolve_pdpt_child(pdpt_idx, i3);
        let pde = self.pool[pd_idx].entries[i2];
        if (pde & PTE_PRESENT) == 0 {
            proof {
                assert forall|va: u64| (va >> 12u64) == (page_addr >> 12u64) implies
                    #[trigger] spec_translate_4level_arena(self, va) == None::<Translation> by {
                    lemma_same_page_same_indices(va, aligned);
                }
            }
            return Ok(false);
        }
        let pt_idx = self.resolve_pd_child(pd_idx, i2);
        let old_pte = self.pool[pt_idx].entries[i1];
        if (old_pte & PTE_PRESENT) == 0 {
            proof {
                assert forall|va: u64| (va >> 12u64) == (page_addr >> 12u64) implies
                    #[trigger] spec_translate_4level_arena(self, va) == None::<Translation> by {
                    lemma_same_page_same_indices(va, aligned);
                }
            }
            return Ok(false);
        }

        self.clear_leaf_with_frame(
            Ghost(aligned),
            Ghost(pdpt_idx),
            Ghost(pd_idx),
            pt_idx,
            Ghost(i4),
            Ghost(i3),
            Ghost(i2),
            i1,
        );
        Ok(true)
    }

    /// Proof helper: any `va` outside `[base, base + 4096)` has a different 4 KiB page index.
    pub(crate) proof fn lemma_outside_aligned_page_shift(va: u64, base: u64)
        requires
            base % 4096u64 == 0u64,
            base <= u64::MAX - 4096u64,
            va < base || (va as int) >= (base as int) + 4096,
        ensures
            (va >> 12u64) != (base >> 12u64),
    {
        assert((va >> 12u64) != (base >> 12u64)) by (bit_vector)
            requires
                base % 4096u64 == 0u64,
                base <= u64::MAX - 4096u64,
                va < base || va >= add(base, 4096u64);
    }

    /// Map one 4 KiB page inside `map_range_identity` and extend the mapped prefix invariant.
    fn map_range_step(
        &mut self,
        _base_arena: Ghost<&PageTableArena>,
        _page_start: Ghost<usize>,
        addr: usize,
        flags: u64,
    ) -> (res: Result<(), MmuError>)
        requires
            old(self).wf(),
            spec_valid_leaf_flags(flags),
            _page_start@ != 0,
            _page_start@ % PAGE_SIZE == 0,
            addr % PAGE_SIZE == 0,
            _page_start@ <= addr,
            (addr as u64) + 4096u64 <= CANONICAL_LOWER_LIMIT,
            (addr as int) < spec_phys_limit(old(self).max_phys_bits),
            forall|va: u64| _page_start@ as int <= (va as int) && (va as int) < addr as int ==>
                #[trigger] spec_translate_4level_arena(old(self), va) == Some(Translation {
                    phys: va,
                    writable: (flags & PTE_WRITABLE) != 0,
                    executable: (flags & PTE_NX) == 0,
                    user: false,
                    pwt: (flags & PTE_PWT) != 0,
                    pcd: (flags & PTE_PCD) != 0,
                    global: false,
                    is_huge: false,
                }),
            forall|va: u64| (va as int) < _page_start@ as int || (va as int) >= addr as int ==>
                #[trigger] spec_translate_4level_arena(old(self), va)
                    == spec_translate_4level_arena(_base_arena@, va),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok(()) => {
                    &&& forall|va: u64|
                        _page_start@ as int <= (va as int) && (va as int) < (addr + PAGE_SIZE) as int ==>
                        #[trigger] spec_translate_4level_arena(final(self), va) == Some(Translation {
                            phys: va,
                            writable: (flags & PTE_WRITABLE) != 0,
                            executable: (flags & PTE_NX) == 0,
                            user: false,
                            pwt: (flags & PTE_PWT) != 0,
                            pcd: (flags & PTE_PCD) != 0,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|va: u64|
                        (va as int) < _page_start@ as int || (va as int) >= (addr + PAGE_SIZE) as int ==>
                        #[trigger] spec_translate_4level_arena(final(self), va)
                            == spec_translate_4level_arena(_base_arena@, va)
                },
                Err(_) => true,
            },
    {
        let res = self.map_page_4k(addr as u64, addr as u64, flags);
        if let Err(e) = res {
            return Err(e);
        }
        proof {
            let a64 = addr as u64;
            lemma_aligned_mod_4k(a64);
            assert forall|va: u64|
                _page_start@ as int <= (va as int) && (va as int) < (addr + PAGE_SIZE) as int implies
                #[trigger] spec_translate_4level_arena(self, va) == Some(Translation {
                    phys: va,
                    writable: (flags & PTE_WRITABLE) != 0,
                    executable: (flags & PTE_NX) == 0,
                    user: false,
                    pwt: (flags & PTE_PWT) != 0,
                    pcd: (flags & PTE_PCD) != 0,
                    global: false,
                    is_huge: false,
                }) by {
                if (va as int) < addr as int {
                    Self::lemma_outside_aligned_page_shift(va, a64);
                } else {
                    let off = (va - a64) as u64;
                    lemma_add_off_same_page(a64, off);
                    assert(a64 + off == va);
                }
            }
            assert forall|va: u64|
                (va as int) < _page_start@ as int || (va as int) >= (addr + PAGE_SIZE) as int implies
                #[trigger] spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(_base_arena@, va) by {
                Self::lemma_outside_aligned_page_shift(va, a64);
            }
        }
        Ok(())
    }

    /// Identity-map all 4 KiB pages covering `[start, start + len)` with strictly validated `W^X` flags.
    ///
    /// Rejects page `0x0`, overflows, non-canonical addresses, `>= MAXPHYADDR`, and RWX flags.
    pub fn map_range_identity(
        &mut self,
        start: usize,
        len: usize,
        flags: u64,
    ) -> (res: Result<(usize, usize), MmuError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok((ps, pe)) => {
                    &&& spec_valid_leaf_flags(flags)
                    &&& (len == 0 ==> ps == 0 && pe == 0)
                    &&& (len > 0 ==> {
                        &&& ps != 0
                        &&& ps == ((start as u64) & !0xfffu64) as usize
                        &&& pe == ((((start + len) + 4095) as u64) & !0xfffu64) as usize
                        &&& pe as int == (((start as int + len as int + 4095) / 4096) * 4096)
                        &&& ps % PAGE_SIZE == 0
                        &&& pe % PAGE_SIZE == 0
                        &&& ps <= start
                        &&& start + len <= pe
                        &&& pe <= CANONICAL_LOWER_LIMIT as int
                        &&& pe <= spec_phys_limit(final(self).max_phys_bits)
                        &&& forall|va: u64| ps as int <= (va as int) && (va as int) < pe as int ==>
                            #[trigger] spec_translate_4level_arena(final(self), va) == Some(Translation {
                                phys: va,
                                writable: (flags & PTE_WRITABLE) != 0,
                                executable: (flags & PTE_NX) == 0,
                                user: false,
                                pwt: (flags & PTE_PWT) != 0,
                                pcd: (flags & PTE_PCD) != 0,
                                global: false,
                                is_huge: false,
                            })
                        &&& forall|va: u64| (va as int) < ps as int || (va as int) >= pe as int ==>
                            #[trigger] spec_translate_4level_arena(final(self), va)
                                == spec_translate_4level_arena(old(self), va)
                    })
                },
                Err(_) => true,
            },
    {
        if (flags & PTE_PRESENT) == 0 || (flags & !ALLOWED_LEAF_FLAGS) != 0 {
            return Err(MmuError::InvalidFlags);
        }
        if (flags & PTE_WRITABLE) != 0 && (flags & PTE_NX) == 0 {
            return Err(MmuError::WxViolation);
        }
        if len == 0 {
            return Ok((0, 0));
        }
        let page_start = start & !(PAGE_SIZE - 1);
        proof { lemma_align_down_4k_props(start as u64); }
        if page_start == 0 {
            return Err(MmuError::OverlapsNullPage);
        }
        let Some(end) = start.checked_add(len) else {
            return Err(MmuError::AddressOverflow);
        };
        let Some(end_plus) = end.checked_add(PAGE_SIZE - 1) else {
            return Err(MmuError::AddressOverflow);
        };
        let page_end = end_plus & !(PAGE_SIZE - 1);
        proof {
            lemma_align_down_4k_props(end_plus as u64);
            lemma_align_up_4k_ge(end as u64);
            lemma_mask_4k_eq_div_mul(end_plus as u64);
            assert(end <= page_end);
            assert(page_end as int == (((start as int + len as int + 4095) / 4096) * 4096));
            lemma_aligned_mod_4k(page_start as u64);
            lemma_aligned_mod_4k(page_end as u64);
        }
        let limit = phys_limit_exec(self.max_phys_bits);
        if (page_end as u64) > CANONICAL_LOWER_LIMIT {
            return Err(MmuError::NonCanonicalAddress);
        }
        if (page_end as u64) > limit {
            return Err(MmuError::PhysOutOfRange);
        }

        let mut addr = page_start;
        while addr < page_end
            invariant
                self.wf(),
                self.pml4_base == old(self).pml4_base,
                self.pool_base == old(self).pool_base,
                self.max_phys_bits == old(self).max_phys_bits,
                spec_valid_leaf_flags(flags),
                page_start != 0,
                page_start % PAGE_SIZE == 0,
                page_end % PAGE_SIZE == 0,
                page_start <= addr <= page_end,
                addr % PAGE_SIZE == 0,
                page_end as u64 <= CANONICAL_LOWER_LIMIT,
                page_end as int <= spec_phys_limit(self.max_phys_bits),
                forall|va: u64| page_start as int <= (va as int) && (va as int) < addr as int ==>
                    #[trigger] spec_translate_4level_arena(self, va) == Some(Translation {
                        phys: va,
                        writable: (flags & PTE_WRITABLE) != 0,
                        executable: (flags & PTE_NX) == 0,
                        user: false,
                        pwt: (flags & PTE_PWT) != 0,
                        pcd: (flags & PTE_PCD) != 0,
                        global: false,
                        is_huge: false,
                    }),
                forall|va: u64| (va as int) < page_start as int || (va as int) >= addr as int ==>
                    #[trigger] spec_translate_4level_arena(self, va)
                        == spec_translate_4level_arena(old(self), va),
            decreases page_end - addr,
        {
            if let Err(e) = self.map_range_step(Ghost(old(self)), Ghost(page_start), addr, flags) {
                return Err(e);
            }
            addr += PAGE_SIZE;
        }
        Ok((page_start, page_end))
    }

    /// Validate and map one non-empty PE section disjoint from `mapped_starts[..mapped_count]`.
    fn map_one_pe_section(
        &mut self,
        layout: &KernelMemoryLayout,
        sections: &[PeSectionSpec],
        i: usize,
        mapped_starts: &[usize; MAX_MAPPED_RANGES],
        mapped_ends: &[usize; MAX_MAPPED_RANGES],
        mapped_count: usize,
        _img_end: Ghost<usize>,
        _sec_to_map: Ghost<Seq<int>>,
    ) -> (res: Result<(usize, usize), MmuError>)
        requires
            old(self).wf(),
            i < sections@.len(),
            sections@[i as int].len > 0,
            1 <= mapped_count <= MAX_MAPPED_RANGES,
            _sec_to_map@.len() == i as int,
            layout.image_base >= 4096,
            (layout.image_base & 0xfffusize) == 0,
            layout.headers_len > 0,
            layout.k_guard != 0 && (layout.k_guard & 0xfffusize) == 0,
            layout.k_top_guard != 0 && (layout.k_top_guard & 0xfffusize) == 0,
            layout.df_guard != 0 && (layout.df_guard & 0xfffusize) == 0,
            mapped_starts@[0] == layout.image_base,
            mapped_ends@[0] as int
                == (((layout.image_base as int + layout.headers_len as int + 4095) / 4096) * 4096),
            layout.image_base <= _img_end@,
            _img_end@ % PAGE_SIZE == 0,
            forall|k: int| 0 <= k < mapped_count ==>
                (#[trigger] mapped_starts@[k]) < mapped_ends@[k]
                && mapped_starts@[k] >= layout.image_base
                && mapped_ends@[k] <= _img_end@,
            forall|k: int| 0 <= k < i && (#[trigger] sections@[k]).len > 0 ==> (
                1 <= _sec_to_map@[k] < mapped_count
                && !(sections@[k].is_exec && sections@[k].is_write)
                && (sections@[k].start & 0xfffusize) == 0
                && mapped_starts@[_sec_to_map@[k]] == sections@[k].start
                && mapped_ends@[_sec_to_map@[k]] as int
                    == (((sections@[k].start as int + sections@[k].len as int + 4095) / 4096) * 4096)
            ),
            forall|va: u64| (va as int) < layout.image_base as int || (va as int) >= _img_end@ as int ==>
                #[trigger] spec_translate_4level_arena(old(self), va) == None::<Translation>,
            forall|va: u64| va < 4096 ==>
                #[trigger] spec_translate_4level_arena(old(self), va) == None::<Translation>,
            spec_hdrs_mapped(old(self), layout),
            spec_secs_mapped(old(self), layout, sections, i as int),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok((ms, me)) => {
                    let sec = sections@[i as int];
                    let new_end = if me > _img_end@ { me } else { _img_end@ };
                    &&& !(sec.is_exec && sec.is_write)
                    &&& ms == sec.start
                    &&& me as int == (((sec.start as int + sec.len as int + 4095) / 4096) * 4096)
                    &&& ms < me
                    &&& (ms & 0xfffusize) == 0
                    &&& (me & 0xfffusize) == 0
                    &&& me % PAGE_SIZE == 0
                    &&& ms >= layout.image_base
                    &&& me <= new_end
                    &&& forall|va: u64|
                        (va as int) < layout.image_base as int || (va as int) >= new_end as int ==>
                            #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>
                    &&& forall|va: u64| va < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>
                    &&& spec_hdrs_mapped(final(self), layout)
                    &&& spec_secs_mapped(final(self), layout, sections, i as int + 1)
                },
                Err(_) => true,
            },
    {
        let sec = sections[i];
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
        proof {
            lemma_align_down_4k_props(sec.start as u64);
            lemma_align_down_4k_props(sec_end_plus as u64);
            lemma_mask_4k_eq_div_mul(sec_end_plus as u64);
            lemma_aligned_mod_4k(sec_end as u64);
            assert(sec_end as int == (((sec.start as int + sec.len as int + 4095) / 4096) * 4096));
        }

        let mut j: usize = 0;
        while j < mapped_count
            invariant
                self.wf(),
                self.pml4_base == old(self).pml4_base,
                self.pool_base == old(self).pool_base,
                self.max_phys_bits == old(self).max_phys_bits,
                0 <= j <= mapped_count,
                mapped_count <= MAX_MAPPED_RANGES,
                forall|m: int| 0 <= m < j ==>
                    sec_end <= mapped_starts@[m] || sec.start >= mapped_ends@[m],
            decreases mapped_count - j,
        {
            let ps = mapped_starts[j];
            let pe = mapped_ends[j];
            if !(sec_end <= ps || sec.start >= pe) {
                return Err(MmuError::OverlappingSections);
            }
            j += 1;
        }

        let flags = if sec.is_exec {
            PTE_PRESENT | PTE_ACCESSED
        } else if sec.is_write {
            PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX
        } else {
            PTE_PRESENT | PTE_ACCESSED | PTE_NX
        };

        if !sec.is_write {
            if (layout.k_guard >= sec.start && layout.k_guard < sec_end)
                || (layout.k_top_guard >= sec.start && layout.k_top_guard < sec_end)
                || (layout.df_guard >= sec.start && layout.df_guard < sec_end)
            {
                return Err(MmuError::OverlapsGuardPage);
            }
        }

        let ghost pre_arena = *self;
        let (ms, me) = match self.map_range_identity(sec.start, sec.len, flags) {
            Ok(span) => span,
            Err(e) => return Err(e),
        };
        proof {
            lemma_section_flags_decode(sec.is_exec, sec.is_write);
            assert(flags == spec_flags_for_section(sec.is_exec, sec.is_write));
            assert(ms == sec.start);
            assert(me == sec_end);
            lemma_preserve_pe_invariants(
                &pre_arena,
                self,
                layout,
                sections,
                i as int,
                ms,
                me,
                mapped_starts@,
                mapped_ends@,
                _sec_to_map@,
                mapped_count as int,
            );
        }
        Ok((ms, me))
    }

    /// Map all PE sections in `sections` disjoint from the already-mapped headers `[hdr_start, hdr_end)`.
    fn map_pe_sections_loop(
        &mut self,
        layout: &KernelMemoryLayout,
        sections: &[PeSectionSpec],
        hdr_start: usize,
        hdr_end: usize,
    ) -> (res: Result<(usize, usize, usize, usize), MmuError>)
        requires
            old(self).wf(),
            sections@.len() > 0 && sections@.len() <= MAX_PE_SECTIONS,
            layout.image_base >= 4096,
            (layout.image_base & 0xfffusize) == 0,
            layout.headers_len > 0,
            layout.k_guard != 0 && (layout.k_guard & 0xfffusize) == 0,
            layout.k_top_guard != 0 && (layout.k_top_guard & 0xfffusize) == 0,
            layout.df_guard != 0 && (layout.df_guard & 0xfffusize) == 0,
            hdr_start == layout.image_base,
            hdr_end as int
                == (((layout.image_base as int + layout.headers_len as int + 4095) / 4096) * 4096),
            hdr_start < hdr_end,
            hdr_start % PAGE_SIZE == 0,
            hdr_end % PAGE_SIZE == 0,
            forall|va: u64| (va as int) < layout.image_base as int || (va as int) >= hdr_end as int ==>
                #[trigger] spec_translate_4level_arena(old(self), va) == None::<Translation>,
            forall|va: u64| va < 4096 ==>
                #[trigger] spec_translate_4level_arena(old(self), va) == None::<Translation>,
            spec_hdrs_mapped(old(self), layout),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok((img_end, _rx, _ro, _rw)) => {
                    &&& hdr_end <= img_end
                    &&& img_end % PAGE_SIZE == 0
                    &&& forall|va: u64|
                        (va as int) < layout.image_base as int || (va as int) >= img_end as int ==>
                            #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>
                    &&& forall|va: u64| va < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>
                    &&& spec_hdrs_mapped(final(self), layout)
                    &&& forall|k: int| 0 <= k < sections@.len() && (#[trigger] sections@[k]).len > 0 ==>
                        !(sections@[k].is_exec && sections@[k].is_write)
                    &&& spec_secs_mapped(final(self), layout, sections, sections@.len() as int)
                },
                Err(_) => true,
            },
    {
        let mut mapped_starts: [usize; MAX_MAPPED_RANGES] = [0usize; MAX_MAPPED_RANGES];
        let mut mapped_ends: [usize; MAX_MAPPED_RANGES] = [0usize; MAX_MAPPED_RANGES];
        mapped_starts[0] = hdr_start;
        mapped_ends[0] = hdr_end;
        let mut mapped_count: usize = 1;
        let ghost mut sec_to_map: Seq<int> = Seq::empty();

        let mut ro_pages: usize = (hdr_end - hdr_start) / PAGE_SIZE;
        let mut rx_pages: usize = 0;
        let mut rw_pages: usize = 0;
        let mut img_end: usize = hdr_end;

        let mut i: usize = 0;
        while i < sections.len()
            invariant
                self.wf(),
                self.pml4_base == old(self).pml4_base,
                self.pool_base == old(self).pool_base,
                self.max_phys_bits == old(self).max_phys_bits,
                0 <= i <= sections.len(),
                sections.len() <= MAX_PE_SECTIONS,
                1 <= mapped_count <= i + 1,
                mapped_count <= MAX_MAPPED_RANGES,
                sec_to_map.len() == i as int,
                layout.image_base >= 4096,
                (layout.image_base & 0xfffusize) == 0,
                layout.headers_len > 0,
                layout.k_guard != 0 && (layout.k_guard & 0xfffusize) == 0,
                layout.k_top_guard != 0 && (layout.k_top_guard & 0xfffusize) == 0,
                layout.df_guard != 0 && (layout.df_guard & 0xfffusize) == 0,
                hdr_start == layout.image_base,
                hdr_end as int == (((layout.image_base as int + layout.headers_len as int + 4095) / 4096) * 4096),
                layout.image_base <= hdr_start < hdr_end <= img_end,
                hdr_start % PAGE_SIZE == 0,
                hdr_end % PAGE_SIZE == 0,
                img_end % PAGE_SIZE == 0,
                mapped_starts@[0] == hdr_start,
                mapped_ends@[0] == hdr_end,
                forall|k: int| 0 <= k < mapped_count ==>
                    (#[trigger] mapped_starts@[k]) < mapped_ends@[k]
                    && mapped_starts@[k] >= layout.image_base
                    && mapped_ends@[k] <= img_end,
                forall|k: int| 0 <= k < i && (#[trigger] sections@[k]).len > 0 ==> (
                    1 <= sec_to_map[k] < mapped_count
                    && !(sections@[k].is_exec && sections@[k].is_write)
                    && (sections@[k].start & 0xfffusize) == 0
                    && mapped_starts@[sec_to_map[k]] == sections@[k].start
                    && mapped_ends@[sec_to_map[k]] as int
                        == (((sections@[k].start as int + sections@[k].len as int + 4095) / 4096) * 4096)
                ),
                forall|va: u64| (va as int) < layout.image_base as int || (va as int) >= img_end as int ==>
                    #[trigger] spec_translate_4level_arena(self, va) == None::<Translation>,
                forall|va: u64| va < 4096 ==>
                    #[trigger] spec_translate_4level_arena(self, va) == None::<Translation>,
                spec_hdrs_mapped(self, layout),
                spec_secs_mapped(self, layout, sections, i as int),
            decreases sections.len() - i,
        {
            let sec = sections[i];
            if sec.len > 0 {
                let (ms, me) = match self.map_one_pe_section(
                    layout,
                    sections,
                    i,
                    &mapped_starts,
                    &mapped_ends,
                    mapped_count,
                    Ghost(img_end),
                    Ghost(sec_to_map),
                ) {
                    Ok(span) => span,
                    Err(e) => return Err(e),
                };
                let pages = (me - ms) / PAGE_SIZE;
                if sec.is_exec {
                    rx_pages = match rx_pages.checked_add(pages) {
                        Some(v) => v,
                        None => return Err(MmuError::AddressOverflow),
                    };
                } else if sec.is_write {
                    rw_pages = match rw_pages.checked_add(pages) {
                        Some(v) => v,
                        None => return Err(MmuError::AddressOverflow),
                    };
                } else {
                    ro_pages = match ro_pages.checked_add(pages) {
                        Some(v) => v,
                        None => return Err(MmuError::AddressOverflow),
                    };
                }

                mapped_starts[mapped_count] = ms;
                mapped_ends[mapped_count] = me;
                proof { sec_to_map = sec_to_map.push(mapped_count as int); }
                mapped_count += 1;
                if me > img_end {
                    img_end = me;
                }
            } else {
                proof { sec_to_map = sec_to_map.push(-1); }
            }
            i += 1;
        }
        Ok((img_end, rx_pages, ro_pages, rw_pages))
    }

    /// Map PE32+ headers (`R--`) and all non-empty PE sections (`R-X`, `RW- | NX`, or `R--`),
    /// enforcing strict `W^X`, pairwise disjointness, guard-page protection, and
    /// `MMIO_NOTIFY_BASE` / `MMIO_ISR_BASE` disjointness.
    fn map_pe_headers_and_sections(
        &mut self,
        layout: &KernelMemoryLayout,
        sections: &[PeSectionSpec],
    ) -> (res: Result<(usize, usize, usize, usize), MmuError>)
        requires
            old(self).wf(),
            old(self).pool_used == 0,
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok((img_end, _rx, _ro, _rw)) => {
                    &&& layout.image_base != 0
                    &&& layout.image_base < img_end
                    &&& layout.k_guard != 0 && (layout.k_guard & 0xfffusize) == 0
                    &&& layout.k_top_guard != 0 && (layout.k_top_guard & 0xfffusize) == 0
                    &&& layout.df_guard != 0 && (layout.df_guard & 0xfffusize) == 0
                    &&& layout.k_guard != MMIO_NOTIFY_BASE
                    &&& layout.k_top_guard != MMIO_NOTIFY_BASE
                    &&& layout.df_guard != MMIO_NOTIFY_BASE
                    &&& layout.k_guard != MMIO_NOTIFY_BASE + PAGE_SIZE
                    &&& layout.k_top_guard != MMIO_NOTIFY_BASE + PAGE_SIZE
                    &&& layout.df_guard != MMIO_NOTIFY_BASE + PAGE_SIZE
                    &&& (MMIO_NOTIFY_BASE + MMIO_NOTIFY_LEN <= layout.image_base
                        || MMIO_NOTIFY_BASE >= img_end)
                    &&& layout.k_guard != MMIO_ISR_BASE
                    &&& layout.k_top_guard != MMIO_ISR_BASE
                    &&& layout.df_guard != MMIO_ISR_BASE
                    &&& (MMIO_ISR_BASE < layout.image_base || MMIO_ISR_BASE >= img_end)
                    &&& (layout.image_base & 0xfffusize) == 0
                    &&& forall|va: u64|
                        (va as int) < layout.image_base as int || (va as int) >= img_end as int ==>
                            #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>
                    &&& forall|va: u64| va < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), va) == None::<Translation>
                    &&& forall|va: u64|
                        #[trigger] spec_page_in_range(va, layout.image_base as int, layout.headers_len as int) ==>
                            (va & !0xfffu64) != 0u64
                                && (va & !0xfffu64) != layout.k_guard as u64
                                && (va & !0xfffu64) != layout.k_top_guard as u64
                                && (va & !0xfffu64) != layout.df_guard as u64
                                && spec_translate_4level_arena(final(self), va) == Some(Translation {
                                    phys: va,
                                    writable: false,
                                    executable: false,
                                    user: false,
                                    pwt: false,
                                    pcd: false,
                                    global: false,
                                    is_huge: false,
                                })
                    &&& forall|k: int| 0 <= k < sections@.len() && (#[trigger] sections@[k]).len > 0 ==>
                        !(sections@[k].is_exec && sections@[k].is_write)
                    &&& spec_secs_mapped(final(self), layout, sections, sections@.len() as int)
                },
                Err(_) => true,
            },
    {
        if sections.len() == 0 || sections.len() > MAX_PE_SECTIONS {
            return Err(MmuError::InvalidPeLayout);
        }
        if layout.image_base == 0 || (layout.image_base & (PAGE_SIZE - 1)) != 0 {
            return Err(MmuError::InvalidPeLayout);
        }
        if layout.headers_len == 0 {
            return Err(MmuError::InvalidPeLayout);
        }
        if layout.k_guard == 0 || (layout.k_guard & (PAGE_SIZE - 1)) != 0
            || layout.k_top_guard == 0 || (layout.k_top_guard & (PAGE_SIZE - 1)) != 0
            || layout.df_guard == 0 || (layout.df_guard & (PAGE_SIZE - 1)) != 0
        {
            return Err(MmuError::OverlapsGuardPage);
        }
        proof {
            lemma_align_down_4k_props(layout.image_base as u64);
            lemma_aligned_mod_4k(layout.image_base as u64);
            lemma_fixed_leaf_flags();
        }

        let (hdr_start, hdr_end) = match self.map_range_identity(
            layout.image_base,
            layout.headers_len,
            PTE_PRESENT | PTE_ACCESSED | PTE_NX,
        ) {
            Ok(span) => span,
            Err(e) => return Err(e),
        };
        if hdr_end <= hdr_start {
            return Err(MmuError::InvalidPeLayout);
        }
        proof {
            lemma_section_flags_decode(false, false);
            assert(spec_hdrs_mapped(self, layout));
        }

        let (img_end, rx_pages, ro_pages, rw_pages) =
            match self.map_pe_sections_loop(layout, sections, hdr_start, hdr_end) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };

        if layout.k_guard == MMIO_NOTIFY_BASE
            || layout.k_top_guard == MMIO_NOTIFY_BASE
            || layout.df_guard == MMIO_NOTIFY_BASE
            || layout.k_guard == MMIO_NOTIFY_BASE + PAGE_SIZE
            || layout.k_top_guard == MMIO_NOTIFY_BASE + PAGE_SIZE
            || layout.df_guard == MMIO_NOTIFY_BASE + PAGE_SIZE
        {
            return Err(MmuError::OverlapsNotifyPage);
        }
        if layout.k_guard == MMIO_ISR_BASE
            || layout.k_top_guard == MMIO_ISR_BASE
            || layout.df_guard == MMIO_ISR_BASE
        {
            return Err(MmuError::OverlapsIsrPage);
        }
        if (layout.k_guard >= hdr_start && layout.k_guard < hdr_end)
            || (layout.k_top_guard >= hdr_start && layout.k_top_guard < hdr_end)
            || (layout.df_guard >= hdr_start && layout.df_guard < hdr_end)
        {
            return Err(MmuError::OverlapsGuardPage);
        }
        if MMIO_NOTIFY_BASE < img_end && MMIO_NOTIFY_BASE + MMIO_NOTIFY_LEN > layout.image_base {
            return Err(MmuError::OverlapsNotifyPage);
        }
        if MMIO_ISR_BASE >= layout.image_base && MMIO_ISR_BASE < img_end {
            return Err(MmuError::OverlapsIsrPage);
        }

        proof {
            assert((0u64 & 0xfffu64) == 0u64) by (bit_vector);
            let he = hdr_end as u64;
            assert((he & 0xfffu64) == 0u64) by (bit_vector)
                requires he % 4096u64 == 0u64;
            assert forall|va: u64|
                #[trigger] spec_page_in_range(va, layout.image_base as int, layout.headers_len as int) implies
                    (va & !0xfffu64) != 0u64
                        && (va & !0xfffu64) != layout.k_guard as u64
                        && (va & !0xfffu64) != layout.k_top_guard as u64
                        && (va & !0xfffu64) != layout.df_guard as u64
                        && spec_translate_4level_arena(self, va) == Some(Translation {
                            phys: va,
                            writable: false,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        }) by {
                lemma_aligned_outside_range_diff_page(va, 0u64, hdr_start as u64, hdr_end as u64);
                lemma_aligned_outside_range_diff_page(va, layout.k_guard as u64, hdr_start as u64, hdr_end as u64);
                lemma_aligned_outside_range_diff_page(va, layout.k_top_guard as u64, hdr_start as u64, hdr_end as u64);
                lemma_aligned_outside_range_diff_page(va, layout.df_guard as u64, hdr_start as u64, hdr_end as u64);
            }
        }

        Ok((img_end, rx_pages, ro_pages, rw_pages))
    }

    /// Proof helper: `add(a, off) >> 12 != b >> 12` for distinct 4 KiB-aligned addresses.
    proof fn lemma_distinct_aligned_page_shift(a: u64, b: u64, off: u64)
        requires
            a % 4096u64 == 0u64,
            b % 4096u64 == 0u64,
            a != b,
            off < 4096u64,
            a <= u64::MAX - 4095u64,
        ensures
            add(a, off) >> 12u64 != b >> 12u64,
    {
        assert(add(a, off) >> 12u64 != b >> 12u64) by (bit_vector)
            requires
                a % 4096u64 == 0u64,
                b % 4096u64 == 0u64,
                a != b,
                off < 4096u64,
                a <= u64::MAX - 4095u64;
    }

    /// Helper: unmap `target` and verify `target` plus up to 4 already-unmapped aligned pages
    /// remain `None` (without invoking `bit_vector` inside `assert forall`).
    fn unmap_guard_keeping_none(
        &mut self,
        target: u64,
        _p0: Ghost<u64>,
        _p1: Ghost<u64>,
        _p2: Ghost<u64>,
        _p3: Ghost<u64>,
    ) -> (res: Result<(), MmuError>)
        requires
            old(self).wf(),
            (target & 0xfffu64) == 0 && target % 4096 == 0 && target <= u64::MAX - 4095u64,
            _p0@ % 4096 == 0 && _p0@ <= u64::MAX - 4095u64,
            _p1@ % 4096 == 0 && _p1@ <= u64::MAX - 4095u64,
            _p2@ % 4096 == 0 && _p2@ <= u64::MAX - 4095u64,
            _p3@ % 4096 == 0 && _p3@ <= u64::MAX - 4095u64,
            forall|off: u64| off < 4096 ==>
                #[trigger] spec_translate_4level_arena(old(self), add(_p0@, off)) == None::<Translation>,
            forall|off: u64| off < 4096 ==>
                #[trigger] spec_translate_4level_arena(old(self), add(_p1@, off)) == None::<Translation>,
            forall|off: u64| off < 4096 ==>
                #[trigger] spec_translate_4level_arena(old(self), add(_p2@, off)) == None::<Translation>,
            forall|off: u64| off < 4096 ==>
                #[trigger] spec_translate_4level_arena(old(self), add(_p3@, off)) == None::<Translation>,
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok(()) => {
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), add(target, off)) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), add(_p0@, off)) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), add(_p1@, off)) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), add(_p2@, off)) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), add(_p3@, off)) == None::<Translation>
                    &&& forall|va: u64| (va >> 12u64) != (target >> 12u64) ==>
                        #[trigger] spec_translate_4level_arena(final(self), va)
                            == spec_translate_4level_arena(old(self), va)
                },
                Err(_) => true,
            },
    {
        if let Err(e) = self.unmap_page_4k(target) {
            return Err(e);
        }
        proof {
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, add(target, off)) == None::<Translation> by {
                lemma_add_off_same_page(target, off);
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, add(_p0@, off)) == None::<Translation> by {
                if _p0@ == target { lemma_add_off_same_page(target, off); }
                else { Self::lemma_distinct_aligned_page_shift(_p0@, target, off); }
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, add(_p1@, off)) == None::<Translation> by {
                if _p1@ == target { lemma_add_off_same_page(target, off); }
                else { Self::lemma_distinct_aligned_page_shift(_p1@, target, off); }
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, add(_p2@, off)) == None::<Translation> by {
                if _p2@ == target { lemma_add_off_same_page(target, off); }
                else { Self::lemma_distinct_aligned_page_shift(_p2@, target, off); }
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, add(_p3@, off)) == None::<Translation> by {
                if _p3@ == target { lemma_add_off_same_page(target, off); }
                else { Self::lemma_distinct_aligned_page_shift(_p3@, target, off); }
            }
        }
        Ok(())
    }

    fn unmap_four_guards(
        &mut self,
        k_guard: usize,
        k_top_guard: usize,
        df_guard: usize,
    ) -> (res: Result<(), MmuError>)
        requires
            old(self).wf(),
            k_guard != 0 && (k_guard & 0xfffusize) == 0,
            k_top_guard != 0 && (k_top_guard & 0xfffusize) == 0,
            df_guard != 0 && (df_guard & 0xfffusize) == 0,
            k_guard != MMIO_NOTIFY_BASE,
            k_top_guard != MMIO_NOTIFY_BASE,
            df_guard != MMIO_NOTIFY_BASE,
            k_guard != MMIO_NOTIFY_BASE + PAGE_SIZE,
            k_top_guard != MMIO_NOTIFY_BASE + PAGE_SIZE,
            df_guard != MMIO_NOTIFY_BASE + PAGE_SIZE,
            k_guard != MMIO_ISR_BASE,
            k_top_guard != MMIO_ISR_BASE,
            df_guard != MMIO_ISR_BASE,
            forall|off: u64| off < 4096 ==>
                #[trigger] spec_translate_4level_arena(old(self), off) == None::<Translation>,
            forall|off: u64| off < (MMIO_NOTIFY_LEN as u64) ==>
                #[trigger] spec_translate_4level_arena(
                    old(self),
                    ((MMIO_NOTIFY_BASE as u64) + off) as u64,
                ) == None::<Translation>,
            forall|off: u64| off < 4096 ==>
                #[trigger] spec_translate_4level_arena(
                    old(self),
                    ((MMIO_ISR_BASE as u64) + off) as u64,
                ) == None::<Translation>,
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok(()) => {
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), off) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((k_guard as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((k_top_guard as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((df_guard as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& forall|off: u64| off < (MMIO_NOTIFY_LEN as u64) ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((MMIO_NOTIFY_BASE as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((MMIO_ISR_BASE as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& forall|va: u64|
                        (va & !0xfffu64) != 0u64
                            && (va & !0xfffu64) != k_guard as u64
                            && (va & !0xfffu64) != k_top_guard as u64
                            && (va & !0xfffu64) != df_guard as u64 ==>
                        #[trigger] spec_translate_4level_arena(final(self), va)
                            == spec_translate_4level_arena(old(self), va)
                },
                Err(_) => true,
            },
    {
        let kg = k_guard as u64;
        let ktg = k_top_guard as u64;
        let dg = df_guard as u64;
        let _nb = MMIO_NOTIFY_BASE as u64;
        proof {
            lemma_aligned_mod_4k(kg);
            lemma_aligned_mod_4k(ktg);
            lemma_aligned_mod_4k(dg);
            assert((0u64 & 0xfffu64) == 0u64) by (bit_vector);
            assert((kg & 0xfffu64) == 0 ==> kg <= u64::MAX - 4095u64) by (bit_vector);
            assert((ktg & 0xfffu64) == 0 ==> ktg <= u64::MAX - 4095u64) by (bit_vector);
            assert((dg & 0xfffu64) == 0 ==> dg <= u64::MAX - 4095u64) by (bit_vector);
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, add(_nb, off))
                    == None::<Translation> by {
                assert(add(_nb, off) == ((MMIO_NOTIFY_BASE as u64) + off) as u64);
            }
        }
        let ghost s0 = *self;
        if let Err(e) = self.unmap_guard_keeping_none(0u64, Ghost(_nb), Ghost(_nb), Ghost(_nb), Ghost(_nb)) {
            return Err(e);
        }
        let ghost s1 = *self;
        if let Err(e) = self.unmap_guard_keeping_none(kg, Ghost(0u64), Ghost(_nb), Ghost(_nb), Ghost(_nb)) {
            return Err(e);
        }
        let ghost s2 = *self;
        if let Err(e) = self.unmap_guard_keeping_none(ktg, Ghost(0u64), Ghost(kg), Ghost(_nb), Ghost(_nb)) {
            return Err(e);
        }
        let ghost s3 = *self;
        if let Err(e) = self.unmap_guard_keeping_none(dg, Ghost(0u64), Ghost(kg), Ghost(ktg), Ghost(_nb)) {
            return Err(e);
        }
        proof {
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, off) == None::<Translation> by {
                assert(add(0u64, off) == off);
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((k_guard as u64) + off) as u64)
                    == None::<Translation> by {
                assert(add(kg, off) == ((k_guard as u64) + off) as u64);
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((k_top_guard as u64) + off) as u64)
                    == None::<Translation> by {
                assert(add(ktg, off) == ((k_top_guard as u64) + off) as u64);
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((df_guard as u64) + off) as u64)
                    == None::<Translation> by {
                assert(add(dg, off) == ((df_guard as u64) + off) as u64);
            }
            assert forall|va: u64|
                (va & !0xfffu64) != 0u64
                    && (va & !0xfffu64) != k_guard as u64
                    && (va & !0xfffu64) != k_top_guard as u64
                    && (va & !0xfffu64) != df_guard as u64 implies
                #[trigger] spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(old(self), va) by {
                lemma_align_neq_implies_shift_neq(va, 0u64);
                lemma_align_neq_implies_shift_neq(va, kg);
                lemma_align_neq_implies_shift_neq(va, ktg);
                lemma_align_neq_implies_shift_neq(va, dg);
                assert(spec_translate_4level_arena(&s1, va) == spec_translate_4level_arena(&s0, va));
                assert(spec_translate_4level_arena(&s2, va) == spec_translate_4level_arena(&s1, va));
                assert(spec_translate_4level_arena(&s3, va) == spec_translate_4level_arena(&s2, va));
            }
            assert forall|off: u64| off < (MMIO_NOTIFY_LEN as u64) implies
                #[trigger] spec_translate_4level_arena(self, ((MMIO_NOTIFY_BASE as u64) + off) as u64)
                    == None::<Translation> by {
                let nb = MMIO_NOTIFY_BASE as u64;
                if off < 4096 {
                    assert(add(_nb, off) == ((MMIO_NOTIFY_BASE as u64) + off) as u64);
                } else {
                    let nb1 = (MMIO_NOTIFY_BASE + PAGE_SIZE) as u64;
                    let off1 = (off - 4096u64) as u64;
                    assert(add(nb1, off1) == ((MMIO_NOTIFY_BASE as u64) + off) as u64);
                    assert((nb1 & 0xfffu64) == 0u64) by (bit_vector)
                        requires nb1 == 0x1_6000_1000u64;
                    assert(nb1 <= u64::MAX - off1);
                    lemma_add_off_same_page(nb1, off1);
                    lemma_align_down_4k_props((nb1 + off1) as u64);
                    assert((((nb1 + off1) as u64) & !0xfffu64) == nb1) by (bit_vector)
                        requires off1 < 4096u64, nb1 == 0x1_6000_1000u64;
                    assert(spec_translate_4level_arena(self, ((nb + off) as u64))
                        == spec_translate_4level_arena(old(self), ((nb + off) as u64)));
                }
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((MMIO_ISR_BASE as u64) + off) as u64)
                    == None::<Translation> by {
                let ib = MMIO_ISR_BASE as u64;
                assert((ib & 0xfffu64) == 0u64) by (bit_vector)
                    requires ib == 0x1_6000_2000u64;
                assert(ib <= u64::MAX - off);
                lemma_add_off_same_page(ib, off);
                lemma_align_down_4k_props((ib + off) as u64);
                assert((((ib + off) as u64) & !0xfffu64) == ib) by (bit_vector)
                    requires off < 4096u64, ib == 0x1_6000_2000u64;
                assert(spec_translate_4level_arena(self, ((MMIO_ISR_BASE as u64) + off) as u64)
                    == spec_translate_4level_arena(old(self), ((MMIO_ISR_BASE as u64) + off) as u64));
            }
        }
        Ok(())
    }

    /// Helper: certify universal `W^X`, supervisor-only, and non-huge properties from `self.wf()`.
    pub(crate) proof fn lemma_global_policy(&self)
        requires
            self.wf(),
        ensures
            forall|va: u64|
                match #[trigger] spec_translate_4level_arena(self, va) {
                    Some(tr) => !(tr.writable && tr.executable) && !tr.user && !tr.is_huge,
                    None => true,
                },
    {
        assert forall|va: u64|
            match #[trigger] spec_translate_4level_arena(self, va) {
                Some(tr) => !(tr.writable && tr.executable) && !tr.user && !tr.is_huge,
                None => true,
            } by {
            lemma_wf_implies_global_wx(self, va);
            lemma_wf_implies_supervisor_only(self, va);
        }
    }

    /// Validate a complete PE32+ image & stack guard layout and populate kernel page tables.
    ///
    /// Guarantees global `W^X`, unmapped `0x0` + 3 stack guard pages, unmapped disjoint
    /// `MMIO_NOTIFY_BASE` and `MMIO_ISR_BASE`, identity `R--` PE headers, exact per-section
    /// permissions across
    /// every non-empty section (`R-X` / `R--` unconditionally, `RW- | NX` outside the 3 stack
    /// guard pages), `R-X` `code_anchor`, `RW- | NX` `pml4_base` (`CR3`), usable stacks,
    /// `home_page`, and `PT_POOL`, and `R--` `content`.
    pub fn build_kernel_page_tables(
        &mut self,
        layout: &KernelMemoryLayout,
        sections: &[PeSectionSpec],
    ) -> (res: Result<BuildSummary, MmuError>)
        requires
            old(self).wf(),
            old(self).pool_used == 0,
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok(summary) => {
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(final(self), off) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((layout.k_guard as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((layout.k_top_guard as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((layout.df_guard as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& (MMIO_NOTIFY_BASE + MMIO_NOTIFY_LEN <= summary.image_start
                        || MMIO_NOTIFY_BASE >= summary.image_end)
                    &&& forall|off: u64| off < (MMIO_NOTIFY_LEN as u64) ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((MMIO_NOTIFY_BASE as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& (MMIO_ISR_BASE < summary.image_start || MMIO_ISR_BASE >= summary.image_end)
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((MMIO_ISR_BASE as u64) + off) as u64,
                        ) == None::<Translation>
                    &&& forall|va: u64|
                        match #[trigger] spec_translate_4level_arena(final(self), va) {
                            Some(tr) => !(tr.writable && tr.executable) && !tr.user && !tr.is_huge,
                            None => true,
                        }
                    &&& forall|va: u64|
                        #[trigger] spec_page_in_range(
                            va,
                            layout.image_base as int,
                            layout.headers_len as int,
                        ) ==> spec_translate_4level_arena(final(self), va) == Some(Translation {
                            phys: va,
                            writable: false,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|k: int, va: u64|
                        0 <= k < sections@.len()
                            && sections@[k].len > 0
                            && !sections@[k].is_write
                            && #[trigger] spec_page_in_range(
                                va,
                                sections@[k].start as int,
                                sections@[k].len as int,
                            ) ==> spec_translate_4level_arena(final(self), va) == Some(Translation {
                                phys: va,
                                writable: false,
                                executable: sections@[k].is_exec,
                                user: false,
                                pwt: false,
                                pcd: false,
                                global: false,
                                is_huge: false,
                            })
                    &&& forall|k: int, va: u64|
                        0 <= k < sections@.len()
                            && sections@[k].len > 0
                            && sections@[k].is_write
                            && #[trigger] spec_page_in_range(
                                va,
                                sections@[k].start as int,
                                sections@[k].len as int,
                            )
                            && (va & !0xfffu64) != layout.k_guard as u64
                            && (va & !0xfffu64) != layout.k_top_guard as u64
                            && (va & !0xfffu64) != layout.df_guard as u64 ==>
                        spec_translate_4level_arena(final(self), va) == Some(Translation {
                            phys: va,
                            writable: true,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                    &&& spec_translate_4level_arena(final(self), layout.code_anchor as u64) == Some(
                        Translation {
                            phys: layout.code_anchor as u64,
                            writable: false,
                            executable: true,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        },
                    )
                    &&& spec_translate_4level_arena(final(self), layout.k_home_page as u64) == Some(
                        Translation {
                            phys: layout.k_home_page as u64,
                            writable: true,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        },
                    )
                    &&& spec_translate_4level_arena(final(self), final(self).pml4_base) == Some(
                        Translation {
                            phys: final(self).pml4_base,
                            writable: true,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        },
                    )
                    &&& forall|p: int| 0 <= p < layout.k_stack_usable_pages as int ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            (layout.k_stack_usable_start as int + p * 4096) as u64,
                        ) == Some(Translation {
                            phys: (layout.k_stack_usable_start as int + p * 4096) as u64,
                            writable: true,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|p: int| 0 <= p < layout.df_stack_usable_pages as int ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            (layout.df_stack_usable_start as int + p * 4096) as u64,
                        ) == Some(Translation {
                            phys: (layout.df_stack_usable_start as int + p * 4096) as u64,
                            writable: true,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|p: int| 0 <= p < PT_POOL_PAGES as int ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            (final(self).pool_base as int + p * 4096) as u64,
                        ) == Some(Translation {
                            phys: (final(self).pool_base as int + p * 4096) as u64,
                            writable: true,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        })
                    &&& (layout.content_len > 0 ==> forall|va: u64|
                        ((layout.content_start as u64) & !0xfffu64) <= va
                            && (va as int) < (((layout.content_start as int + layout.content_len as int + 4095) / 4096) * 4096)
                            && (va & 0xfffu64) == 0 ==>
                        #[trigger] spec_translate_4level_arena(final(self), va) == Some(Translation {
                            phys: va,
                            writable: false,
                            executable: false,
                            user: false,
                            pwt: false,
                            pcd: false,
                            global: false,
                            is_huge: false,
                        }))
                },
                Err(_) => true,
            },
    {
        let (img_end, rx_pages, ro_pages, rw_pages) =
            match self.map_pe_headers_and_sections(layout, sections) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
        let ghost post_map = *self;

        proof {
            lemma_aligned_mod_4k(layout.image_base as u64);
            assert forall|off: u64| off < (MMIO_NOTIFY_LEN as u64) implies
                #[trigger] spec_translate_4level_arena(self, ((MMIO_NOTIFY_BASE as u64) + off) as u64)
                    == None::<Translation> by {
                assert(((MMIO_NOTIFY_BASE as u64) + off) >= (img_end as u64)
                    || ((MMIO_NOTIFY_BASE as u64) + off) < (layout.image_base as u64));
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((MMIO_ISR_BASE as u64) + off) as u64)
                    == None::<Translation> by {
                assert(((MMIO_ISR_BASE as u64) + off) >= (img_end as u64)
                    || ((MMIO_ISR_BASE as u64) + off) < (layout.image_base as u64));
            }
        }
        if let Err(e) = self.unmap_four_guards(layout.k_guard, layout.k_top_guard, layout.df_guard) {
            return Err(e);
        }

        // Verify all critical kernel mappings, guard absences, stacks, CR3 PML4, page tables, and content.
        if self.lookup_effective(0u64).is_some()
            || self.lookup_effective(layout.k_guard as u64).is_some()
            || self.lookup_effective(layout.k_top_guard as u64).is_some()
            || self.lookup_effective(layout.df_guard as u64).is_some()
        {
            return Err(MmuError::VerificationFailed);
        }

        let Some(code_tr) = self.lookup_effective(layout.code_anchor as u64) else {
            return Err(MmuError::VerificationFailed);
        };
        if code_tr.phys != layout.code_anchor as u64
            || code_tr.writable
            || !code_tr.executable
            || code_tr.user
            || code_tr.is_huge
            || code_tr.pwt
            || code_tr.pcd
            || code_tr.global
        {
            return Err(MmuError::VerificationFailed);
        }

        let Some(home_tr) = self.lookup_effective(layout.k_home_page as u64) else {
            return Err(MmuError::VerificationFailed);
        };
        if home_tr.phys != layout.k_home_page as u64
            || !home_tr.writable
            || home_tr.executable
            || home_tr.user
            || home_tr.is_huge
            || home_tr.pwt
            || home_tr.pcd
            || home_tr.global
        {
            return Err(MmuError::VerificationFailed);
        }

        if !self.verify_identity_rw_nx_pages(self.pml4_base as usize, 1) {
            return Err(MmuError::VerificationFailed);
        }
        if !self.verify_identity_rw_nx_pages(layout.k_stack_usable_start, layout.k_stack_usable_pages) {
            return Err(MmuError::VerificationFailed);
        }
        if !self.verify_identity_rw_nx_pages(layout.df_stack_usable_start, layout.df_stack_usable_pages) {
            return Err(MmuError::VerificationFailed);
        }
        if !self.verify_identity_rw_nx_pages(self.pool_base as usize, PT_POOL_PAGES) {
            return Err(MmuError::VerificationFailed);
        }
        if layout.content_len > 0 {
            if !self.verify_identity_ro_nx_range(layout.content_start, layout.content_len) {
                return Err(MmuError::VerificationFailed);
            }
        }

        proof {
            self.lemma_global_policy();
            assert(spec_translate_4level_arena(self, (self.pml4_base as int + 0 * 4096) as u64).is_some());
            assert forall|va: u64|
                #[trigger] spec_page_in_range(
                    va,
                    layout.image_base as int,
                    layout.headers_len as int,
                ) implies spec_translate_4level_arena(self, va) == Some(Translation {
                    phys: va,
                    writable: false,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                }) by {
                assert(spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(&post_map, va));
            }
            assert forall|k: int, va: u64|
                0 <= k < sections@.len()
                    && sections@[k].len > 0
                    && !sections@[k].is_write
                    && #[trigger] spec_page_in_range(
                        va,
                        sections@[k].start as int,
                        sections@[k].len as int,
                    ) implies spec_translate_4level_arena(self, va) == Some(Translation {
                        phys: va,
                        writable: false,
                        executable: sections@[k].is_exec,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    }) by {
                lemma_section_flags_decode(sections@[k].is_exec, sections@[k].is_write);
                assert(spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(&post_map, va));
            }
            assert forall|k: int, va: u64|
                0 <= k < sections@.len()
                    && sections@[k].len > 0
                    && sections@[k].is_write
                    && #[trigger] spec_page_in_range(
                        va,
                        sections@[k].start as int,
                        sections@[k].len as int,
                    )
                    && (va & !0xfffu64) != layout.k_guard as u64
                    && (va & !0xfffu64) != layout.k_top_guard as u64
                    && (va & !0xfffu64) != layout.df_guard as u64 implies
                spec_translate_4level_arena(self, va) == Some(Translation {
                    phys: va,
                    writable: true,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                }) by {
                lemma_section_flags_decode(sections@[k].is_exec, sections@[k].is_write);
                assert(spec_translate_4level_arena(self, va)
                    == spec_translate_4level_arena(&post_map, va));
            }
        }

        Ok(BuildSummary {
            image_start: layout.image_base,
            image_end: img_end,
            rx_pages,
            ro_pages,
            rw_pages,
            pool_used: self.pool_used,
        })
    }

    /// Check that `pages` contiguous 4 KiB pages starting at `start` translate identity `RW- | NX`
    /// (supervisor-only, write-back cacheable, non-global, non-huge).
    pub fn verify_identity_rw_nx_pages(&self, start: usize, pages: usize) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok ==> (
                (start & 0xfffusize) == 0
                && forall|p: int| 0 <= p < pages as int ==>
                    #[trigger] spec_translate_4level_arena(
                        self,
                        (start as int + p * 4096) as u64,
                    ) == Some(Translation {
                        phys: (start as int + p * 4096) as u64,
                        writable: true,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    })
            ),
    {
        if (start & (PAGE_SIZE - 1)) != 0 {
            return false;
        }
        let mut p: usize = 0;
        while p < pages
            invariant
                self.wf(),
                (start & 0xfffusize) == 0,
                0 <= p <= pages,
                forall|q: int| 0 <= q < p as int ==>
                    #[trigger] spec_translate_4level_arena(
                        self,
                        (start as int + q * 4096) as u64,
                    ) == Some(Translation {
                        phys: (start as int + q * 4096) as u64,
                        writable: true,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    }),
            decreases pages - p,
        {
            let Some(off) = p.checked_mul(PAGE_SIZE) else {
                return false;
            };
            let Some(addr) = start.checked_add(off) else {
                return false;
            };
            let Some(tr) = self.lookup_effective(addr as u64) else {
                return false;
            };
            if tr.phys != addr as u64
                || !tr.writable
                || tr.executable
                || tr.user
                || tr.pwt
                || tr.pcd
                || tr.global
                || tr.is_huge
            {
                return false;
            }
            p += 1;
        }
        true
    }

    /// Check that every 4 KiB page overlapping `[start, start + len)` translates identity `R--`
    /// (supervisor-only, write-back cacheable, non-global, non-huge).
    pub fn verify_identity_ro_nx_range(&self, start: usize, len: usize) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok ==> (len == 0 || forall|va: u64|
                ((start as u64) & !0xfffu64) <= va
                    && (va as int) < (((start as int + len as int + 4095) / 4096) * 4096)
                    && (va & 0xfffu64) == 0 ==>
                #[trigger] spec_translate_4level_arena(self, va) == Some(Translation {
                    phys: va,
                    writable: false,
                    executable: false,
                    user: false,
                    pwt: false,
                    pcd: false,
                    global: false,
                    is_huge: false,
                })),
    {
        if len == 0 {
            return true;
        }
        let page_start = start & !(PAGE_SIZE - 1);
        let Some(end) = start.checked_add(len) else {
            return false;
        };
        let Some(end_plus) = end.checked_add(PAGE_SIZE - 1) else {
            return false;
        };
        let page_end = end_plus & !(PAGE_SIZE - 1);
        proof {
            lemma_align_down_4k_props(start as u64);
            lemma_align_down_4k_props(end_plus as u64);
            lemma_aligned_mod_4k(page_start as u64);
            lemma_aligned_mod_4k(page_end as u64);
            let ep = end_plus as u64;
            assert((ep & !0xfffu64) == mul(ep / 4096u64, 4096u64)) by (bit_vector);
            assert(page_end as int == (((start as int + len as int + 4095) / 4096) * 4096));
        }
        let mut addr = page_start;
        while addr < page_end
            invariant
                self.wf(),
                page_start == ((start as u64) & !0xfffu64) as usize,
                page_end as int == (((start as int + len as int + 4095) / 4096) * 4096),
                page_start <= addr,
                addr % PAGE_SIZE == 0,
                page_end % PAGE_SIZE == 0,
                forall|va: u64| page_start as int <= (va as int) && (va as int) < addr as int
                    && (va & 0xfffu64) == 0 ==>
                    #[trigger] spec_translate_4level_arena(self, va) == Some(Translation {
                        phys: va,
                        writable: false,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    }),
            decreases page_end - addr,
        {
            let Some(tr) = self.lookup_effective(addr as u64) else {
                return false;
            };
            if tr.phys != addr as u64
                || tr.writable
                || tr.executable
                || tr.user
                || tr.pwt
                || tr.pcd
                || tr.global
                || tr.is_huge
            {
                return false;
            }
            let Some(next) = addr.checked_add(PAGE_SIZE) else {
                return false;
            };
            proof {
                assert forall|va: u64| page_start as int <= (va as int) && (va as int) < next as int
                    && (va & 0xfffu64) == 0 implies
                    #[trigger] spec_translate_4level_arena(self, va) == Some(Translation {
                        phys: va,
                        writable: false,
                        executable: false,
                        user: false,
                        pwt: false,
                        pcd: false,
                        global: false,
                        is_huge: false,
                    }) by {
                    if (va as int) < addr as int {
                    } else {
                        lemma_aligned_mod_4k(va);
                        assert(va as int == addr as int);
                    }
                }
            }
            addr = next;
        }
        true
    }

    /// Identity-map a discovered PCI MMIO BAR window as uncacheable `RW- | PWT | PCD | NX`.
    ///
    /// Rejects null page `0x0`, `[kernel_img_start, kernel_img_end)`, the fixed
    /// [`MMIO_NOTIFY_BASE`] and [`MMIO_ISR_BASE`] virtual pages (preventing accidental
    /// overwrite of the notify/ISR mappings!), any existing non-MMIO mapping, non-canonical
    /// addresses, and `>= MAXPHYADDR`.
    pub fn map_mmio_checked(
        &mut self,
        phys_addr: usize,
        len: usize,
        kernel_img_start: usize,
        kernel_img_end: usize,
    ) -> (res: Result<(usize, usize), MmuError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok((ps, pe)) => {
                    &&& (len == 0 ==> ps == 0 && pe == 0)
                    &&& (len > 0 ==> {
                        &&& ps != 0
                        &&& ps % PAGE_SIZE == 0
                        &&& pe % PAGE_SIZE == 0
                        &&& (MMIO_NOTIFY_BASE + MMIO_NOTIFY_LEN <= ps || MMIO_NOTIFY_BASE >= pe)
                        &&& (MMIO_ISR_BASE < ps || MMIO_ISR_BASE >= pe)
                        &&& forall|va: u64| ps as int <= (va as int) && (va as int) < pe as int ==>
                            #[trigger] spec_translate_4level_arena(final(self), va) == Some(Translation {
                                phys: va,
                                writable: true,
                                executable: false,
                                user: false,
                                pwt: true,
                                pcd: true,
                                global: false,
                                is_huge: false,
                            })
                        &&& forall|va: u64| (va as int) < ps as int || (va as int) >= pe as int ==>
                            #[trigger] spec_translate_4level_arena(final(self), va)
                                == spec_translate_4level_arena(old(self), va)
                    })
                },
                Err(_) => true,
            },
    {
        if len == 0 {
            return Ok((0, 0));
        }
        if phys_addr == 0 {
            return Err(MmuError::OverlapsNullPage);
        }
        let page_start = phys_addr & !(PAGE_SIZE - 1);
        proof { lemma_align_down_4k_props(phys_addr as u64); }
        if page_start == 0 {
            return Err(MmuError::OverlapsNullPage);
        }
        let Some(end) = phys_addr.checked_add(len) else {
            return Err(MmuError::AddressOverflow);
        };
        let Some(end_plus) = end.checked_add(PAGE_SIZE - 1) else {
            return Err(MmuError::AddressOverflow);
        };
        let page_end = end_plus & !(PAGE_SIZE - 1);
        proof {
            lemma_align_down_4k_props(end_plus as u64);
            lemma_align_up_4k_ge(end as u64);
            assert(page_start <= phys_addr);
            assert(phys_addr <= end);
            assert(end <= page_end);
            lemma_aligned_mod_4k(page_start as u64);
            lemma_aligned_mod_4k(page_end as u64);
        }
        let limit = phys_limit_exec(self.max_phys_bits);
        if (page_end as u64) > CANONICAL_LOWER_LIMIT {
            return Err(MmuError::NonCanonicalAddress);
        }
        if (page_end as u64) > limit {
            return Err(MmuError::PhysOutOfRange);
        }
        if MMIO_NOTIFY_BASE < page_end && MMIO_NOTIFY_BASE + MMIO_NOTIFY_LEN > page_start {
            return Err(MmuError::OverlapsNotifyPage);
        }
        if MMIO_ISR_BASE >= page_start && MMIO_ISR_BASE < page_end {
            return Err(MmuError::OverlapsIsrPage);
        }
        if (MMIO_LAPIC_BASE >= page_start && MMIO_LAPIC_BASE < page_end)
            || (BOOT_SEED_BASE >= page_start && BOOT_SEED_BASE < page_end)
            || (CORE0_CTRL_READ_BASE >= page_start && CORE0_CTRL_READ_BASE < page_end)
            || (CORE0_CTRL_WRITE_BASE >= page_start && CORE0_CTRL_WRITE_BASE < page_end)
            || (BUDDY_TX_PUB_VMA < page_end && BUDDY_RX_PUB_VMA + BUDDY_SLAB_BYTES > page_start)
        {
            return Err(MmuError::OverlapsUnexpectedMapping);
        }

        // Pre-validate every target page before mutating page tables.
        let mut check = page_start;
        while check < page_end
            invariant
                self.wf(),
                page_start <= check <= page_end,
                check % PAGE_SIZE == 0,
                page_end % PAGE_SIZE == 0,
                page_end as u64 <= CANONICAL_LOWER_LIMIT,
            decreases page_end - check,
        {
            if check == 0 {
                return Err(MmuError::OverlapsNullPage);
            }
            if check >= kernel_img_start && check < kernel_img_end {
                return Err(MmuError::OverlapsKernelImage);
            }
            if check == MMIO_NOTIFY_BASE || check == MMIO_NOTIFY_BASE + PAGE_SIZE {
                return Err(MmuError::OverlapsNotifyPage);
            }
            if check == MMIO_ISR_BASE {
                return Err(MmuError::OverlapsIsrPage);
            }
            if let Some(tr) = self.lookup_effective(check as u64) {
                if !(tr.pwt && tr.pcd && tr.writable && !tr.executable) {
                    return Err(MmuError::OverlapsUnexpectedMapping);
                }
            }
            check += PAGE_SIZE;
        }

        proof { lemma_fixed_leaf_flags(); }
        let res = self.map_range_identity(
            phys_addr,
            len,
            PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX,
        );
        proof {
            if let Ok((ps, pe)) = res {
                assert(ps == page_start);
                assert(pe == page_end);
            }
        }
        res
    }

    /// Map the active Virtio-net notify window at fixed [`MMIO_NOTIFY_BASE`]
    /// (`0x1_6000_0000..0x1_6000_2000`, `8 KiB`: page 0 = RX notify, page 1 = TX notify).
    ///
    /// Accepts `len == 4096` (single-page notify BAR or legacy dummy: both page 0 and page 1
    /// safely map to `phys_addr`) or `len == 8192` (2-page notify BAR: page 0 -> `phys_addr`,
    /// page 1 -> `phys_addr + 4096`). Preserves `self.wf()` (global `W^X`), leaves every other
    /// 4 KiB virtual page completely untouched, and rejects aliasing any guard page or
    /// non-writable kernel page in legacy mode.
    pub fn map_notify_page_fixed_checked(
        &mut self,
        phys_addr: usize,
        len: usize,
        uncacheable: bool,
        kernel_img_start: usize,
        kernel_img_end: usize,
        k_guard: usize,
        k_top_guard: usize,
        df_guard: usize,
    ) -> (res: Result<usize, MmuError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok(vaddr) => {
                    let page1_phys = if len == MMIO_NOTIFY_LEN {
                        (phys_addr + PAGE_SIZE) as u64
                    } else {
                        phys_addr as u64
                    };
                    &&& vaddr == MMIO_NOTIFY_BASE
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((MMIO_NOTIFY_BASE as u64) + off) as u64,
                        ) == Some(Translation {
                            phys: ((phys_addr as u64) + off) as u64,
                            writable: (spec_notify_flags(uncacheable) & PTE_WRITABLE) != 0,
                            executable: (spec_notify_flags(uncacheable) & PTE_NX) == 0,
                            user: false,
                            pwt: (spec_notify_flags(uncacheable) & PTE_PWT) != 0,
                            pcd: (spec_notify_flags(uncacheable) & PTE_PCD) != 0,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            (((MMIO_NOTIFY_BASE + PAGE_SIZE) as u64) + off) as u64,
                        ) == Some(Translation {
                            phys: (page1_phys + off) as u64,
                            writable: (spec_notify_flags(uncacheable) & PTE_WRITABLE) != 0,
                            executable: (spec_notify_flags(uncacheable) & PTE_NX) == 0,
                            user: false,
                            pwt: (spec_notify_flags(uncacheable) & PTE_PWT) != 0,
                            pcd: (spec_notify_flags(uncacheable) & PTE_PCD) != 0,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|va: u64|
                        (va >> 12u64) != ((MMIO_NOTIFY_BASE as u64) >> 12u64)
                            && (va >> 12u64) != (((MMIO_NOTIFY_BASE + PAGE_SIZE) as u64) >> 12u64) ==>
                        #[trigger] spec_translate_4level_arena(final(self), va)
                            == spec_translate_4level_arena(old(self), va)
                },
                Err(_) => true,
            },
    {
        if phys_addr == 0 {
            return Err(MmuError::OverlapsNullPage);
        }
        if (phys_addr & (PAGE_SIZE - 1)) != 0 {
            return Err(MmuError::UnalignedAddress);
        }
        if len != PAGE_SIZE && len != MMIO_NOTIFY_LEN {
            return Err(MmuError::InvalidNotifyLength);
        }
        let page1_phys = if len == MMIO_NOTIFY_LEN {
            match phys_addr.checked_add(PAGE_SIZE) {
                Some(p) => p,
                None => return Err(MmuError::AddressOverflow),
            }
        } else {
            phys_addr
        };
        let limit = phys_limit_exec(self.max_phys_bits);
        if (phys_addr as u64) >= limit || (page1_phys as u64) >= limit {
            return Err(MmuError::PhysOutOfRange);
        }
        if phys_addr == k_guard
            || phys_addr == k_top_guard
            || phys_addr == df_guard
            || page1_phys == k_guard
            || page1_phys == k_top_guard
            || page1_phys == df_guard
        {
            return Err(MmuError::OverlapsGuardPage);
        }
        let vaddr = MMIO_NOTIFY_BASE;
        let vaddr1 = MMIO_NOTIFY_BASE + PAGE_SIZE;
        if vaddr < kernel_img_end && vaddr + MMIO_NOTIFY_LEN > kernel_img_start {
            return Err(MmuError::OverlapsKernelImage);
        }
        if uncacheable {
            if (phys_addr >= kernel_img_start && phys_addr < kernel_img_end)
                || (page1_phys >= kernel_img_start && page1_phys < kernel_img_end)
            {
                return Err(MmuError::OverlapsKernelImage);
            }
        } else {
            // Legacy dummy notify page must already be mapped identity `RW- | NX` in `.bss`.
            let Some(tr) = self.lookup_effective(phys_addr as u64) else {
                return Err(MmuError::OverlapsUnexpectedMapping);
            };
            if tr.phys != phys_addr as u64 || !tr.writable || tr.executable {
                return Err(MmuError::OverlapsUnexpectedMapping);
            }
            if len == MMIO_NOTIFY_LEN {
                let Some(tr1) = self.lookup_effective(page1_phys as u64) else {
                    return Err(MmuError::OverlapsUnexpectedMapping);
                };
                if tr1.phys != page1_phys as u64 || !tr1.writable || tr1.executable {
                    return Err(MmuError::OverlapsUnexpectedMapping);
                }
            }
        }

        if let Some(existing) = self.lookup_effective(vaddr as u64) {
            let same_phys = existing.phys == phys_addr as u64;
            let existing_mmio = existing.pwt && existing.pcd;
            if !(same_phys || existing_mmio) {
                return Err(MmuError::OverlapsUnexpectedMapping);
            }
        }
        if let Some(existing1) = self.lookup_effective(vaddr1 as u64) {
            let same_phys = existing1.phys == page1_phys as u64;
            let existing_mmio = existing1.pwt && existing1.pcd;
            if !(same_phys || existing_mmio) {
                return Err(MmuError::OverlapsUnexpectedMapping);
            }
        }

        let flags = if uncacheable {
            PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX
        } else {
            PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX
        };
        if let Err(e) = self.map_page_4k(vaddr as u64, phys_addr as u64, flags) {
            return Err(e);
        }
        let ghost mid = *self;
        if let Err(e) = self.map_page_4k(vaddr1 as u64, page1_phys as u64, flags) {
            return Err(e);
        }
        proof {
            lemma_fixed_leaf_flags();
            assert(flags == spec_notify_flags(uncacheable));
            assert((flags & PTE_WRITABLE) != 0);
            assert((flags & PTE_NX) != 0);
            assert(((flags & PTE_PWT) != 0) == uncacheable);
            assert(((flags & PTE_PCD) != 0) == uncacheable);
            assert(((vaddr as u64) >> 12u64) != ((vaddr1 as u64) >> 12u64)) by (bit_vector)
                requires vaddr == 0x1_6000_0000usize, vaddr1 == 0x1_6000_1000usize;
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((vaddr as u64) + off) as u64)
                    == Some(Translation {
                        phys: ((phys_addr as u64) + off) as u64,
                        writable: (spec_notify_flags(uncacheable) & PTE_WRITABLE) != 0,
                        executable: (spec_notify_flags(uncacheable) & PTE_NX) == 0,
                        user: false,
                        pwt: (spec_notify_flags(uncacheable) & PTE_PWT) != 0,
                        pcd: (spec_notify_flags(uncacheable) & PTE_PCD) != 0,
                        global: false,
                        is_huge: false,
                    }) by {
                lemma_add_off_same_page(vaddr as u64, off);
                assert((((vaddr as u64) + off) as u64 >> 12u64) == ((vaddr as u64) >> 12u64));
                assert(spec_translate_4level_arena(self, ((vaddr as u64) + off) as u64)
                    == spec_translate_4level_arena(&mid, ((vaddr as u64) + off) as u64));
                assert(spec_page_off_4k(((vaddr as u64) + off) as u64) == off);
            }
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((vaddr1 as u64) + off) as u64)
                    == Some(Translation {
                        phys: ((page1_phys as u64) + off) as u64,
                        writable: (spec_notify_flags(uncacheable) & PTE_WRITABLE) != 0,
                        executable: (spec_notify_flags(uncacheable) & PTE_NX) == 0,
                        user: false,
                        pwt: (spec_notify_flags(uncacheable) & PTE_PWT) != 0,
                        pcd: (spec_notify_flags(uncacheable) & PTE_PCD) != 0,
                        global: false,
                        is_huge: false,
                    }) by {
                lemma_add_off_same_page(vaddr1 as u64, off);
                assert(spec_page_off_4k(((vaddr1 as u64) + off) as u64) == off);
            }
        }
        Ok(vaddr)
    }

    /// Pre-`serve_loop` check verifying all 4 levels map both pages of
    /// `notify_base == MMIO_NOTIFY_BASE` (`0x1_6000_0000..0x1_6000_2000`)
    /// as `RW- | NX` supervisor-only non-huge 4 KiB pages.
    pub fn check_notify_page_mapped(&self, notify_base: usize) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok ==> (
                notify_base == MMIO_NOTIFY_BASE
                && match spec_translate_4level_arena(self, MMIO_NOTIFY_BASE as u64) {
                    Some(tr) => tr.writable && !tr.executable && !tr.user && !tr.is_huge,
                    None => false,
                }
                && match spec_translate_4level_arena(self, (MMIO_NOTIFY_BASE + PAGE_SIZE) as u64) {
                    Some(tr) => tr.writable && !tr.executable && !tr.user && !tr.is_huge,
                    None => false,
                }
            ),
    {
        if notify_base != MMIO_NOTIFY_BASE {
            return false;
        }
        let ok0 = match self.lookup_effective(notify_base as u64) {
            Some(tr) => tr.writable && !tr.executable && !tr.user && !tr.is_huge,
            None => false,
        };
        let ok1 = match self.lookup_effective((notify_base + PAGE_SIZE) as u64) {
            Some(tr) => tr.writable && !tr.executable && !tr.user && !tr.is_huge,
            None => false,
        };
        ok0 && ok1
    }

    /// Map a single fixed-VMA 4 KiB page (`MMIO_LAPIC_BASE`, `BOOT_SEED_BASE`,
    /// `CORE0_CTRL_READ_BASE`, or `CORE0_CTRL_WRITE_BASE`) with strict `W^X` (`NX`),
    /// supervisor-only flags, `PTE_ACCESSED` / writable `PTE_DIRTY` pre-set, and
    /// frame preservation on every other 4 KiB virtual page.
    pub fn map_fixed_vma_page_checked(
        &mut self,
        vaddr: usize,
        phys_addr: usize,
        writable: bool,
        uncacheable: bool,
        kernel_img_start: usize,
        kernel_img_end: usize,
        k_guard: usize,
        k_top_guard: usize,
        df_guard: usize,
    ) -> (res: Result<usize, MmuError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok(va) => {
                    &&& va == vaddr
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((vaddr as u64) + off) as u64,
                        ) == Some(Translation {
                            phys: ((phys_addr as u64) + off) as u64,
                            writable,
                            executable: false,
                            user: false,
                            pwt: uncacheable,
                            pcd: uncacheable,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|other: u64| (other >> 12u64) != ((vaddr as u64) >> 12u64) ==>
                        #[trigger] spec_translate_4level_arena(final(self), other)
                            == spec_translate_4level_arena(old(self), other)
                },
                Err(_) => {
                    forall|other: u64| #[trigger] spec_translate_4level_arena(final(self), other)
                        == spec_translate_4level_arena(old(self), other)
                },
            },
    {
        if vaddr != MMIO_LAPIC_BASE
            && vaddr != BOOT_SEED_BASE
            && vaddr != CORE0_CTRL_READ_BASE
            && vaddr != CORE0_CTRL_WRITE_BASE
        {
            return Err(MmuError::OverlapsUnexpectedMapping);
        }
        if phys_addr == 0 {
            return Err(MmuError::OverlapsNullPage);
        }
        if (phys_addr & (PAGE_SIZE - 1)) != 0 {
            return Err(MmuError::UnalignedAddress);
        }
        let limit = phys_limit_exec(self.max_phys_bits);
        if (phys_addr as u64) >= limit {
            return Err(MmuError::PhysOutOfRange);
        }
        if phys_addr == k_guard || phys_addr == k_top_guard || phys_addr == df_guard {
            return Err(MmuError::OverlapsGuardPage);
        }
        if vaddr >= kernel_img_start && vaddr < kernel_img_end {
            return Err(MmuError::OverlapsKernelImage);
        }
        if phys_addr >= kernel_img_start && phys_addr < kernel_img_end {
            return Err(MmuError::OverlapsKernelImage);
        }
        if self.lookup_effective(vaddr as u64).is_some() {
            return Err(MmuError::OverlapsUnexpectedMapping);
        }
        let flags = if writable {
            if uncacheable {
                PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX
            } else {
                PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX
            }
        } else if uncacheable {
            PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX
        } else {
            PTE_PRESENT | PTE_ACCESSED | PTE_NX
        };
        if let Err(e) = self.map_page_4k(vaddr as u64, phys_addr as u64, flags) {
            return Err(e);
        }
        proof {
            lemma_fixed_leaf_flags();
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((vaddr as u64) + off) as u64)
                    == Some(Translation {
                        phys: ((phys_addr as u64) + off) as u64,
                        writable,
                        executable: false,
                        user: false,
                        pwt: uncacheable,
                        pcd: uncacheable,
                        global: false,
                        is_huge: false,
                    }) by {
                lemma_add_off_same_page(vaddr as u64, off);
                assert(spec_page_off_4k(((vaddr as u64) + off) as u64) == off);
            }
        }
        Ok(vaddr)
    }

    /// Map the active 4 KiB Virtio-net read-to-clear ISR status page at fixed
    /// [`MMIO_ISR_BASE`] (`0x1_6000_2000`), immediately after the 8 KiB [`MMIO_NOTIFY_BASE`]
    /// window so all fixed-VMA pages share the same PML4/PDPT/PD/PT page (0 extra `PT_POOL_PAGES`).
    ///
    /// Installs read-only, non-executable, supervisor-only flags (`PTE_PRESENT | PTE_ACCESSED
    /// | PTE_NX`, plus `PTE_PWT | PTE_PCD` when `uncacheable == true`) — never setting
    /// `PTE_WRITABLE` or `PTE_DIRTY`. Preserves `self.wf()` (global `W^X`) and leaves every
    /// other 4 KiB virtual page (including null page, all stack guards, `.text`, `.rdata`,
    /// `.data`, `.bss`, and [`MMIO_NOTIFY_BASE`]) completely untouched.
    pub fn map_isr_page_fixed_checked(
        &mut self,
        phys_addr: usize,
        len: usize,
        uncacheable: bool,
        kernel_img_start: usize,
        kernel_img_end: usize,
        k_guard: usize,
        k_top_guard: usize,
        df_guard: usize,
    ) -> (res: Result<usize, MmuError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pml4_base == old(self).pml4_base,
            final(self).pool_base == old(self).pool_base,
            final(self).max_phys_bits == old(self).max_phys_bits,
            match res {
                Ok(vaddr) => {
                    &&& vaddr == MMIO_ISR_BASE
                    &&& forall|off: u64| off < 4096 ==>
                        #[trigger] spec_translate_4level_arena(
                            final(self),
                            ((MMIO_ISR_BASE as u64) + off) as u64,
                        ) == Some(Translation {
                            phys: ((phys_addr as u64) + off) as u64,
                            writable: false,
                            executable: false,
                            user: false,
                            pwt: uncacheable,
                            pcd: uncacheable,
                            global: false,
                            is_huge: false,
                        })
                    &&& forall|va: u64| (va >> 12u64) != ((MMIO_ISR_BASE as u64) >> 12u64) ==>
                        #[trigger] spec_translate_4level_arena(final(self), va)
                            == spec_translate_4level_arena(old(self), va)
                },
                Err(_) => {
                    forall|va: u64| #[trigger] spec_translate_4level_arena(final(self), va)
                        == spec_translate_4level_arena(old(self), va)
                },
            },
    {
        if phys_addr == 0 {
            return Err(MmuError::OverlapsNullPage);
        }
        if (phys_addr & (PAGE_SIZE - 1)) != 0 {
            return Err(MmuError::UnalignedAddress);
        }
        if len != PAGE_SIZE {
            return Err(MmuError::InvalidIsrLength);
        }
        let limit = phys_limit_exec(self.max_phys_bits);
        if (phys_addr as u64) >= limit {
            return Err(MmuError::PhysOutOfRange);
        }
        if phys_addr == k_guard || phys_addr == k_top_guard || phys_addr == df_guard {
            return Err(MmuError::OverlapsGuardPage);
        }
        let vaddr = MMIO_ISR_BASE;
        if vaddr >= kernel_img_start && vaddr < kernel_img_end {
            return Err(MmuError::OverlapsKernelImage);
        }
        if uncacheable {
            if phys_addr >= kernel_img_start && phys_addr < kernel_img_end {
                return Err(MmuError::OverlapsKernelImage);
            }
        } else {
            // Legacy dummy ISR page must already be mapped identity non-executable (`.rdata` or `.bss`).
            let Some(tr) = self.lookup_effective(phys_addr as u64) else {
                return Err(MmuError::OverlapsUnexpectedMapping);
            };
            if tr.phys != phys_addr as u64 || tr.executable {
                return Err(MmuError::OverlapsUnexpectedMapping);
            }
        }

        if let Some(existing) = self.lookup_effective(vaddr as u64) {
            let same_phys = existing.phys == phys_addr as u64;
            let existing_mmio =
                existing.pwt && existing.pcd && !existing.writable && !existing.executable;
            if !(same_phys || existing_mmio) {
                return Err(MmuError::OverlapsUnexpectedMapping);
            }
        }

        let flags = if uncacheable {
            PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX
        } else {
            PTE_PRESENT | PTE_ACCESSED | PTE_NX
        };
        if let Err(e) = self.map_page_4k(vaddr as u64, phys_addr as u64, flags) {
            return Err(e);
        }
        proof {
            lemma_fixed_leaf_flags();
            assert(flags == spec_isr_flags(uncacheable));
            assert((flags & PTE_WRITABLE) == 0);
            assert((flags & PTE_DIRTY) == 0);
            assert((flags & PTE_NX) != 0);
            assert(((flags & PTE_PWT) != 0) == uncacheable);
            assert(((flags & PTE_PCD) != 0) == uncacheable);
            assert forall|off: u64| off < 4096 implies
                #[trigger] spec_translate_4level_arena(self, ((vaddr as u64) + off) as u64)
                    == Some(Translation {
                        phys: ((phys_addr as u64) + off) as u64,
                        writable: false,
                        executable: false,
                        user: false,
                        pwt: uncacheable,
                        pcd: uncacheable,
                        global: false,
                        is_huge: false,
                    }) by {
                lemma_add_off_same_page(vaddr as u64, off);
                assert(spec_page_off_4k(((vaddr as u64) + off) as u64) == off);
            }
        }
        Ok(vaddr)
    }

    /// Pre-`serve_loop` check verifying all 4 levels map `isr_base == MMIO_ISR_BASE`
    /// as `R-- | NX` supervisor-only non-huge 4 KiB page.
    pub fn check_isr_page_mapped(&self, isr_base: usize) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok ==> (
                isr_base == MMIO_ISR_BASE
                && match spec_translate_4level_arena(self, MMIO_ISR_BASE as u64) {
                    Some(tr) => !tr.writable && !tr.executable && !tr.user && !tr.is_huge,
                    None => false,
                }
            ),
    {
        if isr_base != MMIO_ISR_BASE {
            return false;
        }
        match self.lookup_effective(isr_base as u64) {
            Some(tr) => !tr.writable && !tr.executable && !tr.user && !tr.is_huge,
            None => false,
        }
    }
}

} // verus!
