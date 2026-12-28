use crate::{
    CANONICAL_UPPER_START, KernelMemoryLayout, MMIO_ISR_BASE, MMIO_NOTIFY_BASE, MmuError,
    PAGE_MASK, PAGE_SIZE, PD_HUGE_PAT_BIT, PD_HUGE_RSVD_MASK, PT_ENTRIES, PT_POOL_PAGES,
    PTE_ACCESSED, PTE_DIRTY, PTE_GLOBAL, PTE_NX, PTE_PAT_4K, PTE_PCD, PTE_PRESENT, PTE_PS, PTE_PWT,
    PTE_USER, PTE_WRITABLE, PageTableArena, PeSectionSpec, build_split_2mb_pt,
};

extern crate std;
use std::boxed::Box;

fn new_arena(pool_base: u64, max_phys_bits: u8) -> Box<PageTableArena> {
    let mut arena = Box::new(PageTableArena::empty());
    let pml4_base = pool_base - PAGE_SIZE as u64;
    arena.init(pml4_base, pool_base, max_phys_bits).unwrap();
    arena
}

fn sample_layout_and_sections() -> (KernelMemoryLayout, [PeSectionSpec; 4]) {
    let base = 0x0700_0000usize;
    let sections = [
        // .text: R-X (16 KiB)
        PeSectionSpec {
            start: base + 0x1000,
            len: 4 * PAGE_SIZE,
            is_exec: true,
            is_write: false,
        },
        // .rdata: R-- (16 KiB)
        PeSectionSpec {
            start: base + 0x5000,
            len: 4 * PAGE_SIZE,
            is_exec: false,
            is_write: false,
        },
        // .data + .bss (stacks, guards, dummy notify, PML4, PT_POOL): RW-
        PeSectionSpec {
            start: base + 0x9000,
            len: (1 + 128 + 1 + 1 + 1 + 4 + 1 + PT_POOL_PAGES + 4) * PAGE_SIZE,
            is_exec: false,
            is_write: true,
        },
        // empty section (skipped)
        PeSectionSpec {
            start: 0,
            len: 0,
            is_exec: false,
            is_write: false,
        },
    ];
    let bss = base + 0x9000;
    let layout = KernelMemoryLayout {
        image_base: base,
        headers_len: PAGE_SIZE,
        k_guard: bss,
        k_stack_usable_start: bss + PAGE_SIZE,
        k_stack_usable_pages: 128,
        k_home_page: bss + 129 * PAGE_SIZE,
        k_top_guard: bss + 130 * PAGE_SIZE,
        df_guard: bss + 131 * PAGE_SIZE,
        df_stack_usable_start: bss + 132 * PAGE_SIZE,
        df_stack_usable_pages: 4,
        code_anchor: base + 0x1234,
        content_start: base + 0x5100,
        content_len: 2 * PAGE_SIZE + 17,
    };
    (layout, sections)
}

#[test]
fn build_kernel_tables_and_verify_permissions_and_guards() {
    let (layout, sections) = sample_layout_and_sections();
    // Place PML4 one page after df_stack and PT_POOL right after PML4 (matching kernel ARENA layout).
    let pool_base = (layout.df_stack_usable_start + 5 * PAGE_SIZE) as u64;
    let mut arena = new_arena(pool_base, 46);
    let summary = arena.build_kernel_page_tables(&layout, &sections).unwrap();

    assert_eq!(summary.rx_pages, 4);
    assert_eq!(summary.ro_pages, 5); // 1 header + 4 .rdata
    assert!(summary.pool_used > 0 && summary.pool_used <= PT_POOL_PAGES);

    // Null & guard pages unmapped.
    assert!(arena.lookup_effective(0).is_none());
    assert!(arena.lookup_effective(0xfff).is_none());
    assert!(arena.lookup_effective(layout.k_guard as u64).is_none());
    assert!(arena.lookup_effective(layout.k_top_guard as u64).is_none());
    assert!(arena.lookup_effective(layout.df_guard as u64).is_none());

    // PE headers R-- (all bytes in header page).
    let hdr = arena.lookup_effective(layout.image_base as u64).unwrap();
    assert_eq!(hdr.phys, layout.image_base as u64);
    assert!(!hdr.writable && !hdr.executable && !hdr.user && !hdr.is_huge);

    // Every .text page maps identity R-X.
    for p in 0..4 {
        let va = (sections[0].start + p * PAGE_SIZE) as u64;
        let txt = arena.lookup_effective(va).unwrap();
        assert_eq!(txt.phys, va);
        assert!(!txt.writable && txt.executable && !txt.user && !txt.is_huge);
    }

    // Every .rdata page (not only CONTENT) maps identity R--.
    for p in 0..4 {
        let va = (sections[1].start + p * PAGE_SIZE) as u64;
        let rd = arena.lookup_effective(va).unwrap();
        assert_eq!(rd.phys, va);
        assert!(!rd.writable && !rd.executable && !rd.user && !rd.is_huge);
    }

    // PML4 page (CR3) maps identity RW- | NX.
    let pml4_tr = arena.lookup_effective(arena.pml4_base).unwrap();
    assert_eq!(pml4_tr.phys, arena.pml4_base);
    assert!(pml4_tr.writable && !pml4_tr.executable && !pml4_tr.user && !pml4_tr.is_huge);

    // Upper-half canonical addresses (PML4[256..512]) are unmapped.
    assert!(arena.lookup_effective(CANONICAL_UPPER_START).is_none());
    assert!(arena.lookup_effective(0xffff_ffff_ffff_f000).is_none());

    // Usable stacks & home page RW- | NX.
    for addr in [
        layout.k_stack_usable_start,
        layout.k_stack_usable_start + 127 * PAGE_SIZE,
        layout.k_home_page,
        layout.df_stack_usable_start,
        layout.df_stack_usable_start + 3 * PAGE_SIZE,
    ] {
        let tr = arena.lookup_effective(addr as u64).unwrap();
        assert_eq!(tr.phys, addr as u64);
        assert!(tr.writable && !tr.executable && !tr.user && !tr.is_huge);
    }

    // Modern MMIO notify mapping at fixed MMIO_NOTIFY_BASE.
    assert!(arena.lookup_effective(MMIO_NOTIFY_BASE as u64).is_none());
    assert!(arena.lookup_effective(MMIO_ISR_BASE as u64).is_none());
    let notify_phys = 0xfe00_4000usize;
    let mapped = arena
        .map_notify_page_fixed_checked(
            notify_phys,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        )
        .unwrap();
    assert_eq!(mapped, MMIO_NOTIFY_BASE);
    assert!(arena.check_notify_page_mapped(mapped));
    let ntr = arena
        .lookup_effective((MMIO_NOTIFY_BASE + 0x12) as u64)
        .unwrap();
    assert_eq!(ntr.phys, (notify_phys + 0x12) as u64);
    assert!(ntr.writable && !ntr.executable && ntr.pwt && ntr.pcd && !ntr.user);

    // Modern MMIO read-to-clear ISR mapping immediately after MMIO_NOTIFY_BASE:
    // shares the exact same PML4/PDPT/PD/PT page (0 extra PT pool pages).
    let pool_used_before_isr = arena.pool_used;
    let isr_phys = 0xfe00_2000usize;
    let isr_mapped = arena
        .map_isr_page_fixed_checked(
            isr_phys,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        )
        .unwrap();
    assert_eq!(isr_mapped, MMIO_ISR_BASE);
    assert_eq!(MMIO_ISR_BASE, MMIO_NOTIFY_BASE + PAGE_SIZE);
    assert_eq!(arena.pool_used, pool_used_before_isr);
    assert!(arena.check_isr_page_mapped(isr_mapped));
    let itr = arena
        .lookup_effective((MMIO_ISR_BASE + 0x14) as u64)
        .unwrap();
    assert_eq!(itr.phys, (isr_phys + 0x14) as u64);
    assert!(
        !itr.writable
            && !itr.executable
            && itr.pwt
            && itr.pcd
            && !itr.user
            && !itr.global
            && !itr.is_huge
    );
    // Notify mapping remains intact and writable.
    assert!(arena.check_notify_page_mapped(MMIO_NOTIFY_BASE));
    let ntr2 = arena
        .lookup_effective((MMIO_NOTIFY_BASE + 0x12) as u64)
        .unwrap();
    assert_eq!(ntr2, ntr);

    // Inspect raw PTE flags for MMIO_ISR_BASE: P | PWT | PCD | A | NX, NO W, NO D.
    let idx_of = |e: u64| -> usize { (((e & PAGE_MASK) - arena.pool_base) / 4096) as usize };
    let isr_va = MMIO_ISR_BASE as u64;
    let pdpt_idx = idx_of(arena.pml4.entries[((isr_va >> 39) & 0x1ff) as usize]);
    let pd_idx = idx_of(arena.pool[pdpt_idx].entries[((isr_va >> 30) & 0x1ff) as usize]);
    let pt_idx = idx_of(arena.pool[pd_idx].entries[((isr_va >> 21) & 0x1ff) as usize]);
    let isr_pte = arena.pool[pt_idx].entries[((isr_va >> 12) & 0x1ff) as usize];
    assert_eq!(
        isr_pte,
        (isr_phys as u64) | PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX
    );
    assert_eq!(isr_pte & PTE_WRITABLE, 0);
    assert_eq!(isr_pte & PTE_DIRTY, 0);
    assert_eq!(isr_pte & PTE_USER, 0);
    assert_eq!(isr_pte & PTE_GLOBAL, 0);
    assert_eq!(isr_pte & PTE_PAT_4K, 0);

    // map_mmio cannot overwrite MMIO_NOTIFY_BASE or MMIO_ISR_BASE!
    assert_eq!(
        arena.map_mmio_checked(
            MMIO_NOTIFY_BASE,
            PAGE_SIZE,
            summary.image_start,
            summary.image_end
        ),
        Err(MmuError::OverlapsNotifyPage)
    );
    assert_eq!(
        arena.map_mmio_checked(
            MMIO_ISR_BASE,
            PAGE_SIZE,
            summary.image_start,
            summary.image_end
        ),
        Err(MmuError::OverlapsIsrPage)
    );
    // map_mmio cannot overlap kernel image or null page.
    assert_eq!(
        arena.map_mmio_checked(0x100, 16, summary.image_start, summary.image_end),
        Err(MmuError::OverlapsNullPage)
    );
    assert_eq!(
        arena.map_mmio_checked(
            layout.image_base + PAGE_SIZE,
            PAGE_SIZE,
            summary.image_start,
            summary.image_end
        ),
        Err(MmuError::OverlapsKernelImage)
    );
    // Valid high-MMIO BAR straddling 2 MiB boundary maps cleanly with PWT | PCD | NX.
    let bar = 0x38_001f_f000usize;
    let (bs, be) = arena
        .map_mmio_checked(bar, 0x3000, summary.image_start, summary.image_end)
        .unwrap();
    assert_eq!((bs, be), (bar, bar + 0x3000));
    let btr = arena.lookup_effective((bar + 0x2008) as u64).unwrap();
    assert_eq!(btr.phys, (bar + 0x2008) as u64);
    assert!(btr.writable && !btr.executable && btr.pwt && btr.pcd);

    // Guard pages remain unmapped after MMIO and notify mappings.
    assert!(arena.lookup_effective(0).is_none());
    assert!(arena.lookup_effective(layout.k_guard as u64).is_none());
    assert!(arena.lookup_effective(layout.k_top_guard as u64).is_none());
    assert!(arena.lookup_effective(layout.df_guard as u64).is_none());
}

#[test]
fn rejects_rwx_overlap_non_canonical_and_guard_in_text() {
    let (layout, mut sections) = sample_layout_and_sections();
    let pool_base = (layout.df_stack_usable_start + 4 * PAGE_SIZE) as u64;

    // RWX section rejected.
    sections[0].is_write = true;
    let mut arena = new_arena(pool_base, 46);
    assert_eq!(
        arena.build_kernel_page_tables(&layout, &sections),
        Err(MmuError::RwxSection)
    );

    // Overlapping sections rejected.
    let (layout, mut sections) = sample_layout_and_sections();
    sections[1].start = sections[0].start + 3 * PAGE_SIZE;
    let mut arena = new_arena(pool_base, 46);
    assert_eq!(
        arena.build_kernel_page_tables(&layout, &sections),
        Err(MmuError::OverlappingSections)
    );

    // Guard inside .text rejected.
    let (mut layout, sections) = sample_layout_and_sections();
    layout.k_guard = sections[0].start;
    let mut arena = new_arena(pool_base, 46);
    assert_eq!(
        arena.build_kernel_page_tables(&layout, &sections),
        Err(MmuError::OverlapsGuardPage)
    );

    // Non-canonical bit-47 address rejected (0x0000_8000_0000_0000).
    let mut arena = new_arena(pool_base, 52);
    assert_eq!(
        arena.map_page_4k(0x0000_8000_0000_0000, 0x1000, PTE_PRESENT | PTE_NX),
        Err(MmuError::NonCanonicalAddress)
    );
    // Upper canonical addresses rejected by lower-half-only mutators.
    assert_eq!(
        arena.map_page_4k(CANONICAL_UPPER_START, 0x1000, PTE_PRESENT | PTE_NX),
        Err(MmuError::NonCanonicalAddress)
    );
    assert_eq!(
        arena.unmap_page_4k(CANONICAL_UPPER_START),
        Err(MmuError::NonCanonicalAddress)
    );
    // init rejects null, unaligned, out-of-range, or pool-overlapping pml4_base.
    assert_eq!(arena.init(0, pool_base, 46), Err(MmuError::InvalidPoolBase));
    assert_eq!(
        arena.init(pool_base - 0x800, pool_base, 46),
        Err(MmuError::InvalidPoolBase)
    );
    assert_eq!(
        arena.init(1u64 << 46, pool_base, 46),
        Err(MmuError::InvalidPoolBase)
    );
    assert_eq!(
        arena.init(pool_base, pool_base, 46),
        Err(MmuError::InvalidPoolBase)
    );
    assert_eq!(
        arena.init(pool_base + PAGE_SIZE as u64, pool_base, 46),
        Err(MmuError::InvalidPoolBase)
    );
    // RWX flags rejected directly on map_page_4k and map_range_identity.
    assert_eq!(
        arena.map_page_4k(0x1000, 0x1000, PTE_PRESENT | PTE_WRITABLE),
        Err(MmuError::WxViolation)
    );
    assert_eq!(
        arena.map_range_identity(0x1000, PAGE_SIZE, PTE_PRESENT | PTE_WRITABLE),
        Err(MmuError::WxViolation)
    );
    // Physical address exceeding MAXPHYADDR (36-bit) rejected.
    let mut arena36 = new_arena(0x1000_0000, 36);
    assert_eq!(
        arena36.map_page_4k(0x2000, 1u64 << 36, PTE_PRESENT | PTE_NX),
        Err(MmuError::PhysOutOfRange)
    );
    // Legacy notify aliasing a guard page or .text page rejected.
    let (layout, sections) = sample_layout_and_sections();
    let mut arena = new_arena(pool_base, 46);
    let summary = arena.build_kernel_page_tables(&layout, &sections).unwrap();
    assert_eq!(
        arena.map_notify_page_fixed_checked(
            layout.k_guard,
            PAGE_SIZE,
            false,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::OverlapsGuardPage)
    );
    assert_eq!(
        arena.map_notify_page_fixed_checked(
            sections[0].start,
            PAGE_SIZE,
            false,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::OverlapsUnexpectedMapping)
    );

    // ISR page validation: null, unaligned, wrong length, out-of-range, guard, image, and .text.
    assert_eq!(
        arena.map_isr_page_fixed_checked(
            0,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::OverlapsNullPage)
    );
    assert_eq!(
        arena.map_isr_page_fixed_checked(
            0xfe00_2001,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::UnalignedAddress)
    );
    assert_eq!(
        arena.map_isr_page_fixed_checked(
            0xfe00_2000,
            1,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::InvalidIsrLength)
    );
    assert_eq!(
        arena.map_isr_page_fixed_checked(
            1usize << 46,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::PhysOutOfRange)
    );
    assert_eq!(
        arena.map_isr_page_fixed_checked(
            layout.k_guard,
            PAGE_SIZE,
            false,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::OverlapsGuardPage)
    );
    assert_eq!(
        arena.map_isr_page_fixed_checked(
            sections[1].start,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::OverlapsKernelImage)
    );
    assert_eq!(
        arena.map_isr_page_fixed_checked(
            sections[0].start,
            PAGE_SIZE,
            false,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Err(MmuError::OverlapsUnexpectedMapping)
    );
    // Legacy dummy ISR page mapped from .rdata succeeds as RO+NX+WB (no W, no D).
    assert_eq!(
        arena.map_isr_page_fixed_checked(
            sections[1].start,
            PAGE_SIZE,
            false,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        ),
        Ok(MMIO_ISR_BASE)
    );
    assert!(arena.check_isr_page_mapped(MMIO_ISR_BASE));
    let leg_itr = arena.lookup_effective(MMIO_ISR_BASE as u64).unwrap();
    assert_eq!(leg_itr.phys, sections[1].start as u64);
    assert!(
        !leg_itr.writable && !leg_itr.executable && !leg_itr.pwt && !leg_itr.pcd && !leg_itr.user
    );
    assert!(!arena.check_isr_page_mapped(MMIO_NOTIFY_BASE));
}

#[test]
fn split_2mb_pt_preserves_flags_and_subpages() {
    let base = 0x0040_0000u64;
    let pde = base
        | PTE_PRESENT
        | PTE_WRITABLE
        | PTE_PS
        | PTE_PWT
        | PTE_PCD
        | PTE_NX
        | PTE_GLOBAL
        | PTE_USER;
    let pt = build_split_2mb_pt(pde).unwrap();
    assert_eq!(
        pt.entries[0],
        base | PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_NX | PTE_GLOBAL | PTE_USER
    );
    assert_eq!(
        pt.entries[PT_ENTRIES - 1],
        (base + 511 * 4096)
            | PTE_PRESENT
            | PTE_WRITABLE
            | PTE_PWT
            | PTE_PCD
            | PTE_NX
            | PTE_GLOBAL
            | PTE_USER
    );
    // Non-PS PDE rejected.
    assert_eq!(
        build_split_2mb_pt(base | PTE_PRESENT).err(),
        Some(MmuError::HugePageEncountered)
    );
    // Reserved bits (20:13) and 2 MiB PAT bit (12) rejected.
    assert_eq!(
        build_split_2mb_pt(base | PTE_PRESENT | PTE_PS | 0x0000_2000).err(),
        Some(MmuError::HugePageEncountered)
    );
    assert_eq!(
        build_split_2mb_pt(base | PTE_PRESENT | PTE_PS | PD_HUGE_RSVD_MASK).err(),
        Some(MmuError::HugePageEncountered)
    );
    assert_eq!(
        build_split_2mb_pt(base | PTE_PRESENT | PTE_PS | PD_HUGE_PAT_BIT).err(),
        Some(MmuError::HugePageEncountered)
    );
}

#[test]
fn pool_exhaustion_fails_atomically() {
    let mut arena = new_arena(0x0100_0000, 46);
    // Fill pool using distinct 512 GiB slots until 3-table allocation fails.
    let mut mapped = 0usize;
    for slot in 1usize..64 {
        let va = (slot as u64) << 39;
        match arena.map_page_4k(va, 0x2000_0000 + (slot as u64) * 4096, PTE_PRESENT | PTE_NX) {
            Ok(()) => mapped += 1,
            Err(MmuError::PoolExhausted) => {
                // Verify failed call left the pool count strictly within bounds and previous mappings intact.
                assert!(arena.lookup_effective(va).is_none());
                assert!(arena.lookup_effective(1u64 << 39).is_some());
                assert!(arena.pool_used <= PT_POOL_PAGES);
                assert_eq!(mapped, PT_POOL_PAGES / 3);
                return;
            }
            Err(e) => panic!("unexpected error: {e:?}"),
        }
    }
    panic!("expected PoolExhausted before 64 distinct 512 GiB slots");
}

#[test]
fn accessed_and_dirty_preset_and_mutation_soundness() {
    let (layout, sections) = sample_layout_and_sections();
    let pool_base = (layout.df_stack_usable_start + 5 * PAGE_SIZE) as u64;
    let mut arena = new_arena(pool_base, 46);
    let summary = arena.build_kernel_page_tables(&layout, &sections).unwrap();

    // Map MMIO and notify pages right after initial build.
    let bar = 0x38_001f_f000usize;
    arena
        .map_mmio_checked(bar, 0x2000, summary.image_start, summary.image_end)
        .unwrap();
    let notify_phys = 0xfe00_4000usize;
    arena
        .map_notify_page_fixed_checked(
            notify_phys,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        )
        .unwrap();
    let isr_phys = 0xfe00_2000usize;
    arena
        .map_isr_page_fixed_checked(
            isr_phys,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        )
        .unwrap();

    // Check every present PML4/PDPT/PD entry has PTE_ACCESSED set, every present leaf PTE
    // has PTE_ACCESSED set, and every writable leaf PTE has PTE_DIRTY set.
    let idx_of = |e: u64| -> usize { (((e & PAGE_MASK) - arena.pool_base) / 4096) as usize };
    for &pml4e in &arena.pml4.entries {
        if (pml4e & PTE_PRESENT) == 0 {
            continue;
        }
        assert_ne!(pml4e & PTE_ACCESSED, 0, "PML4E missing A bit: {pml4e:#x}");
        let pdpt_idx = idx_of(pml4e);
        for &pdpte in &arena.pool[pdpt_idx].entries {
            if (pdpte & PTE_PRESENT) == 0 {
                continue;
            }
            assert_ne!(pdpte & PTE_ACCESSED, 0, "PDPTE missing A bit: {pdpte:#x}");
            let pd_idx = idx_of(pdpte);
            for &pde in &arena.pool[pd_idx].entries {
                if (pde & PTE_PRESENT) == 0 {
                    continue;
                }
                assert_ne!(pde & PTE_ACCESSED, 0, "PDE missing A bit: {pde:#x}");
                let pt_idx = idx_of(pde);
                for &pte in &arena.pool[pt_idx].entries {
                    if (pte & PTE_PRESENT) == 0 {
                        continue;
                    }
                    assert_ne!(pte & PTE_ACCESSED, 0, "PTE missing A bit: {pte:#x}");
                    if (pte & PTE_WRITABLE) != 0 {
                        assert_ne!(pte & PTE_DIRTY, 0, "writable PTE missing D bit: {pte:#x}");
                    }
                }
            }
        }
    }

    // Mutate A/D bits to all 4 combinations across intermediate and leaf entries, then
    // invoke lookup_effective, check_notify_page_mapped, map_mmio_checked, and
    // map_notify_page_fixed_checked again.
    let text_va = sections[0].start as u64;
    let stack_va = layout.k_stack_usable_start as u64;
    let i4 = ((text_va >> 39) & 0x1ff) as usize;
    let i3 = ((text_va >> 30) & 0x1ff) as usize;
    let i2 = ((text_va >> 21) & 0x1ff) as usize;
    let i1_text = ((text_va >> 12) & 0x1ff) as usize;
    let i1_stack = ((stack_va >> 12) & 0x1ff) as usize;
    let pdpt_idx = idx_of(arena.pml4.entries[i4]);
    let pd_idx = idx_of(arena.pool[pdpt_idx].entries[i3]);
    let pt_idx = idx_of(arena.pool[pd_idx].entries[i2]);

    for &ad_bits in &[0u64, PTE_ACCESSED, PTE_DIRTY, PTE_ACCESSED | PTE_DIRTY] {
        let mask = !(PTE_ACCESSED | PTE_DIRTY);
        arena.pml4.entries[i4] = (arena.pml4.entries[i4] & mask) | ad_bits;
        arena.pool[pdpt_idx].entries[i3] = (arena.pool[pdpt_idx].entries[i3] & mask) | ad_bits;
        arena.pool[pd_idx].entries[i2] = (arena.pool[pd_idx].entries[i2] & mask) | ad_bits;
        arena.pool[pt_idx].entries[i1_text] =
            (arena.pool[pt_idx].entries[i1_text] & mask) | ad_bits;
        arena.pool[pt_idx].entries[i1_stack] =
            (arena.pool[pt_idx].entries[i1_stack] & mask) | ad_bits;

        let t_tr = arena.lookup_effective(text_va).unwrap();
        assert_eq!(t_tr.phys, text_va);
        assert!(!t_tr.writable && t_tr.executable && !t_tr.user && !t_tr.global && !t_tr.is_huge);

        let s_tr = arena.lookup_effective(stack_va).unwrap();
        assert_eq!(s_tr.phys, stack_va);
        assert!(s_tr.writable && !s_tr.executable && !s_tr.user && !s_tr.global && !s_tr.is_huge);

        assert!(arena.check_notify_page_mapped(MMIO_NOTIFY_BASE));
    }

    // Mutate notify page path A/D bits to 0 and call map_mmio_checked + map_notify_page_fixed_checked again.
    let n_va = MMIO_NOTIFY_BASE as u64;
    let ni4 = ((n_va >> 39) & 0x1ff) as usize;
    let ni3 = ((n_va >> 30) & 0x1ff) as usize;
    let ni2 = ((n_va >> 21) & 0x1ff) as usize;
    let ni1 = ((n_va >> 12) & 0x1ff) as usize;
    let n_pdpt = idx_of(arena.pml4.entries[ni4]);
    let n_pd = idx_of(arena.pool[n_pdpt].entries[ni3]);
    let n_pt = idx_of(arena.pool[n_pd].entries[ni2]);
    let mask = !(PTE_ACCESSED | PTE_DIRTY);
    arena.pml4.entries[ni4] &= mask;
    arena.pool[n_pdpt].entries[ni3] = (arena.pool[n_pdpt].entries[ni3] & mask) | PTE_DIRTY;
    arena.pool[n_pd].entries[ni2] =
        (arena.pool[n_pd].entries[ni2] & mask) | PTE_ACCESSED | PTE_DIRTY;
    arena.pool[n_pt].entries[ni1] &= mask;

    assert!(arena.check_notify_page_mapped(MMIO_NOTIFY_BASE));
    arena
        .map_mmio_checked(
            bar + 0x4000,
            PAGE_SIZE,
            summary.image_start,
            summary.image_end,
        )
        .unwrap();
    let notify_phys_2 = 0xfe00_5000usize;
    arena
        .map_notify_page_fixed_checked(
            notify_phys_2,
            PAGE_SIZE,
            true,
            summary.image_start,
            summary.image_end,
            layout.k_guard,
            layout.k_top_guard,
            layout.df_guard,
        )
        .unwrap();
    let n_pte = arena.pool[n_pt].entries[ni1];
    assert_eq!(n_pte & PTE_ACCESSED, PTE_ACCESSED);
    assert_eq!(n_pte & PTE_DIRTY, PTE_DIRTY);
    let n_tr = arena.lookup_effective(n_va).unwrap();
    assert_eq!(n_tr.phys, notify_phys_2 as u64);
    assert!(n_tr.writable && !n_tr.executable && n_tr.pwt && n_tr.pcd && !n_tr.user);
    assert!(arena.check_notify_page_mapped(MMIO_NOTIFY_BASE));
    assert!(arena.check_isr_page_mapped(MMIO_ISR_BASE));
}

fn build_synthetic_pe32_plus_page(
    lfanew: usize,
    opt_hdr_size: u16,
    size_of_headers: u32,
    sections: &[(u32, u32, u32, u32)],
) -> [u8; 4096] {
    let mut buf = [0u8; 4096];
    buf[0..2].copy_from_slice(&0x5a4du16.to_le_bytes());
    buf[0x3c..0x40].copy_from_slice(&(lfanew as u32).to_le_bytes());
    buf[lfanew..lfanew + 4].copy_from_slice(&0x0000_4550u32.to_le_bytes());
    let coff = lfanew + 4;
    buf[coff + 2..coff + 4].copy_from_slice(&(sections.len() as u16).to_le_bytes());
    buf[coff + 16..coff + 18].copy_from_slice(&opt_hdr_size.to_le_bytes());
    let opt = coff + 20;
    buf[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes());
    buf[opt + 60..opt + 64].copy_from_slice(&size_of_headers.to_le_bytes());
    let sec_table = opt + opt_hdr_size as usize;
    for (i, &(vsz, vrva, rsz, chars)) in sections.iter().enumerate() {
        let sh = sec_table + i * 40;
        buf[sh + 8..sh + 12].copy_from_slice(&vsz.to_le_bytes());
        buf[sh + 12..sh + 16].copy_from_slice(&vrva.to_le_bytes());
        buf[sh + 16..sh + 20].copy_from_slice(&rsz.to_le_bytes());
        buf[sh + 36..sh + 40].copy_from_slice(&chars.to_le_bytes());
    }
    buf
}

#[test]
fn pe32_plus_header_page_and_section_parsing() {
    use crate::{
        IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_WRITE, MAX_PE_SECTIONS, is_pe32_plus_header_page,
        parse_pe32_plus_headers,
    };

    let base = 0x1_4000_0000usize;
    let raw_secs = [
        (0x3000, 0x1000, 0x3000, IMAGE_SCN_MEM_EXECUTE),
        (0x1800, 0x4000, 0x2000, 0),
        (0, 0x6000, 0x1000, IMAGE_SCN_MEM_WRITE), // falls back to raw_size
        (0, 0x7000, 0, 0),                        // empty section -> start == 0
    ];
    let page = build_synthetic_pe32_plus_page(0x80, 0xf0, 0x1000, &raw_secs);
    assert!(is_pe32_plus_header_page(&page));

    let (hdr_sz, secs, nsec) = parse_pe32_plus_headers(&page, base).unwrap();
    assert_eq!(hdr_sz, 0x1000);
    assert_eq!(nsec, 4);
    assert_eq!(
        secs[0],
        PeSectionSpec {
            start: base + 0x1000,
            len: 0x3000,
            is_exec: true,
            is_write: false,
        }
    );
    assert_eq!(
        secs[1],
        PeSectionSpec {
            start: base + 0x4000,
            len: 0x1800,
            is_exec: false,
            is_write: false,
        }
    );
    assert_eq!(
        secs[2],
        PeSectionSpec {
            start: base + 0x6000,
            len: 0x1000,
            is_exec: false,
            is_write: true,
        }
    );
    assert_eq!(
        secs[3],
        PeSectionSpec {
            start: 0,
            len: 0,
            is_exec: false,
            is_write: false,
        }
    );
    for s in &secs[nsec..MAX_PE_SECTIONS] {
        assert_eq!(
            *s,
            PeSectionSpec {
                start: 0,
                len: 0,
                is_exec: false,
                is_write: false,
            }
        );
    }

    // Negative cases: bad MZ, unaligned/out-of-range e_lfanew, bad PE sig, PE32 (0x010b).
    let mut bad = page;
    bad[0] = 0;
    assert!(!is_pe32_plus_header_page(&bad));
    assert_eq!(
        parse_pe32_plus_headers(&bad, base),
        Err(MmuError::InvalidPeLayout)
    );

    let mut bad = page;
    bad[0x3c..0x40].copy_from_slice(&0x82u32.to_le_bytes()); // unaligned
    assert!(!is_pe32_plus_header_page(&bad));
    assert_eq!(
        parse_pe32_plus_headers(&bad, base),
        Err(MmuError::InvalidPeLayout)
    );

    let mut bad = page;
    bad[0x3c..0x40].copy_from_slice(&0x3cu32.to_le_bytes()); // < 0x40
    assert!(!is_pe32_plus_header_page(&bad));
    assert_eq!(
        parse_pe32_plus_headers(&bad, base),
        Err(MmuError::InvalidPeLayout)
    );

    let mut bad = page;
    bad[0x3c..0x40].copy_from_slice(&0x800u32.to_le_bytes()); // >= 0x800
    assert!(!is_pe32_plus_header_page(&bad));
    assert_eq!(
        parse_pe32_plus_headers(&bad, base),
        Err(MmuError::InvalidPeLayout)
    );

    let mut bad = page;
    bad[0x80] = b'X'; // corrupt PE\0\0
    assert!(!is_pe32_plus_header_page(&bad));
    assert_eq!(
        parse_pe32_plus_headers(&bad, base),
        Err(MmuError::InvalidPeLayout)
    );

    let mut bad = page;
    bad[0x80 + 24..0x80 + 26].copy_from_slice(&0x010bu16.to_le_bytes()); // PE32, not PE32+
    assert!(!is_pe32_plus_header_page(&bad));
    assert_eq!(
        parse_pe32_plus_headers(&bad, base),
        Err(MmuError::InvalidPeLayout)
    );

    // Reject truncated header slice, SizeOfHeaders > slice, section table past SizeOfHeaders,
    // opt_hdr_size < 64 / unaligned, num_sections == 0 / > MAX_PE_SECTIONS, and RVA overflow.
    assert_eq!(
        parse_pe32_plus_headers(&page[..0x3f], base),
        Err(MmuError::InvalidPeLayout)
    );
    assert_eq!(
        parse_pe32_plus_headers(&page[..0x80 + 87], base),
        Err(MmuError::InvalidPeLayout)
    );
    let oversized_hdr = build_synthetic_pe32_plus_page(0x80, 0xf0, 0x2000, &raw_secs);
    assert_eq!(
        parse_pe32_plus_headers(&oversized_hdr, base),
        Err(MmuError::InvalidPeLayout)
    );
    let tiny_hdr = build_synthetic_pe32_plus_page(0x80, 0xf0, 0x80 + 24 + 0xf0 + 40, &raw_secs);
    assert_eq!(
        parse_pe32_plus_headers(&tiny_hdr, base),
        Err(MmuError::InvalidPeLayout)
    );
    let bad_opt = build_synthetic_pe32_plus_page(0x80, 60, 0x1000, &raw_secs);
    assert_eq!(
        parse_pe32_plus_headers(&bad_opt, base),
        Err(MmuError::InvalidPeLayout)
    );
    let unaligned_opt = build_synthetic_pe32_plus_page(0x80, 66, 0x1000, &raw_secs);
    assert_eq!(
        parse_pe32_plus_headers(&unaligned_opt, base),
        Err(MmuError::InvalidPeLayout)
    );
    let zero_secs = build_synthetic_pe32_plus_page(0x80, 0xf0, 0x1000, &[]);
    assert_eq!(
        parse_pe32_plus_headers(&zero_secs, base),
        Err(MmuError::InvalidPeLayout)
    );
    let too_many = [(0u32, 0u32, 0u32, 0u32); MAX_PE_SECTIONS + 1];
    let too_many_page = build_synthetic_pe32_plus_page(0x80, 0xf0, 0x1000, &too_many);
    assert_eq!(
        parse_pe32_plus_headers(&too_many_page, base),
        Err(MmuError::InvalidPeLayout)
    );
    assert_eq!(
        parse_pe32_plus_headers(&page, usize::MAX - 0x500),
        Err(MmuError::AddressOverflow)
    );
    // `image_base + virt_rva` fits, but `sec_start + sec_len` overflows `usize::MAX`.
    assert_eq!(
        parse_pe32_plus_headers(&page, usize::MAX - 0x2000),
        Err(MmuError::AddressOverflow)
    );
}
