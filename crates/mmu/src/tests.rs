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
    assert_eq!(MMIO_ISR_BASE, MMIO_NOTIFY_BASE + 2 * PAGE_SIZE);
    assert_eq!(arena.pool_used, pool_used_before_isr);
    assert!(arena.check_isr_page_mapped(isr_mapped));
    let ntr_p1 = arena
        .lookup_effective((MMIO_NOTIFY_BASE + PAGE_SIZE + 0x12) as u64)
        .unwrap();
    assert_eq!(ntr_p1.phys, (notify_phys + 0x12) as u64);
    assert!(ntr_p1.writable && !ntr_p1.executable && ntr_p1.pwt && ntr_p1.pcd && !ntr_p1.user);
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

#[inline(never)]
fn alloc_empty_arena() -> Box<PageTableArena> {
    Box::new(PageTableArena::empty())
}

type SmpClusterFixture = (
    std::vec::Vec<Box<PageTableArena>>,
    KernelMemoryLayout,
    [PeSectionSpec; 4],
    std::vec::Vec<crate::PhysRange>,
    std::vec::Vec<crate::SingleWriterRange>,
    std::vec::Vec<crate::PhysRange>,
    u64, // core0_ctrl_pa
    u64, // boot_seed_pa
    u64, // lapic_pa
);

#[inline(never)]
fn build_smp_cluster(num_cores: usize, interleaved_private: bool) -> SmpClusterFixture {
    use crate::{
        ApFixedMappings, ApRemapEntry, BOOT_SEED_BASE, CORE0_CTRL_READ_BASE, CORE0_CTRL_WRITE_BASE,
        MMIO_LAPIC_BASE, PhysRange, SingleWriterPage, SingleWriterRange, build_ap_page_tables,
        lock_vma_range_ro,
    };

    let (layout, sections) = sample_layout_and_sections();
    // Place Core 0's ARENA (PML4 + PT_POOL = 129 pages) inside `.bss` after `df_stack`.
    let bsp_pml4_pa = (layout.df_stack_usable_start + 4 * PAGE_SIZE) as u64;
    let bsp_pool_pa = bsp_pml4_pa + PAGE_SIZE as u64;
    let mmap_buf_va = bsp_pool_pa + (PT_POOL_PAGES as u64) * (PAGE_SIZE as u64);
    let mmap_buf_pages = 2usize;

    let boot_seed_pa = 0x2000_0000u64;
    let core0_ctrl_pa = 0x2000_1000u64;
    let lapic_pa = 0xfee0_0000u64;
    let notify_pa = 0xfe00_4000u64;
    let isr_pa = 0xfe00_2000u64;

    let ro_flags = PTE_PRESENT | PTE_ACCESSED | PTE_NX;
    let rw_flags = PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
    let uc_rw_flags =
        PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX;

    // Build Core 0 (BSP) arena.
    let mut bsp = alloc_empty_arena();
    bsp.init(bsp_pml4_pa, bsp_pool_pa, 46).unwrap();
    let summary = bsp.build_kernel_page_tables(&layout, &sections).unwrap();
    bsp.map_notify_page_fixed_checked(
        notify_pa as usize,
        PAGE_SIZE,
        true,
        summary.image_start,
        summary.image_end,
        layout.k_guard,
        layout.k_top_guard,
        layout.df_guard,
    )
    .unwrap();
    bsp.map_isr_page_fixed_checked(
        isr_pa as usize,
        PAGE_SIZE,
        true,
        summary.image_start,
        summary.image_end,
        layout.k_guard,
        layout.k_top_guard,
        layout.df_guard,
    )
    .unwrap();
    bsp.map_page_4k(MMIO_LAPIC_BASE as u64, lapic_pa, uc_rw_flags)
        .unwrap();
    bsp.map_page_4k(BOOT_SEED_BASE as u64, boot_seed_pa, ro_flags)
        .unwrap();
    bsp.map_page_4k(CORE0_CTRL_READ_BASE as u64, core0_ctrl_pa, ro_flags)
        .unwrap();
    bsp.map_page_4k(CORE0_CTRL_WRITE_BASE as u64, core0_ctrl_pa, rw_flags)
        .unwrap();
    // Lock Core 0's ARENA (PML4 + 128 PT pool pages = 129 pages) read-only for (I-2).
    lock_vma_range_ro(&mut bsp, bsp_pml4_pa, 1 + PT_POOL_PAGES).unwrap();

    let mut arenas = std::vec::Vec::new();
    arenas.push(bsp);

    // Build AP arenas `1..num_cores`.
    let bss_start = sections[2].start as u64;
    let bss_pages = sections[2].len / PAGE_SIZE;
    for c in 1..num_cores {
        let ap_base = 0x3000_0000u64 + (c as u64) * 0x0100_0000u64;
        let ap_pml4_pa = ap_base;
        let ap_pool_pa = ap_base + PAGE_SIZE as u64;
        let ap_dummy_ctrl_pa = ap_base + ((1 + PT_POOL_PAGES) as u64) * (PAGE_SIZE as u64);
        let ap_priv_base = ap_dummy_ctrl_pa + PAGE_SIZE as u64;

        let mut remaps = std::vec::Vec::new();
        for p in 0..bss_pages {
            let va = bss_start + (p as u64) * (PAGE_SIZE as u64);
            if va == layout.k_guard as u64
                || va == layout.k_top_guard as u64
                || va == layout.df_guard as u64
                || (va >= bsp_pml4_pa
                    && va < bsp_pml4_pa + ((1 + PT_POOL_PAGES) as u64) * (PAGE_SIZE as u64))
                || (va >= mmap_buf_va
                    && va < mmap_buf_va + (mmap_buf_pages as u64) * (PAGE_SIZE as u64))
            {
                continue;
            }
            let phys = if interleaved_private {
                // Interleave physical frames across cores so bounding boxes overlap
                // (exercising the exact leaf-by-leaf pairwise disjointness fallback!).
                0x4000_0000u64 + ((p * num_cores + c) as u64) * (PAGE_SIZE as u64)
            } else {
                ap_priv_base + (p as u64) * (PAGE_SIZE as u64)
            };
            remaps.push(ApRemapEntry {
                vaddr: va,
                phys,
                flags: rw_flags,
            });
        }

        let fixed = ApFixedMappings {
            boot_seed_pa,
            core0_ctrl_read_pa: core0_ctrl_pa,
            core0_ctrl_write_dummy_pa: ap_dummy_ctrl_pa,
            notify_pa,
            notify_uncacheable: true,
            isr_pa,
            isr_uncacheable: true,
            lapic_pa,
            bsp_arena_va: bsp_pml4_pa,
            bsp_arena_pages: 1 + PT_POOL_PAGES,
            mmap_buf_va,
            mmap_buf_pages,
            buddy_tx_slab_pa: 0,
            buddy_rx_slab_pa: 0,
        };
        let mut ap = alloc_empty_arena();
        let ap_summary = build_ap_page_tables(
            &mut ap, ap_pml4_pa, ap_pool_pa, 46, &layout, &sections, &remaps, &fixed,
        )
        .unwrap();
        assert_eq!(ap_summary.rx_pages, 4);
        assert!(ap_summary.pool_used <= PT_POOL_PAGES);
        // Verify AP guards, BSP ARENA, and MMAP_BUF are unmapped.
        assert!(ap.lookup_effective(0).is_none());
        assert!(ap.lookup_effective(layout.k_guard as u64).is_none());
        assert!(ap.lookup_effective(layout.k_top_guard as u64).is_none());
        assert!(
            ap.lookup_effective(layout.k_top_guard as u64 + 0x123)
                .is_none()
        );
        assert!(ap.lookup_effective(layout.df_guard as u64).is_none());
        assert!(ap.lookup_effective(bsp_pml4_pa).is_none());
        assert!(ap.lookup_effective(bsp_pool_pa).is_none());
        assert!(ap.lookup_effective(mmap_buf_va).is_none());
        arenas.push(ap);
    }

    let shared_ro = std::vec![
        PhysRange {
            start_phys: layout.image_base as u64,
            num_pages: 1,
        },
        PhysRange {
            start_phys: sections[0].start as u64,
            num_pages: sections[0].len / PAGE_SIZE,
        },
        PhysRange {
            start_phys: sections[1].start as u64,
            num_pages: sections[1].len / PAGE_SIZE,
        },
        PhysRange {
            start_phys: boot_seed_pa,
            num_pages: 1,
        },
    ];
    let single_writer: std::vec::Vec<SingleWriterRange> = std::vec![
        SingleWriterPage {
            owner_core: 0,
            phys_page: core0_ctrl_pa,
        }
        .as_range(),
    ];
    let mmio = std::vec![
        PhysRange {
            start_phys: lapic_pa,
            num_pages: 1,
        },
        PhysRange {
            start_phys: notify_pa,
            num_pages: 1,
        },
        PhysRange {
            start_phys: isr_pa,
            num_pages: 1,
        },
    ];

    (
        arenas,
        layout,
        sections,
        shared_ro,
        single_writer,
        mmio,
        core0_ctrl_pa,
        boot_seed_pa,
        lapic_pa,
    )
}

#[test]
fn lock_vma_range_ro_locks_arena_and_preserves_other_mappings() {
    use crate::lock_vma_range_ro;

    let (layout, sections) = sample_layout_and_sections();
    let pool_base = (layout.df_stack_usable_start + 5 * PAGE_SIZE) as u64;
    let pml4_base = pool_base - PAGE_SIZE as u64;
    let mut arena = new_arena(pool_base, 46);
    arena.build_kernel_page_tables(&layout, &sections).unwrap();

    // Initially PML4 and PT_POOL are RW- | NX.
    assert!(arena.lookup_effective(pml4_base).unwrap().writable);
    assert!(arena.lookup_effective(pool_base).unwrap().writable);

    // Unaligned and unmapped ranges fail atomically.
    assert_eq!(
        lock_vma_range_ro(&mut arena, pml4_base + 1, 1),
        Err(MmuError::UnalignedAddress)
    );
    assert_eq!(
        lock_vma_range_ro(&mut arena, layout.k_guard as u64, 2),
        Err(MmuError::OverlapsUnexpectedMapping)
    );
    assert!(arena.lookup_effective(pml4_base).unwrap().writable);

    // Lock the entire 129-page ARENA (PML4 + PT_POOL) R-- | NX.
    lock_vma_range_ro(&mut arena, pml4_base, 1 + PT_POOL_PAGES).unwrap();
    for p in 0..(1 + PT_POOL_PAGES) {
        let va = pml4_base + (p as u64) * (PAGE_SIZE as u64);
        let tr = arena.lookup_effective(va + 0x42).unwrap();
        assert_eq!(tr.phys, va + 0x42);
        assert!(!tr.writable && !tr.executable && !tr.user && !tr.pwt && !tr.pcd && !tr.is_huge);
    }

    // Surrounding mappings (.text, .rdata, stack, guards) are completely preserved.
    let txt = arena.lookup_effective(sections[0].start as u64).unwrap();
    assert!(!txt.writable && txt.executable);
    let stk = arena
        .lookup_effective(layout.k_stack_usable_start as u64)
        .unwrap();
    assert!(stk.writable && !stk.executable);
    assert!(arena.lookup_effective(layout.k_guard as u64).is_none());
}

#[test]
fn smp_two_core_and_four_core_isolation_positive_and_stage2_buddy_slabs() {
    use crate::{SingleWriterRange, verify_smp_arenas_isolated_exec};

    // 1. Positive 2-core contiguous private RAM.
    let (arenas2, _l, _s, shared_ro, sw, mmio, _, _, _) = build_smp_cluster(2, false);
    let refs2: std::vec::Vec<&PageTableArena> = arenas2.iter().map(|a| a.as_ref()).collect();
    assert!(verify_smp_arenas_isolated_exec(
        &refs2, &shared_ro, &sw, &mmio
    ));

    // 2. Positive 4-core contiguous private RAM + Stage 2 buddy-slab single-writer ranges.
    let (mut arenas4, _l, _s, shared_ro, mut sw4, mmio, _, _, _) = build_smp_cluster(4, false);
    let rw_flags = PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
    let ro_flags = PTE_PRESENT | PTE_ACCESSED | PTE_NX;
    let buddy_tx_vma = 0x1_6020_0000u64;
    let buddy_rx_vma = 0x1_6040_0000u64;
    let slab_pages = 4usize;
    let slab_phys = [
        0x5000_0000u64,
        0x5001_0000u64,
        0x5002_0000u64,
        0x5003_0000u64,
    ];
    for c in 0..4usize {
        sw4.push(SingleWriterRange {
            owner_core: c,
            start_phys: slab_phys[c],
            num_pages: slab_pages,
        });
        for p in 0..slab_pages {
            let off = (p as u64) * (PAGE_SIZE as u64);
            arenas4[c]
                .map_page_4k(buddy_tx_vma + off, slab_phys[c] + off, rw_flags)
                .unwrap();
            arenas4[c]
                .map_page_4k(buddy_rx_vma + off, slab_phys[c ^ 1] + off, ro_flags)
                .unwrap();
        }
    }
    let refs4: std::vec::Vec<&PageTableArena> = arenas4.iter().map(|a| a.as_ref()).collect();
    assert!(verify_smp_arenas_isolated_exec(
        &refs4, &shared_ro, &sw4, &mmio
    ));

    // 3. Positive 4-core with interleaved/fragmented private RAM (exercises slow-path fallback!).
    let (arenas4_frag, _l, _s, shared_ro, sw, mmio, _, _, _) = build_smp_cluster(4, true);
    let refs4_frag: std::vec::Vec<&PageTableArena> =
        arenas4_frag.iter().map(|a| a.as_ref()).collect();
    assert!(verify_smp_arenas_isolated_exec(
        &refs4_frag,
        &shared_ro,
        &sw,
        &mmio
    ));
}

#[test]
fn smp_isolation_negative_tests() {
    use crate::{CORE0_CTRL_WRITE_BASE, SingleWriterRange, verify_smp_arenas_isolated_exec};

    let rw_flags = PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
    let rx_flags = PTE_PRESENT | PTE_ACCESSED;

    // Negative 1: writable shared-RO frame (I-3) caught!
    {
        let (mut arenas, _l, _s, shared_ro, sw, mmio, _, boot_seed_pa, _) =
            build_smp_cluster(2, false);
        arenas[1]
            .map_page_4k(0x2_0000_0000, boot_seed_pa, rw_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 2a: Core 0 leaves its own ARENA writable (violates I-2 self-immutability)!
    {
        let (mut arenas, _l, _s, shared_ro, sw, mmio, _, _, _) = build_smp_cluster(2, false);
        let bsp_pml4 = arenas[0].pml4_base;
        arenas[0].map_page_4k(bsp_pml4, bsp_pml4, rw_flags).unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 2b: Core 0 maps AP 1's peer PML4 frame writable (violates I-2)!
    {
        let (mut arenas, _l, _s, shared_ro, sw, mmio, _, _, _) = build_smp_cluster(2, false);
        let ap_pml4 = arenas[1].pml4_base;
        arenas[0]
            .map_page_4k(0x2_0000_0000, ap_pml4, rw_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 3a: AP 1 maps `core0_ctrl_pa` writable at CORE0_CTRL_WRITE_BASE (violates I-4)!
    {
        let (mut arenas, _l, _s, shared_ro, sw, mmio, core0_ctrl_pa, _, _) =
            build_smp_cluster(2, false);
        arenas[1]
            .map_page_4k(CORE0_CTRL_WRITE_BASE as u64, core0_ctrl_pa, rw_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 3b: Core 0 maps `core0_ctrl_pa` executable (violates I-4 !executable)!
    {
        let (mut arenas, _l, _s, shared_ro, sw, mmio, core0_ctrl_pa, _, _) =
            build_smp_cluster(2, false);
        arenas[0]
            .map_page_4k(0x2_0000_0000, core0_ctrl_pa, rx_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 3c: Conflicting owners in `single_writer_ranges` rejected!
    {
        let (arenas, _l, _s, shared_ro, mut sw, mmio, core0_ctrl_pa, _, _) =
            build_smp_cluster(2, false);
        sw.push(SingleWriterRange {
            owner_core: 1,
            start_phys: core0_ctrl_pa,
            num_pages: 1,
        });
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 4: Aliased private RAM across Core 0 and AP 1 (violates I-5)!
    {
        let (mut arenas, layout, _s, shared_ro, sw, mmio, _, _, _) = build_smp_cluster(2, false);
        let bsp_stack_pa = layout.k_stack_usable_start as u64;
        arenas[1]
            .map_page_4k(0x2_0000_0000, bsp_stack_pa, rw_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 5: Non-UC MMIO mapping rejected!
    {
        let (mut arenas, _l, _s, shared_ro, sw, mmio, _, _, lapic_pa) = build_smp_cluster(2, false);
        arenas[1]
            .map_page_4k(0x2_0000_0000, lapic_pa, rw_flags) // missing PWT|PCD!
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 6: Missing PTE_DIRTY on a writable leaf rejected (violates I-1 A/D preset)!
    {
        let (mut arenas, _l, _s, shared_ro, sw, mmio, _, _, _) = build_smp_cluster(2, false);
        arenas[1]
            .map_page_4k(
                0x2_0000_0000,
                0x6000_0000,
                PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_NX, // missing PTE_DIRTY!
            )
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_smp_arenas_isolated_exec(
            &refs, &shared_ro, &sw, &mmio
        ));
    }
}

type BuddyClusterFixture = (
    std::vec::Vec<Box<PageTableArena>>,
    crate::BuddyPodConfig,
    std::vec::Vec<crate::PhysRange>,
    std::vec::Vec<crate::SingleWriterRange>,
    std::vec::Vec<crate::PhysRange>,
    KernelMemoryLayout,
);

#[inline(never)]
fn build_buddy_cluster(num_cores: usize) -> BuddyClusterFixture {
    use crate::{
        ApFixedMappings, ApRemapEntry, BOOT_SEED_BASE, BUDDY_CT_PAGES, BUDDY_GUARD_PAGES,
        BUDDY_GUARD_VMA, BUDDY_PUB_PAGES, BUDDY_RX_CT_VMA, BUDDY_RX_PUB_VMA, BUDDY_RX_SEC_VMA,
        BUDDY_SEC_PAGES, BUDDY_SLAB_BYTES, BUDDY_SLAB_PAGES, BUDDY_TX_CT_VMA, BUDDY_TX_PUB_VMA,
        BUDDY_TX_SEC_VMA, BuddyPodConfig, CORE0_CTRL_READ_BASE, CORE0_CTRL_WRITE_BASE,
        MAX_SMP_CORES, MMIO_LAPIC_BASE, PhysRange, SingleWriterPage, SingleWriterRange,
        build_ap_page_tables, lock_vma_range_ro, map_buddy_slabs_checked,
    };

    assert_eq!(BUDDY_PUB_PAGES, 4);
    assert_eq!(BUDDY_SEC_PAGES, 2);
    assert_eq!(BUDDY_CT_PAGES, 64);
    assert_eq!(BUDDY_SLAB_PAGES, 70);
    assert_eq!(BUDDY_SLAB_BYTES, 70 * PAGE_SIZE);
    assert_eq!(BUDDY_TX_PUB_VMA, 0x1_6020_0000);
    assert_eq!(BUDDY_TX_SEC_VMA, 0x1_6020_4000);
    assert_eq!(BUDDY_TX_CT_VMA, 0x1_6020_6000);
    assert_eq!(BUDDY_GUARD_VMA, 0x1_6024_6000);
    assert_eq!(BUDDY_GUARD_PAGES, 442);
    assert_eq!(BUDDY_RX_PUB_VMA, 0x1_6040_0000);
    assert_eq!(BUDDY_RX_SEC_VMA, 0x1_6040_4000);
    assert_eq!(BUDDY_RX_CT_VMA, 0x1_6040_6000);

    let (layout, sections) = sample_layout_and_sections();
    let bsp_pml4_pa = (layout.df_stack_usable_start + 4 * PAGE_SIZE) as u64;
    let bsp_pool_pa = bsp_pml4_pa + PAGE_SIZE as u64;
    let mmap_buf_va = bsp_pool_pa + (PT_POOL_PAGES as u64) * (PAGE_SIZE as u64);
    let mmap_buf_pages = 2usize;

    let boot_seed_pa = 0x2000_0000u64;
    let core0_ctrl_pa = 0x2000_1000u64;
    let lapic_pa = 0xfee0_0000u64;
    let notify_pa = 0xfe00_4000u64;
    let isr_pa = 0xfe00_2000u64;

    let ro_flags = PTE_PRESENT | PTE_ACCESSED | PTE_NX;
    let rw_flags = PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
    let uc_rw_flags =
        PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX;

    let mut slab_phys = [0u64; MAX_SMP_CORES];
    for (c, slot) in slab_phys.iter_mut().enumerate().take(num_cores) {
        *slot = 0x5000_0000u64 + (c as u64) * 0x0010_0000u64;
    }
    let standalone_rx_dummy_pa = if num_cores % 2 == 1 {
        0x5f00_0000u64
    } else {
        0u64
    };
    let rx_for = |c: usize| -> u64 {
        let peer = c ^ 1;
        if peer < num_cores {
            slab_phys[peer]
        } else {
            standalone_rx_dummy_pa
        }
    };

    // Build Core 0 (BSP) arena + map buddy slabs (+2 PT pages: PD[257] & PD[258]).
    let mut bsp = alloc_empty_arena();
    bsp.init(bsp_pml4_pa, bsp_pool_pa, 46).unwrap();
    let summary = bsp.build_kernel_page_tables(&layout, &sections).unwrap();
    bsp.map_notify_page_fixed_checked(
        notify_pa as usize,
        PAGE_SIZE,
        true,
        summary.image_start,
        summary.image_end,
        layout.k_guard,
        layout.k_top_guard,
        layout.df_guard,
    )
    .unwrap();
    bsp.map_isr_page_fixed_checked(
        isr_pa as usize,
        PAGE_SIZE,
        true,
        summary.image_start,
        summary.image_end,
        layout.k_guard,
        layout.k_top_guard,
        layout.df_guard,
    )
    .unwrap();
    bsp.map_page_4k(MMIO_LAPIC_BASE as u64, lapic_pa, uc_rw_flags)
        .unwrap();
    bsp.map_page_4k(BOOT_SEED_BASE as u64, boot_seed_pa, ro_flags)
        .unwrap();
    bsp.map_page_4k(CORE0_CTRL_READ_BASE as u64, core0_ctrl_pa, ro_flags)
        .unwrap();
    bsp.map_page_4k(CORE0_CTRL_WRITE_BASE as u64, core0_ctrl_pa, rw_flags)
        .unwrap();

    // MMIO BARs overlapping buddy slab VMAs must be rejected.
    assert_eq!(
        bsp.map_mmio_checked(
            BUDDY_TX_PUB_VMA,
            PAGE_SIZE,
            summary.image_start,
            summary.image_end
        ),
        Err(MmuError::OverlapsUnexpectedMapping)
    );
    assert_eq!(
        bsp.map_mmio_checked(
            BUDDY_RX_CT_VMA,
            PAGE_SIZE,
            summary.image_start,
            summary.image_end
        ),
        Err(MmuError::OverlapsUnexpectedMapping)
    );

    let pool_before_buddy = bsp.pool_used;
    map_buddy_slabs_checked(
        &mut bsp,
        slab_phys[0],
        rx_for(0),
        summary.image_start,
        summary.image_end,
    )
    .unwrap();
    assert_eq!(bsp.pool_used, pool_before_buddy + 2);
    assert!(bsp.pool_used <= 21);
    lock_vma_range_ro(&mut bsp, bsp_pml4_pa, 1 + PT_POOL_PAGES).unwrap();

    let mut arenas = std::vec::Vec::new();
    arenas.push(bsp);

    // Build AP arenas `1..num_cores` via `build_ap_page_tables` with buddy slabs enabled.
    let bss_start = sections[2].start as u64;
    let bss_pages = sections[2].len / PAGE_SIZE;
    for (c, &tx_pa) in slab_phys.iter().enumerate().take(num_cores).skip(1) {
        let ap_base = 0x3000_0000u64 + (c as u64) * 0x0100_0000u64;
        let ap_pml4_pa = ap_base;
        let ap_pool_pa = ap_base + PAGE_SIZE as u64;
        let ap_dummy_ctrl_pa = ap_base + ((1 + PT_POOL_PAGES) as u64) * (PAGE_SIZE as u64);
        let ap_priv_base = ap_dummy_ctrl_pa + PAGE_SIZE as u64;

        let mut remaps = std::vec::Vec::new();
        for p in 0..bss_pages {
            let va = bss_start + (p as u64) * (PAGE_SIZE as u64);
            if va == layout.k_guard as u64
                || va == layout.k_top_guard as u64
                || va == layout.df_guard as u64
                || (va >= bsp_pml4_pa
                    && va < bsp_pml4_pa + ((1 + PT_POOL_PAGES) as u64) * (PAGE_SIZE as u64))
                || (va >= mmap_buf_va
                    && va < mmap_buf_va + (mmap_buf_pages as u64) * (PAGE_SIZE as u64))
            {
                continue;
            }
            remaps.push(ApRemapEntry {
                vaddr: va,
                phys: ap_priv_base + (p as u64) * (PAGE_SIZE as u64),
                flags: rw_flags,
            });
        }

        let fixed = ApFixedMappings {
            boot_seed_pa,
            core0_ctrl_read_pa: core0_ctrl_pa,
            core0_ctrl_write_dummy_pa: ap_dummy_ctrl_pa,
            notify_pa,
            notify_uncacheable: true,
            isr_pa,
            isr_uncacheable: true,
            lapic_pa,
            bsp_arena_va: bsp_pml4_pa,
            bsp_arena_pages: 1 + PT_POOL_PAGES,
            mmap_buf_va,
            mmap_buf_pages,
            buddy_tx_slab_pa: tx_pa,
            buddy_rx_slab_pa: rx_for(c),
        };
        let mut ap = alloc_empty_arena();
        let ap_summary = build_ap_page_tables(
            &mut ap, ap_pml4_pa, ap_pool_pa, 46, &layout, &sections, &remaps, &fixed,
        )
        .unwrap();
        assert!(ap_summary.pool_used <= 21);
        arenas.push(ap);
    }

    let shared_ro = std::vec![
        PhysRange {
            start_phys: layout.image_base as u64,
            num_pages: 1,
        },
        PhysRange {
            start_phys: sections[0].start as u64,
            num_pages: sections[0].len / PAGE_SIZE,
        },
        PhysRange {
            start_phys: sections[1].start as u64,
            num_pages: sections[1].len / PAGE_SIZE,
        },
        PhysRange {
            start_phys: boot_seed_pa,
            num_pages: 1,
        },
    ];
    let mut single_writer: std::vec::Vec<SingleWriterRange> = std::vec![
        SingleWriterPage {
            owner_core: 0,
            phys_page: core0_ctrl_pa,
        }
        .as_range(),
    ];
    for &sp in slab_phys.iter().take(num_cores) {
        single_writer.push(SingleWriterRange {
            owner_core: single_writer.len() - 1,
            start_phys: sp,
            num_pages: BUDDY_SLAB_PAGES,
        });
    }
    let mmio = std::vec![
        PhysRange {
            start_phys: lapic_pa,
            num_pages: 1,
        },
        PhysRange {
            start_phys: notify_pa,
            num_pages: 1,
        },
        PhysRange {
            start_phys: isr_pa,
            num_pages: 1,
        },
    ];
    let cfg = BuddyPodConfig {
        num_cores,
        slab_phys,
        standalone_rx_dummy_pa,
    };
    (arenas, cfg, shared_ro, single_writer, mmio, layout)
}

#[test]
fn buddy_pod_isolation_positive_1_2_3_and_4_cores() {
    use crate::{
        BUDDY_GUARD_VMA, BUDDY_RX_CT_VMA, BUDDY_RX_PUB_VMA, BUDDY_RX_SEC_VMA, BUDDY_SLAB_BYTES,
        BUDDY_TX_CT_VMA, BUDDY_TX_PUB_VMA, BUDDY_TX_SEC_VMA, verify_buddy_pods_isolated_exec,
    };

    for num_cores in [1usize, 2, 3, 4] {
        let (arenas, cfg, shared_ro, sw, mmio, _layout) = build_buddy_cluster(num_cores);
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(
            verify_buddy_pods_isolated_exec(&refs, &cfg, &shared_ro, &sw, &mmio),
            "expected buddy pod isolation to pass for {num_cores} cores"
        );

        for (c, arena) in arenas.iter().enumerate() {
            assert!(arena.pool_used <= 21);
            // TX pub/sec/ct map RW- | NX to slab_phys[c].
            let tx_pub = arena.lookup_effective(BUDDY_TX_PUB_VMA as u64).unwrap();
            assert_eq!(tx_pub.phys, cfg.slab_phys[c]);
            assert!(tx_pub.writable && !tx_pub.executable && !tx_pub.pwt && !tx_pub.pcd);

            let tx_sec = arena.lookup_effective(BUDDY_TX_SEC_VMA as u64).unwrap();
            assert_eq!(tx_sec.phys, cfg.slab_phys[c] + 0x4000);
            assert!(tx_sec.writable && !tx_sec.executable);

            let tx_ct = arena.lookup_effective(BUDDY_TX_CT_VMA as u64).unwrap();
            assert_eq!(tx_ct.phys, cfg.slab_phys[c] + 0x6000);
            assert!(tx_ct.writable && !tx_ct.executable);

            // Guard (1,768 KiB) strictly unmapped at both boundaries.
            assert!(arena.lookup_effective(BUDDY_GUARD_VMA as u64).is_none());
            assert!(
                arena
                    .lookup_effective((BUDDY_RX_PUB_VMA - PAGE_SIZE) as u64)
                    .is_none()
            );

            // RX pub/sec/ct map R-- | NX to buddy's slab (or standalone dummy).
            let expected_rx = if (c ^ 1) < num_cores {
                cfg.slab_phys[c ^ 1]
            } else {
                cfg.standalone_rx_dummy_pa
            };
            let rx_pub = arena.lookup_effective(BUDDY_RX_PUB_VMA as u64).unwrap();
            assert_eq!(rx_pub.phys, expected_rx);
            assert!(!rx_pub.writable && !rx_pub.executable && !rx_pub.pwt && !rx_pub.pcd);

            let rx_sec = arena.lookup_effective(BUDDY_RX_SEC_VMA as u64).unwrap();
            assert_eq!(rx_sec.phys, expected_rx + 0x4000);
            assert!(!rx_sec.writable && !rx_sec.executable);

            let rx_ct = arena
                .lookup_effective((BUDDY_RX_PUB_VMA + BUDDY_SLAB_BYTES - PAGE_SIZE) as u64)
                .unwrap();
            assert_eq!(
                rx_ct.phys,
                expected_rx + (BUDDY_SLAB_BYTES - PAGE_SIZE) as u64
            );
            assert!(!rx_ct.writable && !rx_ct.executable);
            let _ = BUDDY_RX_CT_VMA;
        }
    }
}

#[test]
fn buddy_pod_isolation_negative_tests() {
    use crate::{
        BUDDY_GUARD_VMA, BUDDY_RX_PUB_VMA, BUDDY_TX_PUB_VMA, map_buddy_slabs_checked,
        verify_buddy_pods_isolated_exec,
    };

    let ro_flags = PTE_PRESENT | PTE_ACCESSED | PTE_NX;
    let rw_flags = PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
    let rx_flags = PTE_PRESENT | PTE_ACCESSED;

    // Negative 1: Cross-pod read leak (`CR3[2]` in pod 1 reading `slab_phys[0]` from pod 0)!
    {
        let (mut arenas, cfg, shared_ro, sw, mmio, _) = build_buddy_cluster(4);
        arenas[2]
            .map_page_4k(0x2_0000_0000, cfg.slab_phys[0], ro_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_buddy_pods_isolated_exec(
            &refs, &cfg, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 2: Writable RX buddy slab (`CR3[1]` writing `slab_phys[0]`)!
    {
        let (mut arenas, cfg, shared_ro, sw, mmio, _) = build_buddy_cluster(2);
        arenas[1]
            .map_page_4k(BUDDY_RX_PUB_VMA as u64, cfg.slab_phys[0], rw_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_buddy_pods_isolated_exec(
            &refs, &cfg, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 3a: Executable TX buddy slab!
    {
        let (mut arenas, cfg, shared_ro, sw, mmio, _) = build_buddy_cluster(2);
        arenas[0]
            .map_page_4k(BUDDY_TX_PUB_VMA as u64, cfg.slab_phys[0], rx_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_buddy_pods_isolated_exec(
            &refs, &cfg, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 3b: Executable RX buddy slab!
    {
        let (mut arenas, cfg, shared_ro, sw, mmio, _) = build_buddy_cluster(2);
        arenas[1]
            .map_page_4k(BUDDY_RX_PUB_VMA as u64, cfg.slab_phys[0], rx_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_buddy_pods_isolated_exec(
            &refs, &cfg, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 4: Guard page inside `0x1_6024_6000..0x1_6040_0000` mapped!
    {
        let (mut arenas, cfg, shared_ro, sw, mmio, _) = build_buddy_cluster(2);
        arenas[1]
            .map_page_4k(BUDDY_GUARD_VMA as u64 + 4096, 0x6200_0000, ro_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_buddy_pods_isolated_exec(
            &refs, &cfg, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 5a: Slab aliasing kernel image / BSP PT pool or AP PT pool rejected by `map_buddy_slabs_checked`!
    {
        let (layout, sections) = sample_layout_and_sections();
        let pool_base = (layout.df_stack_usable_start + 5 * PAGE_SIZE) as u64;
        let mut arena = new_arena(pool_base, 46);
        let summary = arena.build_kernel_page_tables(&layout, &sections).unwrap();
        // BSP pool lives inside kernel `.bss` image -> rejected as `OverlapsKernelImage`.
        assert_eq!(
            map_buddy_slabs_checked(
                &mut arena,
                pool_base,
                0x5100_0000,
                summary.image_start,
                summary.image_end,
            ),
            Err(MmuError::OverlapsKernelImage)
        );
        // External AP-style pool outside kernel image -> rejected as `OverlapsUnexpectedMapping`.
        let mut ext_arena = new_arena(0x3000_1000, 46);
        assert_eq!(
            map_buddy_slabs_checked(
                &mut ext_arena,
                0x3000_1000,
                0x5100_0000,
                summary.image_start,
                summary.image_end,
            ),
            Err(MmuError::OverlapsUnexpectedMapping)
        );
        // Overlapping TX & RX slabs also rejected by `map_buddy_slabs_checked`.
        assert_eq!(
            map_buddy_slabs_checked(
                &mut arena,
                0x5000_0000,
                0x5000_1000,
                summary.image_start,
                summary.image_end,
            ),
            Err(MmuError::OverlapsUnexpectedMapping)
        );
    }

    // Negative 5b: Slab aliasing a peer core's PT frame rejected by `verify_buddy_pods_isolated_exec`!
    {
        let (arenas, mut cfg, shared_ro, sw, mmio, _) = build_buddy_cluster(2);
        cfg.slab_phys[1] = arenas[1].pml4_base;
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_buddy_pods_isolated_exec(
            &refs, &cfg, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 6: Extra non-buddy VMA alias of own TX slab rejected!
    {
        let (mut arenas, cfg, shared_ro, sw, mmio, _) = build_buddy_cluster(2);
        arenas[0]
            .map_page_4k(0x2_0000_0000, cfg.slab_phys[0], ro_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_buddy_pods_isolated_exec(
            &refs, &cfg, &shared_ro, &sw, &mmio
        ));
    }

    // Negative 7: Core 0 in a 3-core cluster mapping standalone core 2's dummy RX slab rejected!
    {
        let (mut arenas, cfg, shared_ro, sw, mmio, _) = build_buddy_cluster(3);
        arenas[0]
            .map_page_4k(0x2_0000_0000, cfg.standalone_rx_dummy_pa, ro_flags)
            .unwrap();
        let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
        assert!(!verify_buddy_pods_isolated_exec(
            &refs, &cfg, &shared_ro, &sw, &mmio
        ));
    }
}

#[test]
fn pod_vault_isolation_positive_and_negative_tests() {
    use crate::{
        MAX_POD_VAULT_UNMAPPED_RANGES, MMIO_ISR_BASE, MMIO_NOTIFY_BASE, PodVaultConfig, VmaRange,
        unmap_vma_range, verify_pod_vault_isolated_exec,
    };

    for num_cores in [2usize, 4] {
        let (mut arenas, cfg, shared_ro, sw, mmio, layout) = build_buddy_cluster(num_cores);
        // Pick safe private `.bss` pages strictly inside `sections[2]`, disjoint from guards/ARENA/mmap_buf.
        let vault_va = (layout.k_stack_usable_start + 10 * PAGE_SIZE) as u64;
        let fake_net_va = (layout.k_stack_usable_start + 20 * PAGE_SIZE) as u64;
        let mut nic_ranges = [VmaRange {
            start_va: 0,
            num_pages: 0,
        }; MAX_POD_VAULT_UNMAPPED_RANGES];
        nic_ranges[0] = VmaRange {
            start_va: MMIO_NOTIFY_BASE as u64,
            num_pages: 2,
        };
        nic_ranges[1] = VmaRange {
            start_va: MMIO_ISR_BASE as u64,
            num_pages: 1,
        };
        nic_ranges[2] = VmaRange {
            start_va: fake_net_va,
            num_pages: 2,
        };
        let pv = PodVaultConfig {
            vault_page_va: vault_va,
            nic_unmapped_ranges: nic_ranges,
            num_nic_ranges: 3,
        };

        // Before splitting, verifier MUST reject (Frontend still maps `vault_va`, Vault still maps NIC).
        {
            let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
            assert!(!verify_pod_vault_isolated_exec(
                &refs, &cfg, &pv, &shared_ro, &sw, &mmio
            ));
        }

        // Apply exact S2.5 pod-vault split:
        // - Even cores (Frontend 2p): unmap `vault_va`
        // - Odd cores (Vault 2p + 1): keep `vault_va` RW- | NX, unmap all `nic_ranges`
        for (c, arena) in arenas.iter_mut().enumerate() {
            if c % 2 == 0 {
                unmap_vma_range(arena, vault_va, 1).unwrap();
            } else {
                for r in nic_ranges.iter().take(pv.num_nic_ranges) {
                    unmap_vma_range(arena, r.start_va, r.num_pages).unwrap();
                }
            }
        }

        {
            let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
            assert!(
                verify_pod_vault_isolated_exec(&refs, &cfg, &pv, &shared_ro, &sw, &mmio),
                "expected pod-vault isolation to pass for {num_cores} cores"
            );
        }

        // Negative 1: Odd core count (1 core) rejected.
        {
            let refs = [arenas[0].as_ref()];
            assert!(!verify_pod_vault_isolated_exec(
                &refs, &cfg, &pv, &shared_ro, &sw, &mmio
            ));
        }

        // Negative 2: Frontend Core 0 remapping `vault_va` rejected.
        {
            let rw_flags = PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
            arenas[0]
                .map_page_4k(vault_va, 0x6400_0000, rw_flags)
                .unwrap();
            let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
            assert!(!verify_pod_vault_isolated_exec(
                &refs, &cfg, &pv, &shared_ro, &sw, &mmio
            ));
            unmap_vma_range(&mut arenas[0], vault_va, 1).unwrap();
        }

        // Negative 3: Vault Core 1 remapping `MMIO_NOTIFY_BASE` rejected.
        {
            let uc_rw =
                PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
            arenas[1]
                .map_page_4k(MMIO_NOTIFY_BASE as u64, mmio[1].start_phys, uc_rw)
                .unwrap();
            let refs: std::vec::Vec<&PageTableArena> = arenas.iter().map(|a| a.as_ref()).collect();
            assert!(!verify_pod_vault_isolated_exec(
                &refs, &cfg, &pv, &shared_ro, &sw, &mmio
            ));
        }
    }
}
