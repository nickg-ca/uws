//! Kernel-owned 4-level `x86_64` page tables (`W^X`, `EFER.NXE`, `CR0.WP`,
//! `CR4.SMEP`/`SMAP`, unmapped null page `0x0`, and 4 KiB stack guard pages).
//!
//! All 4-level page-table construction, `W^X` enforcement, guard-page unmapping,
//! non-aliasing, canonicality, `MAXPHYADDR` bounds, MMIO disjointness, and fixed
//! `MMIO_NOTIFY_BASE` mapping are delegated to the Verus-verified `#![no_std]`
//! `#![forbid(unsafe_code)]` crate [`uws_mmu`]. Only the minimal hardware register
//! transitions (`CPUID`, `RDMSR`/`WRMSR`, `CR0`/`CR3`/`CR4`, `invlpg`), volatile
//! PE32+ header parsing, and `.bss` static storage live here.

use core::arch::asm;
use core::ptr::{addr_of, addr_of_mut, read_volatile};

use uws_mmu::{
    KernelMemoryLayout, MAX_PE_SECTIONS, MAX_PHYS_BITS, MIN_PHYS_BITS, PAGE_SIZE, PT_POOL_PAGES,
    PageTableArena, PeSectionSpec, is_pe32_plus_header_page, parse_pe32_plus_headers,
};

pub const MAX_BOOT_MMIO_RANGES: usize = 16;

/// Boot-only MMU metadata recorded on Core 0 before `smp::bring_up_aps` (never touched
/// during `boot_phase` or `serve_loop`).
#[derive(Clone, Copy)]
pub struct BootMmuInfo {
    pub layout: KernelMemoryLayout,
    pub sections: [PeSectionSpec; MAX_PE_SECTIONS],
    pub num_sections: usize,
    pub image_start: usize,
    pub image_end: usize,
    pub max_phys_bits: u8,
    pub notify_pa0: u64,
    pub notify_pa1: u64,
    pub notify_uncacheable: bool,
    pub isr_pa: u64,
    pub isr_uncacheable: bool,
    pub boot_mmio_ranges: [(u64, usize); MAX_BOOT_MMIO_RANGES],
    pub num_boot_mmio: usize,
}

impl BootMmuInfo {
    const fn empty() -> Self {
        Self {
            layout: KernelMemoryLayout {
                image_base: 0,
                headers_len: 0,
                k_guard: 0,
                k_stack_usable_start: 0,
                k_stack_usable_pages: 0,
                k_home_page: 0,
                k_top_guard: 0,
                df_guard: 0,
                df_stack_usable_start: 0,
                df_stack_usable_pages: 0,
                code_anchor: 0,
                content_start: 0,
                content_len: 0,
            },
            sections: [PeSectionSpec {
                start: 0,
                len: 0,
                is_exec: false,
                is_write: false,
            }; MAX_PE_SECTIONS],
            num_sections: 0,
            image_start: 0,
            image_end: 0,
            max_phys_bits: MIN_PHYS_BITS,
            notify_pa0: 0,
            notify_pa1: 0,
            notify_uncacheable: false,
            isr_pa: 0,
            isr_uncacheable: false,
            boot_mmio_ranges: [(0, 0); MAX_BOOT_MMIO_RANGES],
            num_boot_mmio: 0,
        }
    }
}

use crate::println;

#[repr(C, align(4096))]
pub struct GuardedKernelStack {
    guard: [u8; PAGE_SIZE],
    stack: [u8; 128 * PAGE_SIZE], // 512 KiB
    home_page: [u8; PAGE_SIZE],   // 4 KiB RW- | NX Win64 caller home space above stack_top
    top_guard: [u8; PAGE_SIZE], // 4 KiB unmapped top guard page separating KERNEL_STACK from ARENA
}

const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(offset_of!(GuardedKernelStack, guard) == 0);
    assert!(offset_of!(GuardedKernelStack, stack) == PAGE_SIZE);
    assert!(offset_of!(GuardedKernelStack, home_page) == PAGE_SIZE + 128 * PAGE_SIZE);
    assert!(offset_of!(GuardedKernelStack, top_guard) == PAGE_SIZE + 129 * PAGE_SIZE);
    assert!(size_of::<GuardedKernelStack>() == PAGE_SIZE + 130 * PAGE_SIZE);
};

#[repr(C, align(4096))]
pub struct GuardedDfStack {
    guard: [u8; PAGE_SIZE],
    stack: [u8; 4 * PAGE_SIZE], // 16 KiB
}

static mut ARENA: PageTableArena = PageTableArena::empty();
static mut MMU_ACTIVE: bool = false;
static mut KERNEL_IMAGE_START: usize = 0;
static mut KERNEL_IMAGE_END: usize = 0;
static mut BOOT_MMU_INFO: BootMmuInfo = BootMmuInfo::empty();

pub(crate) static mut KERNEL_STACK: GuardedKernelStack = GuardedKernelStack {
    guard: [0; PAGE_SIZE],
    stack: [0; 128 * PAGE_SIZE],
    home_page: [0; PAGE_SIZE],
    top_guard: [0; PAGE_SIZE],
};

static mut DF_STACK: GuardedDfStack = GuardedDfStack {
    guard: [0; PAGE_SIZE],
    stack: [0; 4 * PAGE_SIZE],
};

/// Top of the 512 KiB kernel stack (16-byte / 4096-byte aligned).
/// Immediately followed by `home_page` (mapped `RW- | NX`) and `top_guard` (unmapped).
#[inline]
pub fn kernel_stack_top() -> usize {
    (addr_of!(KERNEL_STACK) as usize) + PAGE_SIZE + 128 * PAGE_SIZE
}

/// Top of the 16 KiB `#DF` (`IST1`) exception stack (16-byte / 4096-byte aligned).
#[inline]
pub fn df_stack_top() -> usize {
    (addr_of!(DF_STACK) as usize) + size_of::<GuardedDfStack>()
}

/// Execute `CPUID.(EAX=leaf, ECX=0)` while preserving `rbx`.
#[inline]
fn cpuid_leaf(leaf: u32) -> (u32, u32, u32, u32) {
    let eax_out: u32;
    let ebx_out: u32;
    let ecx_out: u32;
    let edx_out: u32;
    // SAFETY: caller checks max supported leaf before querying extended/sub leaves;
    // `rbx` is saved and restored in a temporary register.
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "cpuid",
            "mov {ebx_out:e}, ebx",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            inout("eax") leaf => eax_out,
            ebx_out = out(reg) ebx_out,
            inout("ecx") 0u32 => ecx_out,
            out("edx") edx_out,
            options(nomem, nostack, preserves_flags)
        );
    }
    (eax_out, ebx_out, ecx_out, edx_out)
}

/// Query CPU physical address width (`MAXPHYADDR`), clamped to `[36, 52]`.
fn query_max_phys_bits() -> u8 {
    let (max_ext, _, _, _) = cpuid_leaf(0x8000_0000);
    if max_ext < 0x8000_0008 {
        return MIN_PHYS_BITS;
    }
    let (eax, _, _, _) = cpuid_leaf(0x8000_0008);
    let bits = (eax & 0xff) as u8;
    bits.clamp(MIN_PHYS_BITS, MAX_PHYS_BITS)
}

/// Snapshot a 4 KiB page under UEFI's identity map via volatile byte reads.
///
/// # Safety
/// `page` must be page-aligned and readable for `PAGE_SIZE` bytes.
unsafe fn snapshot_header_page(page: usize, out: &mut [u8; PAGE_SIZE]) {
    let mut i = 0usize;
    while i < PAGE_SIZE {
        // SAFETY: caller guarantees `page..page + PAGE_SIZE` is mapped and readable.
        out[i] = unsafe { read_volatile((page + i) as *const u8) };
        i += 1;
    }
}

/// Locate the loaded PE32+ image base (`MZ` + `PE\0\0` + `0x020b`) by scanning
/// page-aligned downward from `code_addr` while UEFI's identity mapping is active,
/// returning `(image_base, header_page_snapshot)`.
fn locate_pe_image_base(code_addr: usize) -> (usize, [u8; PAGE_SIZE]) {
    let mut page = code_addr & !(PAGE_SIZE - 1);
    let mut hdr_buf = [0u8; PAGE_SIZE];
    for _ in 0..16_384 {
        if page == 0 {
            break;
        }
        // SAFETY: scanning backward within our own loaded PE image under UEFI's identity map.
        unsafe { snapshot_header_page(page, &mut hdr_buf) };
        if is_pe32_plus_header_page(&hdr_buf) {
            return (page, hdr_buf);
        }
        page -= PAGE_SIZE;
    }
    panic!("failed to locate loaded PE32+ image header");
}

fn enable_efer_nxe() {
    let (max_ext, _, _, _) = cpuid_leaf(0x8000_0000);
    assert!(
        max_ext >= 0x8000_0001,
        "CPUID extended feature leaf 0x80000001 absent"
    );
    let (_, _, _, edx_ext) = cpuid_leaf(0x8000_0001);
    assert!(
        (edx_ext & (1 << 20)) != 0,
        "CPU does not support NX bit (EFER.NXE required for W^X)"
    );

    const IA32_EFER: u32 = 0xc000_0080;
    const EFER_NXE: u32 = 1 << 11;
    let lo: u32;
    let hi: u32;
    // SAFETY: CPUID.(8000_0001H):EDX[20] confirmed NX support; `IA32_EFER` is architectural.
    unsafe {
        asm!(
            "rdmsr",
            in("ecx") IA32_EFER,
            out("eax") lo,
            out("edx") hi,
            options(nomem, nostack, preserves_flags)
        );
        asm!(
            "wrmsr",
            in("ecx") IA32_EFER,
            in("eax") lo | EFER_NXE,
            in("edx") hi,
            options(nomem, nostack, preserves_flags)
        );
    }
}

pub(crate) fn enable_cr0_wp_and_cr4_smep_smap() -> (bool, bool) {
    // Enable CR0.WP (bit 16) so ring-0 writes honor read-only PTEs (`W^X` + `.rdata`).
    let mut cr0: u64;
    // SAFETY: ring 0 post-ExitBootServices; setting `CR0.WP` enforces supervisor read-only pages.
    unsafe {
        asm!("mov {0}, cr0", out(reg) cr0, options(nomem, nostack, preserves_flags));
        cr0 |= 1 << 16;
        asm!("mov cr0, {0}", in(reg) cr0, options(nomem, nostack, preserves_flags));
    }

    let (max_leaf, _, _, _) = cpuid_leaf(0);
    if max_leaf < 7 {
        return (false, false);
    }

    let (_, ebx7, _, _) = cpuid_leaf(7);
    let has_smep = (ebx7 & (1 << 7)) != 0;
    let has_smap = (ebx7 & (1 << 20)) != 0;
    if has_smep || has_smap {
        let mut cr4: u64;
        // SAFETY: `uws_mmu::lemma_wf_implies_supervisor_only` guarantees every kernel page has
        // `User = 0`, so enabling SMEP (bit 20) and SMAP (bit 21) blocks any ring-0 access/exec
        // of user-marked pages without disturbing kernel mappings.
        unsafe {
            asm!("mov {0}, cr4", out(reg) cr4, options(nomem, nostack, preserves_flags));
            if has_smep {
                cr4 |= 1 << 20;
            }
            if has_smap {
                cr4 |= 1 << 21;
            }
            asm!("mov cr4, {0}", in(reg) cr4, options(nomem, nostack, preserves_flags));
        }
    }
    (has_smep, has_smap)
}

#[inline]
fn invlpg_range(page_start: usize, page_end: usize) {
    let mut addr = page_start;
    while addr < page_end {
        // SAFETY: caller updated the PTE covering `addr` in the active `CR3` hierarchy.
        unsafe {
            asm!("invlpg [{0}]", in(reg) addr, options(nostack, preserves_flags));
        }
        addr += PAGE_SIZE;
    }
}

/// Build and activate kernel-owned 4-level `W^X` page tables in `.bss` via [`uws_mmu`].
///
/// Must be called after `ExitBootServices`, after switching `RSP` onto `KERNEL_STACK`,
/// and after installing the kernel's GDT/TSS/IDT.
pub fn init_kernel_page_tables(code_anchor: usize, content_slice: &[u8]) {
    enable_efer_nxe();
    let max_phys_bits = query_max_phys_bits();
    let (image_base, hdr_page) = locate_pe_image_base(code_anchor);

    let (size_of_headers, sections, num_sections) = parse_pe32_plus_headers(&hdr_page, image_base)
        .expect("PE32+ header parse failed or SizeOfHeaders > 4096");

    let k_guard = addr_of!(KERNEL_STACK) as usize;
    let k_stack_top = kernel_stack_top();
    let df_guard = addr_of!(DF_STACK) as usize;
    let layout = KernelMemoryLayout {
        image_base,
        headers_len: size_of_headers,
        k_guard,
        k_stack_usable_start: k_guard + PAGE_SIZE,
        k_stack_usable_pages: 128,
        k_home_page: k_stack_top,
        k_top_guard: k_stack_top + PAGE_SIZE,
        df_guard,
        df_stack_usable_start: df_guard + PAGE_SIZE,
        df_stack_usable_pages: 4,
        code_anchor,
        content_start: if content_slice.is_empty() {
            0
        } else {
            content_slice.as_ptr() as usize
        },
        content_len: content_slice.len(),
    };

    // SAFETY: single-threaded boot initialization before activating CR3.
    let (summary, pml4_phys) = unsafe {
        let arena = &mut *addr_of_mut!(ARENA);
        let pml4_addr = addr_of!(arena.pml4) as u64;
        let pool_base = addr_of!(arena.pool) as u64;
        arena
            .init(pml4_addr, pool_base, max_phys_bits)
            .expect("MMU arena initialization failed");
        let summary = arena
            .build_kernel_page_tables(&layout, &sections[..num_sections])
            .expect("MMU kernel W^X page-table build failed");
        (summary, pml4_addr)
    };

    // SAFETY: verified `ARENA` identity-maps all active kernel code, rodata, data, bss,
    // stacks, `PML4`, and `PT_POOL` with strict `W^X` and supervisor-only flags.
    let mut cr4: u64;
    // SAFETY: ring 0 post-ExitBootServices; inspect `CR4.LA57` (bit 12) and clear `CR4.PGE`
    // (bit 7) before loading `CR3` so 4-level paging matches `spec_translate_4level` and any
    // global (`G=1`) TLB entries left by UEFI firmware are completely flushed.
    unsafe {
        asm!("mov {0}, cr4", out(reg) cr4, options(nomem, nostack, preserves_flags));
        assert!(
            (cr4 & (1 << 12)) == 0,
            "CR4.LA57 (5-level paging) is active; kernel requires 4-level paging"
        );
        if (cr4 & (1 << 7)) != 0 {
            cr4 &= !(1 << 7);
            asm!("mov cr4, {0}", in(reg) cr4, options(nomem, nostack, preserves_flags));
        }
        KERNEL_IMAGE_START = summary.image_start;
        KERNEL_IMAGE_END = summary.image_end;
        BOOT_MMU_INFO.layout = layout;
        BOOT_MMU_INFO.sections = sections;
        BOOT_MMU_INFO.num_sections = num_sections;
        BOOT_MMU_INFO.image_start = summary.image_start;
        BOOT_MMU_INFO.image_end = summary.image_end;
        BOOT_MMU_INFO.max_phys_bits = max_phys_bits;
        asm!("mov cr3, {0}", in(reg) pml4_phys, options(nostack, preserves_flags));
        MMU_ACTIVE = true;
    }

    let (smep, smap) = enable_cr0_wp_and_cr4_smep_smap();
    println!(
        "uws: W^X page tables active (base ",
        crate::serial::Hex(summary.image_start as u64),
        ": ",
        summary.rx_pages,
        " R-X, ",
        summary.ro_pages,
        " R--, ",
        summary.rw_pages,
        " RW- pages; pool ",
        summary.pool_used,
        "/",
        PT_POOL_PAGES,
        "; phys_bits=",
        max_phys_bits,
        "; 0x0 + 3 stack guards unmapped; WP=1 SMEP=",
        smep as u8,
        " SMAP=",
        smap as u8,
        ")"
    );
}

/// Identity-map a discovered PCI MMIO BAR window as uncacheable `RW-` (`PWT | PCD | NX`).
pub fn map_mmio(phys_addr: usize, len: usize) {
    if len == 0 {
        return;
    }
    // SAFETY: single-threaded kernel with interrupts disabled during page-table updates.
    unsafe {
        assert!(MMU_ACTIVE, "map_mmio called before MMU activation");
        let arena = &mut *addr_of_mut!(ARENA);
        let (ps, pe) = arena
            .map_mmio_checked(phys_addr, len, KERNEL_IMAGE_START, KERNEL_IMAGE_END)
            .expect("map_mmio rejected by verified MMU builder");
        if pe > ps {
            let pages = (pe - ps) / PAGE_SIZE;
            let n = BOOT_MMU_INFO.num_boot_mmio;
            if n < MAX_BOOT_MMIO_RANGES {
                BOOT_MMU_INFO.boot_mmio_ranges[n] = (ps as u64, pages);
                BOOT_MMU_INFO.num_boot_mmio = n + 1;
            }
        }
        invlpg_range(ps, pe);
    }
}

/// Map the active Virtio-net notify window (`phys_addr`, `len == 4096` or `8192`) at fixed
/// virtual address [`MMIO_NOTIFY_BASE`] (`0x1_6000_0000..0x1_6000_2000`, `8 KiB`) so
/// `LIVE_NIC.transport.notify_base` satisfies M2/M3's `PtrInRegion` invariant on both Modern
/// MMIO and Legacy I/O boots (`[H-1]`).
pub fn map_notify_page_fixed(phys_addr: usize, len: usize, uncacheable: bool) -> usize {
    let k_guard = addr_of!(KERNEL_STACK) as usize;
    let k_top_guard = kernel_stack_top() + PAGE_SIZE;
    let df_guard = addr_of!(DF_STACK) as usize;

    // SAFETY: single-threaded kernel with interrupts disabled during page-table updates.
    unsafe {
        assert!(
            MMU_ACTIVE,
            "map_notify_page_fixed called before MMU activation"
        );
        let arena = &mut *addr_of_mut!(ARENA);
        let vaddr = arena
            .map_notify_page_fixed_checked(
                phys_addr,
                len,
                uncacheable,
                KERNEL_IMAGE_START,
                KERNEL_IMAGE_END,
                k_guard,
                k_top_guard,
                df_guard,
            )
            .expect("map_notify_page_fixed rejected by verified MMU builder");
        invlpg_range(vaddr, vaddr + uws_mmu::MMIO_NOTIFY_LEN);
        assert!(
            arena.check_notify_page_mapped(vaddr),
            "fixed MMIO_NOTIFY_BASE verification failed after map"
        );
        BOOT_MMU_INFO.notify_pa0 = phys_addr as u64;
        BOOT_MMU_INFO.notify_pa1 = if len == uws_mmu::MMIO_NOTIFY_LEN {
            (phys_addr + PAGE_SIZE) as u64
        } else {
            phys_addr as u64
        };
        BOOT_MMU_INFO.notify_uncacheable = uncacheable;
        vaddr
    }
}

/// Runtime pre-`serve_loop` assertion that `notify_base` equals [`MMIO_NOTIFY_BASE`]
/// (`0x1_6000_0000`) and both 4 KiB pages are mapped `RW- | NX` across all 4 levels (`[H-1]`).
pub fn assert_notify_page_mapped(notify_base: usize) {
    // SAFETY: read-only walk of active kernel page tables in `.bss`.
    unsafe {
        assert!(
            MMU_ACTIVE,
            "assert_notify_page_mapped called before MMU activation"
        );
        let arena = &*addr_of!(ARENA);
        assert!(
            arena.check_notify_page_mapped(notify_base),
            "fixed MMIO_NOTIFY_BASE window must be mapped RW- | NX across all 4 levels"
        );
    }
}

/// Map the active 4 KiB Virtio-net ISR status page (`phys_addr`, `len == 4096`) at fixed virtual
/// address [`MMIO_ISR_BASE`] (`0x1_6000_2000`) as read-only, non-executable, supervisor-only
/// (uncacheable `PWT | PCD` on Modern MMIO; normal `RW`-free `.rdata` dummy on Legacy I/O).
pub fn map_isr_page_fixed(phys_addr: usize, len: usize, uncacheable: bool) -> usize {
    let k_guard = addr_of!(KERNEL_STACK) as usize;
    let k_top_guard = kernel_stack_top() + PAGE_SIZE;
    let df_guard = addr_of!(DF_STACK) as usize;

    // SAFETY: single-threaded kernel with interrupts disabled during page-table updates.
    unsafe {
        assert!(
            MMU_ACTIVE,
            "map_isr_page_fixed called before MMU activation"
        );
        let arena = &mut *addr_of_mut!(ARENA);
        let vaddr = arena
            .map_isr_page_fixed_checked(
                phys_addr,
                len,
                uncacheable,
                KERNEL_IMAGE_START,
                KERNEL_IMAGE_END,
                k_guard,
                k_top_guard,
                df_guard,
            )
            .expect("map_isr_page_fixed rejected by verified MMU builder");
        invlpg_range(vaddr, vaddr + PAGE_SIZE);
        assert!(
            arena.check_isr_page_mapped(vaddr),
            "fixed MMIO_ISR_BASE verification failed after map"
        );
        BOOT_MMU_INFO.isr_pa = phys_addr as u64;
        BOOT_MMU_INFO.isr_uncacheable = uncacheable;
        vaddr
    }
}

/// Runtime pre-`serve_loop` assertion that `isr_base` equals [`MMIO_ISR_BASE`]
/// (`0x1_6000_2000`) and is mapped `R-- | NX` across all 4 levels in the active page tables.
pub fn assert_isr_page_mapped(isr_base: usize) {
    // SAFETY: read-only walk of active kernel page tables in `.bss`.
    unsafe {
        assert!(
            MMU_ACTIVE,
            "assert_isr_page_mapped called before MMU activation"
        );
        let arena = &*addr_of!(ARENA);
        assert!(
            arena.check_isr_page_mapped(isr_base),
            "fixed MMIO_ISR_BASE page must be mapped R-- | NX across all 4 levels"
        );
    }
}

/// Map a single fixed-VMA 4 KiB page (`MMIO_LAPIC_BASE`, `BOOT_SEED_BASE`,
/// `CORE0_CTRL_READ_BASE`, or `CORE0_CTRL_WRITE_BASE`) via the verified MMU builder.
pub fn map_fixed_vma_page(vaddr: usize, phys_addr: u64, writable: bool, uncacheable: bool) -> bool {
    let k_guard = addr_of!(KERNEL_STACK) as usize;
    let k_top_guard = kernel_stack_top() + PAGE_SIZE;
    let df_guard = addr_of!(DF_STACK) as usize;

    // SAFETY: single-threaded boot initialization with interrupts disabled.
    unsafe {
        if !MMU_ACTIVE {
            return false;
        }
        let arena = &mut *addr_of_mut!(ARENA);
        if arena
            .map_fixed_vma_page_checked(
                vaddr,
                phys_addr as usize,
                writable,
                uncacheable,
                KERNEL_IMAGE_START,
                KERNEL_IMAGE_END,
                k_guard,
                k_top_guard,
                df_guard,
            )
            .is_err()
        {
            return false;
        }
        invlpg_range(vaddr, vaddr + PAGE_SIZE);
        true
    }
}

/// Return a snapshot of Core 0's boot-only MMU layout & section metadata.
pub fn boot_mmu_info() -> BootMmuInfo {
    // SAFETY: called strictly on single-threaded Core 0 post-`init_kernel_page_tables`.
    unsafe { BOOT_MMU_INFO }
}

/// Return the 4 KiB-aligned VMA of Core 0's `ARENA` static and its page count.
#[inline]
pub fn arena_vma_and_pages() -> (u64, usize) {
    let va = addr_of!(ARENA) as u64;
    let pages = core::mem::size_of::<PageTableArena>() / PAGE_SIZE;
    (va, pages)
}

/// Return a shared reference to Core 0's `ARENA` (used after locking `ARENA` `R--` for
/// `verify_smp_arenas_isolated_exec`).
///
/// # Safety
/// Must be called on Core 0 only after `ARENA` is initialized and no `&mut ARENA` exists.
pub unsafe fn arena_ref() -> &'static PageTableArena {
    // SAFETY: caller ensures `ARENA` is initialized and unaliased.
    unsafe { &*addr_of!(ARENA) }
}

/// Map `num_pages` contiguous physical frames starting at `phys_base` into Core 0's `CR3[0]`
/// at `vaddr_base` with `flags` (`RW- | NX` or `R-- | NX`), flushing TLB for each page.
pub fn map_scratch_range(
    vaddr_base: u64,
    phys_base: u64,
    num_pages: usize,
    writable: bool,
) -> bool {
    let flags = if writable {
        uws_mmu::PTE_PRESENT
            | uws_mmu::PTE_WRITABLE
            | uws_mmu::PTE_ACCESSED
            | uws_mmu::PTE_DIRTY
            | uws_mmu::PTE_NX
    } else {
        uws_mmu::PTE_PRESENT | uws_mmu::PTE_ACCESSED | uws_mmu::PTE_NX
    };
    // SAFETY: single-threaded Core 0 boot before `ARENA` is locked read-only.
    unsafe {
        if !MMU_ACTIVE {
            return false;
        }
        let arena = &mut *addr_of_mut!(ARENA);
        for p in 0..num_pages {
            let va = vaddr_base + (p as u64) * (PAGE_SIZE as u64);
            let pa = phys_base + (p as u64) * (PAGE_SIZE as u64);
            if arena.map_page_4k(va, pa, flags).is_err() {
                return false;
            }
            invlpg_range(va as usize, (va as usize) + PAGE_SIZE);
        }
        true
    }
}

/// Unmap `num_pages` contiguous 4 KiB pages starting at `vaddr_base` from Core 0's `CR3[0]`
/// and flush their TLB entries via `invlpg`.
#[cfg(feature = "pod-vault")]
pub fn unmap_vma_range_and_flush(vaddr_base: u64, num_pages: usize) -> bool {
    unmap_scratch_range(vaddr_base, num_pages)
}

/// Unmap `num_pages` contiguous 4 KiB pages starting at `vaddr_base` from Core 0's `CR3[0]`.
pub fn unmap_scratch_range(vaddr_base: u64, num_pages: usize) -> bool {
    // SAFETY: single-threaded Core 0 boot before `ARENA` is locked read-only.
    unsafe {
        if !MMU_ACTIVE {
            return false;
        }
        let arena = &mut *addr_of_mut!(ARENA);
        if uws_mmu::unmap_vma_range(arena, vaddr_base, num_pages).is_err() {
            return false;
        }
        invlpg_range(
            vaddr_base as usize,
            (vaddr_base as usize) + num_pages * PAGE_SIZE,
        );
        true
    }
}

/// Unmap all boot-only identity-mapped PCI MMIO windows (`common_cfg`, `device_cfg`,
/// `msix_table`, `ctrlq_notify_page`) from Core 0's `CR3[0]` before `ARENA` lock-down.
pub fn unmap_boot_mmio_ranges() -> bool {
    // SAFETY: single-threaded Core 0 boot before `ARENA` is locked read-only.
    unsafe {
        if !MMU_ACTIVE {
            return false;
        }
        let arena = &mut *addr_of_mut!(ARENA);
        let n = BOOT_MMU_INFO.num_boot_mmio;
        for i in 0..n {
            let (base, pages) = BOOT_MMU_INFO.boot_mmio_ranges[i];
            if pages == 0 {
                continue;
            }
            if uws_mmu::unmap_vma_range(arena, base, pages).is_err() {
                return false;
            }
            invlpg_range(base as usize, (base as usize) + pages * PAGE_SIZE);
        }
        true
    }
}

/// Lock Core 0's entire `ARENA` (`pml4` + `PT_POOL_PAGES` + metadata) strictly `R-- | NX`
/// via Verus-verified `uws_mmu::lock_vma_range_ro` (`(I-2)` global page-table self-immutability),
/// then reload `CR3` so the hardware TLB immediately enforces read-only protection.
pub fn lock_arena_ro_and_flush() -> bool {
    let (va, pages) = arena_vma_and_pages();
    // SAFETY: single-threaded Core 0 lock-down right before `verify_smp_arenas_isolated_exec`.
    unsafe {
        if !MMU_ACTIVE {
            return false;
        }
        let arena = &mut *addr_of_mut!(ARENA);
        if uws_mmu::lock_vma_range_ro(arena, va, pages).is_err() {
            return false;
        }
        crate::arch::reload_cr3();
        true
    }
}

/// Lock an already-mapped 4 KiB page at `vaddr` to strictly read-only, non-executable (`R-- | NX`).
pub fn lock_fixed_vma_page_ro(vaddr: usize) -> bool {
    // SAFETY: single-threaded boot initialization with interrupts disabled.
    unsafe {
        if !MMU_ACTIVE {
            return false;
        }
        let arena = &mut *addr_of_mut!(ARENA);
        if uws_mmu::lock_vma_range_ro(arena, vaddr as u64, 1).is_err() {
            return false;
        }
        invlpg_range(vaddr, vaddr + PAGE_SIZE);
        true
    }
}

/// Map Core 0's fixed-VMA Stage 2 Buddy TX (`RW- | NX`, 70 pages at `BUDDY_TX_PUB_VMA`) and
/// RX (`R-- | NX`, 70 pages at `BUDDY_RX_PUB_VMA`) slabs via Verus-verified
/// `uws_mmu::map_buddy_slabs_checked`, flushing TLB entries for both slabs.
pub fn map_core0_buddy_slabs(tx_slab_pa: u64, rx_slab_pa: u64) -> bool {
    // SAFETY: single-threaded Core 0 boot before `ARENA` is locked read-only.
    unsafe {
        if !MMU_ACTIVE {
            return false;
        }
        let arena = &mut *addr_of_mut!(ARENA);
        if uws_mmu::map_buddy_slabs_checked(
            arena,
            tx_slab_pa,
            rx_slab_pa,
            KERNEL_IMAGE_START,
            KERNEL_IMAGE_END,
        )
        .is_err()
        {
            return false;
        }
        invlpg_range(
            uws_mmu::BUDDY_TX_PUB_VMA,
            uws_mmu::BUDDY_TX_PUB_VMA + uws_mmu::BUDDY_SLAB_BYTES,
        );
        invlpg_range(
            uws_mmu::BUDDY_RX_PUB_VMA,
            uws_mmu::BUDDY_RX_PUB_VMA + uws_mmu::BUDDY_SLAB_BYTES,
        );
        crate::serve::set_buddy_slabs_active(true);
        true
    }
}
