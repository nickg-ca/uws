//! Post-`boot_phase` SMP bring-up, same-VMA `CR3[c]` cloning, 16 -> 32 -> 64-bit SIPI
//! trampoline, `ARENA` read-only lock-down, and runtime Verus-verified cross-core isolation
//! check (`uws_mmu::verify_smp_arenas_isolated_exec`).
//!
//! Runs strictly on Core 0 between `serve::boot_phase` and `uws_enter_serve_loop -> serve_loop`
//! (never reachable from `boot_phase` or `serve_loop`).

use core::mem::{offset_of, size_of};
use core::ptr::{
    addr_of, addr_of_mut, copy_nonoverlapping, read_unaligned, read_volatile, write_bytes,
    write_volatile,
};
use core::sync::atomic::{Ordering, fence};

use uws_mmu::{
    AP_ARENA_AUDIT_BASE, ApFixedMappings, ApRemapEntry, BOOT_SCRATCH_BASE, BOOT_SEED_BASE,
    BUDDY_SLAB_PAGES, BuddyPodConfig, CORE0_CTRL_READ_BASE, CORE0_CTRL_WRITE_BASE, MAX_PE_SECTIONS,
    MAX_SMP_CORES, MMIO_NOTIFY_BASE, PAGE_SIZE, PTE_ACCESSED, PTE_DIRTY, PTE_NX, PTE_PCD,
    PTE_PRESENT, PTE_PWT, PTE_WRITABLE, PageTableArena, PhysRange, SingleWriterRange,
    build_ap_page_tables,
};
#[cfg(feature = "pod-vault")]
use uws_mmu::{
    MAX_POD_VAULT_UNMAPPED_RANGES, MMIO_ISR_BASE, PodVaultConfig, VmaRange, unmap_vma_range,
    verify_pod_vault_isolated_exec,
};
#[cfg(not(feature = "pod-vault"))]
use uws_mmu::{verify_buddy_pods_isolated_exec, verify_smp_arenas_isolated_exec};
use uws_net::{VIRTIO_QUEUE_MEM_BYTES, VIRTIO_RX_POOL_BYTES, VIRTIO_TX_POOL_BYTES};

use crate::acpi::{BootSeedPage, Core0CtrlPage, PreEbsAcpiInfo};
use crate::arch;
use crate::mmu;
use crate::println;
use crate::serial;
use crate::uefi;
use crate::virtio_net::VirtioNet;

const MAX_EXTENTS: usize = 128;
const MAX_AP_REMAPS: usize = 4096;
const ARENA_PAGES: usize = size_of::<PageTableArena>() / PAGE_SIZE;

const _: () = {
    assert!(size_of::<PageTableArena>().is_multiple_of(PAGE_SIZE));
    assert!(ARENA_PAGES <= 130);
    assert!(offset_of!(PageTableArena, pml4).is_multiple_of(PAGE_SIZE));
    assert!(offset_of!(PageTableArena, pool).is_multiple_of(PAGE_SIZE));
    assert!(VIRTIO_QUEUE_MEM_BYTES.is_multiple_of(PAGE_SIZE));
    assert!(VIRTIO_RX_POOL_BYTES.is_multiple_of(PAGE_SIZE));
    assert!(VIRTIO_TX_POOL_BYTES.is_multiple_of(PAGE_SIZE));
};

#[derive(Clone, Copy)]
struct PhysExtent {
    start: u64,
    end: u64,
}

/// Physical frame allocator carved strictly from persisted UEFI `EFI_CONVENTIONAL_MEMORY`
/// (type 7) descriptors in `MMAP_BUF`, excluding reserved boot/image ranges.
struct BootFrameAlloc {
    extents: [PhysExtent; MAX_EXTENTS],
    len: usize,
}

impl BootFrameAlloc {
    fn from_uefi_mmap(
        mmap: &[u8],
        desc_size: usize,
        max_phys_bits: u8,
        excludes: &[(u64, u64)],
    ) -> Self {
        let mut alloc = Self {
            extents: [PhysExtent { start: 0, end: 0 }; MAX_EXTENTS],
            len: 0,
        };
        if desc_size < size_of::<uefi::MemoryDescriptor>() {
            return alloc;
        }
        let max_phys_addr: u64 = 1u64 << (max_phys_bits as u64);
        for chunk in mmap.chunks_exact(desc_size) {
            // SAFETY: `desc_size >= size_of::<MemoryDescriptor>()` checked above.
            let d = unsafe { read_unaligned(chunk.as_ptr().cast::<uefi::MemoryDescriptor>()) };
            if d.ty != uefi::CONVENTIONAL_MEMORY || d.number_of_pages == 0 {
                continue;
            }
            let start = d.physical_start;
            if (start & 0xfff) != 0 || start >= max_phys_addr {
                continue;
            }
            let Some(bytes) = d.number_of_pages.checked_mul(PAGE_SIZE as u64) else {
                continue;
            };
            let end = start.saturating_add(bytes).min(max_phys_addr);
            if end <= start {
                continue;
            }
            alloc.push_extent(start, end);
        }

        // Always exclude null page `0x0..0x1000` plus all caller-specified reserved spans.
        alloc.exclude_range(0, PAGE_SIZE as u64);
        for &(ex_s, ex_e) in excludes {
            if ex_e > ex_s {
                let s = ex_s & !0xfffu64;
                let e = ex_e.saturating_add(0xfff) & !0xfffu64;
                alloc.exclude_range(s, e);
            }
        }
        alloc
    }

    fn push_extent(&mut self, start: u64, end: u64) {
        if end > start && self.len < MAX_EXTENTS {
            self.extents[self.len] = PhysExtent { start, end };
            self.len += 1;
        }
    }

    fn exclude_range(&mut self, ex_start: u64, ex_end: u64) {
        if ex_end <= ex_start {
            return;
        }
        let mut i = 0usize;
        while i < self.len {
            let ext = self.extents[i];
            if ex_end <= ext.start || ex_start >= ext.end {
                i += 1;
                continue;
            }
            if ex_start <= ext.start && ex_end >= ext.end {
                // Entire extent covered; remove by swap-remove.
                self.len -= 1;
                self.extents[i] = self.extents[self.len];
                continue;
            }
            if ex_start <= ext.start {
                self.extents[i].start = ex_end;
                i += 1;
            } else if ex_end >= ext.end {
                self.extents[i].end = ex_start;
                i += 1;
            } else {
                // Split extent into `[ext.start, ex_start)` and `[ex_end, ext.end)`.
                self.extents[i].end = ex_start;
                self.push_extent(ex_end, ext.end);
                i += 1;
            }
        }
    }

    /// Carve one 4 KiB low `< 1 MiB` trampoline frame strictly inside `[0x8000, 0x9F000]`.
    fn alloc_low_trampoline_frame(&mut self) -> Option<u64> {
        const LO: u64 = 0x8000;
        const HI: u64 = 0x9_f000;
        for i in 0..self.len {
            let ext = self.extents[i];
            let cand_start = ext.start.max(LO);
            let cand_end = ext.end.min(HI);
            if cand_end >= cand_start.saturating_add(PAGE_SIZE as u64) {
                let pa = cand_start;
                self.exclude_range(pa, pa + (PAGE_SIZE as u64));
                return Some(pa);
            }
        }
        None
    }

    /// Remove all remaining `[0, 1 MiB)` frames so no AP private RAM/DMA/PT ever resides `< 1 MiB`.
    fn exclude_below_1mib(&mut self) {
        self.exclude_range(0, 0x10_0000);
    }

    /// Count total available 4 KiB pages strictly inside `[1 MiB, 4 GiB)`.
    fn free_pages_below_4g(&self) -> usize {
        const FOUR_G: u64 = 0x1_0000_0000;
        let mut total = 0usize;
        for i in 0..self.len {
            let ext = self.extents[i];
            if ext.start >= FOUR_G {
                continue;
            }
            let hi = ext.end.min(FOUR_G);
            if hi > ext.start {
                total = total.saturating_add(((hi - ext.start) / (PAGE_SIZE as u64)) as usize);
            }
        }
        total
    }

    /// Allocate `pages` contiguous 4 KiB frames strictly inside `[1 MiB, 4 GiB)`.
    fn alloc_contiguous_below_4g(&mut self, pages: usize) -> Option<u64> {
        const FOUR_G: u64 = 0x1_0000_0000;
        if pages == 0 {
            return None;
        }
        let bytes = (pages as u64).checked_mul(PAGE_SIZE as u64)?;
        for i in 0..self.len {
            let ext = self.extents[i];
            if ext.start < 0x10_0000 || ext.start >= FOUR_G {
                continue;
            }
            let hi = ext.end.min(FOUR_G);
            if hi >= ext.start.saturating_add(bytes) {
                let pa = ext.start;
                let new_start = pa + bytes;
                if new_start >= ext.end {
                    self.len -= 1;
                    self.extents[i] = self.extents[self.len];
                } else {
                    self.extents[i].start = new_start;
                }
                return Some(pa);
            }
        }
        None
    }
}

/// Write bytes into a single physical 4 KiB frame via temporary `BOOT_SCRATCH_BASE` (`RW- | NX`).
fn zero_phys_pages_via_scratch(phys_base: u64, num_pages: usize) -> bool {
    let mut p = 0usize;
    while p < num_pages {
        let chunk = (num_pages - p).min(ARENA_PAGES);
        let pa = phys_base + (p as u64) * (PAGE_SIZE as u64);
        if !mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, pa, chunk, true) {
            return false;
        }
        // SAFETY: `BOOT_SCRATCH_BASE..+chunk*4096` is freshly mapped `RW- | NX` to private `pa`.
        unsafe {
            write_bytes(BOOT_SCRATCH_BASE as *mut u8, 0, chunk * PAGE_SIZE);
        }
        if !mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, chunk) {
            return false;
        }
        p += chunk;
    }
    true
}

/// Copy 4096 bytes from Core 0's live `src_va` into physical frame `dst_pa` via `BOOT_SCRATCH_BASE`.
fn copy_page_to_phys_via_scratch(src_va: u64, dst_pa: u64) -> bool {
    if !mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, dst_pa, 1, true) {
        return false;
    }
    // SAFETY: `src_va` is a mapped readable 4 KiB page in Core 0's `.data`/`.bss`;
    // `BOOT_SCRATCH_BASE` is freshly mapped `RW- | NX` to AP's private `dst_pa`.
    unsafe {
        copy_nonoverlapping(src_va as *const u8, BOOT_SCRATCH_BASE as *mut u8, PAGE_SIZE);
    }
    mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, 1)
}

/// Lookup the physical frame mapped for `page_va` in `remaps`.
fn find_remap_phys(remaps: &[ApRemapEntry], page_va: u64) -> Option<u64> {
    for r in remaps {
        if r.vaddr == page_va {
            return Some(r.phys);
        }
    }
    None
}

/// Patch an arbitrary byte slice at virtual address `dst_vma` inside an AP's private physical
/// frames (handling straddling across 4 KiB page boundaries cleanly).
fn write_ap_vma_bytes(remaps: &[ApRemapEntry], dst_vma: u64, data: &[u8]) -> bool {
    let mut done = 0usize;
    while done < data.len() {
        let cur_va = dst_vma + (done as u64);
        let page_va = cur_va & !0xfffu64;
        let page_off = (cur_va & 0xfffu64) as usize;
        let chunk = (PAGE_SIZE - page_off).min(data.len() - done);
        let Some(pa) = find_remap_phys(remaps, page_va) else {
            return false;
        };
        if !mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, pa, 1, true) {
            return false;
        }
        // SAFETY: `BOOT_SCRATCH_BASE + page_off..+chunk` lies strictly inside the mapped 4 KiB page.
        unsafe {
            copy_nonoverlapping(
                data.as_ptr().add(done),
                (BOOT_SCRATCH_BASE + page_off) as *mut u8,
                chunk,
            );
        }
        if !mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, 1) {
            return false;
        }
        done += chunk;
    }
    true
}

/// Zero `len` bytes starting at `dst_vma` inside an AP's private physical frames.
fn zero_ap_vma_bytes(remaps: &[ApRemapEntry], dst_vma: u64, len: usize) -> bool {
    let mut done = 0usize;
    while done < len {
        let cur_va = dst_vma + (done as u64);
        let page_va = cur_va & !0xfffu64;
        let page_off = (cur_va & 0xfffu64) as usize;
        let chunk = (PAGE_SIZE - page_off).min(len - done);
        let Some(pa) = find_remap_phys(remaps, page_va) else {
            return false;
        };
        if !mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, pa, 1, true) {
            return false;
        }
        // SAFETY: `BOOT_SCRATCH_BASE + page_off..+chunk` lies strictly inside the mapped 4 KiB page.
        unsafe {
            write_bytes((BOOT_SCRATCH_BASE + page_off) as *mut u8, 0, chunk);
        }
        if !mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, 1) {
            return false;
        }
        done += chunk;
    }
    true
}

/// Populate the 16 -> 32 -> 64-bit SIPI trampoline code, GDT, and static mailbox fields
/// into `trampoline_pa` (`0x8000 <= trampoline_pa <= 0x9E000`).
fn write_sipi_trampoline(
    trampoline_pa: u64,
    cr4_val: u32,
    ap_stack_top: u64,
    ap_rust_init_addr: u64,
) -> bool {
    let p = trampoline_pa as u32;
    let mut page = [0u8; PAGE_SIZE];

    // --- 0x000: 16-bit Real Mode (CS = p >> 4, IP = 0) ---
    let mut o = 0x000usize;
    let rm: &[u8] = &[
        0xfa, // cli
        0xfc, // cld
        0x8c, 0xc8, // mov ax, cs
        0x8e, 0xd8, // mov ds, ax
        0x66, 0x0f, 0x01, 0x16, 0x00, 0x01, // lgdtl [0x0100] (full 32-bit GDTR base)
        0x0f, 0x20, 0xc0, // mov eax, cr0
        0x0c, 0x01, // or al, 1 (CR0.PE)
        0x0f, 0x22, 0xc0, // mov cr0, eax
        0x66, 0xea, // far jmp ptr16:32 -> 0x0008:(p + 0x0040)
    ];
    page[o..o + rm.len()].copy_from_slice(rm);
    o += rm.len();
    page[o..o + 4].copy_from_slice(&(p + 0x0040).to_le_bytes());
    o += 4;
    page[o..o + 2].copy_from_slice(&0x0008u16.to_le_bytes());

    // --- 0x040: 32-bit Protected Mode (CS = 0x08, flat base = 0) ---
    o = 0x040;
    let pm0: &[u8] = &[
        0xb8, 0x10, 0x00, 0x00, 0x00, // mov eax, 0x10
        0x8e, 0xd8, // mov ds, ax
        0x8e, 0xc0, // mov es, ax
        0x8e, 0xd0, // mov ss, ax
        0xa1, // mov eax, [p + 0x0140] (cr4_val)
    ];
    page[o..o + pm0.len()].copy_from_slice(pm0);
    o += pm0.len();
    page[o..o + 4].copy_from_slice(&(p + 0x0140).to_le_bytes());
    o += 4;
    let pm1: &[u8] = &[
        0x0f, 0x22, 0xe0, // mov cr4, eax
        0xa1, // mov eax, [p + 0x0144] (ap_pml4_pa)
    ];
    page[o..o + pm1.len()].copy_from_slice(pm1);
    o += pm1.len();
    page[o..o + 4].copy_from_slice(&(p + 0x0144).to_le_bytes());
    o += 4;
    let pm2: &[u8] = &[
        0x0f, 0x22, 0xd8, // mov cr3, eax
        // Enable IA32_EFER.LME | NXE (0x900) strictly BEFORE setting CR0.PG!
        0xb9, 0x80, 0x00, 0x00, 0xc0, // mov ecx, 0xC0000080 (IA32_EFER)
        0x0f, 0x32, // rdmsr
        0x0d, 0x00, 0x09, 0x00, 0x00, // or eax, 0x00000900 (LME | NXE)
        0x0f, 0x30, // wrmsr
        0x0f, 0x20, 0xc0, // mov eax, cr0
        0x25, 0xf3, 0xff, 0xff, 0x9f, // and eax, ~0x6000000C (clear CD, NW, EM, TS)
        0x0d, 0x23, 0x00, 0x01, 0x80, // or eax, 0x80010023 (PG | WP | NE | MP | PE)
        0x0f, 0x22, 0xc0, // mov cr0, eax
        0xea, // far jmp 0x0018:(p + 0x00A0)
    ];
    page[o..o + pm2.len()].copy_from_slice(pm2);
    o += pm2.len();
    page[o..o + 4].copy_from_slice(&(p + 0x00a0).to_le_bytes());
    o += 4;
    page[o..o + 2].copy_from_slice(&0x0018u16.to_le_bytes());

    // --- 0x0A0: 64-bit Long Mode (CS = 0x18, CR3 = ap_pml4_pa) ---
    o = 0x0a0;
    let lm0: &[u8] = &[
        0xb8, 0x10, 0x00, 0x00, 0x00, // mov eax, 0x10
        0x8e, 0xd8, // mov ds, ax
        0x8e, 0xc0, // mov es, ax
        0x8e, 0xd0, // mov ss, ax
        0x31, 0xc0, // xor eax, eax
        0x8e, 0xe0, // mov fs, ax
        0x8e, 0xe8, // mov gs, ax
        0xbe, // mov esi, p (zero-extends to rsi)
    ];
    page[o..o + lm0.len()].copy_from_slice(lm0);
    o += lm0.len();
    page[o..o + 4].copy_from_slice(&p.to_le_bytes());
    o += 4;
    let lm1: &[u8] = &[
        0x48, 0x8b, 0xa6, 0x48, 0x01, 0x00, 0x00, // mov rsp, [rsi + 0x148] (ap_stack_top)
        0x48, 0x8b, 0xbe, 0x50, 0x01, 0x00, 0x00, // mov rdi, [rsi + 0x150] (core_id)
        0x48, 0x8b, 0x86, 0x58, 0x01, 0x00, 0x00, // mov rax, [rsi + 0x158] (ap_rust_init)
        0x31, 0xed, // xor ebp, ebp
        0xff, 0xd0, // call rax (sysv64: rsp % 16 == 8)
        0x0f, 0x0b, // ud2
    ];
    page[o..o + lm1.len()].copy_from_slice(lm1);

    // --- 0x100: Read-only GDTR + GDT (4 descriptors) ---
    page[0x100..0x102].copy_from_slice(&31u16.to_le_bytes());
    page[0x102..0x106].copy_from_slice(&(p + 0x0110).to_le_bytes());
    // Pre-set Accessed=1 (`0x9b` / `0x93`) on every non-null descriptor! `trampoline_pa` is
    // mapped strictly `R-X` (`PTE_WRITABLE == 0`) for `W^X` with `CR0.WP == 1` enabled right
    // before `far jmp 0x0018:(p + 0x00A0)`; on real Intel/AMD silicon, loading a descriptor
    // with `Accessed == 0` performs a supervisor write to set `Accessed = 1`, which raises `#PF`
    // against `PTE.W == 0` + `CR0.WP == 1` before `IDT` is loaded.
    let gdt: [u64; 4] = [
        0x0000_0000_0000_0000, // 0x00: null
        0x00cf_9b00_0000_ffff, // 0x08: 32-bit flat ring-0 code (Accessed=1)
        0x00cf_9300_0000_ffff, // 0x10: flat ring-0 data/stack (Accessed=1)
        0x00af_9b00_0000_ffff, // 0x18: 64-bit ring-0 code (Accessed=1)
    ];
    for (idx, desc) in gdt.iter().enumerate() {
        let off = 0x110 + idx * 8;
        page[off..off + 8].copy_from_slice(&desc.to_le_bytes());
    }

    // --- 0x140: Mailbox ---
    page[0x140..0x144].copy_from_slice(&cr4_val.to_le_bytes());
    page[0x144..0x148].copy_from_slice(&0u32.to_le_bytes()); // ap_pml4_pa patched per-AP
    page[0x148..0x150].copy_from_slice(&ap_stack_top.to_le_bytes());
    page[0x150..0x158].copy_from_slice(&0u64.to_le_bytes()); // core_id patched per-AP
    page[0x158..0x160].copy_from_slice(&ap_rust_init_addr.to_le_bytes());

    if !mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, trampoline_pa, 1, true) {
        return false;
    }
    // SAFETY: `BOOT_SCRATCH_BASE` is freshly mapped `RW- | NX` to `trampoline_pa`.
    unsafe {
        copy_nonoverlapping(page.as_ptr(), BOOT_SCRATCH_BASE as *mut u8, PAGE_SIZE);
    }
    fence(Ordering::SeqCst);
    mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, 1)
}

/// Update per-AP `ap_pml4_pa` and `core_id` in the SIPI trampoline mailbox before sending SIPI.
fn patch_trampoline_mailbox(trampoline_pa: u64, ap_pml4_pa: u32, core_id: u64) -> bool {
    if !mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, trampoline_pa, 1, true) {
        return false;
    }
    // SAFETY: `BOOT_SCRATCH_BASE` is mapped `RW- | NX` to `trampoline_pa`.
    unsafe {
        write_volatile((BOOT_SCRATCH_BASE + 0x144) as *mut u32, ap_pml4_pa);
        write_volatile((BOOT_SCRATCH_BASE + 0x150) as *mut u64, core_id);
    }
    fence(Ordering::SeqCst);
    mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, 1)
}

/// Poll `ap_boot_ack` inside AP `c`'s private `ap_dummy_ctrl_write_pa` via `BOOT_SCRATCH_BASE`.
fn read_ap_boot_ack(ap_dummy_ctrl_write_pa: u64) -> u64 {
    if !mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, ap_dummy_ctrl_write_pa, 1, false) {
        return 0;
    }
    // SAFETY: `BOOT_SCRATCH_BASE` is mapped `R-- | NX` to AP `c`'s `Core0CtrlPage` dummy page.
    let val = unsafe {
        let p = &*(BOOT_SCRATCH_BASE as *const Core0CtrlPage);
        p.ap_boot_ack.load(Ordering::Acquire)
    };
    let _ = mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, 1);
    val
}

/// High-`.text` 64-bit Rust entry point for every Application Processor `core_id >= 1`.
#[inline(never)]
extern "sysv64" fn ap_rust_init(core_id: u64) -> ! {
    // 1. Install AP's private GDT, 64-bit TSS (`IST1 = DF_STACK`), and IDT (`0..31` + `0x30..=0x32`).
    arch::init_ap_gdt_tss_idt();

    // 2. Match BSP CPU hardware mitigations (`CR0.WP`, `CR4.SMEP`/`SMAP` in 64-bit mode),
    //    RNG caps, XSAVE/XCR0/AVX2, and MXCSR = 0x1F80.
    let _ = mmu::enable_cr0_wp_and_cr4_smep_smap();
    let _ = arch::init_cpu_rng_caps();
    let simd_caps = arch::init_cpu_simd_caps();
    crate::self_test::verify_aead_simd_silent(simd_caps);
    let _ = arch::enable_hardware_doit();
    let _ = arch::enable_spec_ctrl();

    // 3. Initialize AP's own Local APIC + 1000 Hz periodic timer using BSP's calibrated count.
    // SAFETY: `BOOT_SEED_BASE` is mapped `R-- | NX` in every AP's `CR3`.
    let (ticks_per_ms, nic_mac) = unsafe {
        let seed = &*(BOOT_SEED_BASE as *const BootSeedPage);
        (
            read_volatile(&raw const seed.lapic_ticks_per_ms),
            read_volatile(&raw const seed.nic_mac),
        )
    };
    arch::init_ap_lapic_timer(ticks_per_ms);

    // 4. Reseed AP's private `LIVE_DRBG` from hardware `RDRAND`/`RDSEED` + role-specific setup.
    #[cfg(not(feature = "pod-vault"))]
    unsafe {
        let _ = nic_mac;
        crate::serve::set_buddy_slabs_active(true);
        let nic = (*addr_of_mut!(crate::LIVE_NIC)).0.assume_init_mut();
        let mac = nic.mac;
        crate::serve::reseed_ap_drbg_and_ephemerals(core_id, &mac);
        // 5. Populate AP's hardware RX ring if this AP owns a live Virtio-MQ queue pair.
        nic.populate_ap_rx_ring();
    }
    #[cfg(feature = "pod-vault")]
    {
        crate::serve::set_buddy_slabs_active(true);
        if core_id.is_multiple_of(2) {
            // Frontend AP `2p`: `LIVE_TLS_CFG + 0x2000` is UNMAPPED! Reseed DRBG only + RX ring.
            crate::serve::reseed_ap_drbg_only(core_id, &nic_mac);
            // SAFETY: Frontend AP `2p` has private `LIVE_NIC` & DMA rings mapped `RW- | NX`.
            unsafe {
                let nic = (*addr_of_mut!(crate::LIVE_NIC)).0.assume_init_mut();
                nic.populate_ap_rx_ring();
            }
        } else {
            // Vault AP `2p + 1`: NIC/MMIO/`LIVE_NET` are UNMAPPED! Reseed DRBG + ephemerals using
            // public `nic_mac` from `BOOT_SEED_BASE` (`R-- | NX`).
            crate::serve::reseed_ap_drbg_and_ephemerals(core_id, &nic_mac);
        }
    }

    // 6. Ack Core 0 via AP's own isolated `CORE0_CTRL_WRITE_BASE` (`ap_dummy_ctrl_write_pa[c]`).
    // SAFETY: `CORE0_CTRL_WRITE_BASE` maps AP `c`'s private writable dummy `Core0CtrlPage`.
    unsafe {
        let my_ctrl = &*(CORE0_CTRL_WRITE_BASE as *const Core0CtrlPage);
        my_ctrl.ap_boot_ack.store(1, Ordering::Release);
    }

    // 7. Spin-wait on `CORE0_CTRL_READ_BASE` (`R-- | NX`) until Core 0 finishes unmapping
    //    `trampoline_pa`, locks `ARENA` `R--`, verifies `verify_smp_arenas_isolated_exec`,
    //    and publishes `smp_enter_serve_loop = 1`.
    // SAFETY: `CORE0_CTRL_READ_BASE` maps Core 0's `Core0CtrlPage` `R-- | NX`.
    unsafe {
        let ctrl_ro = &*(CORE0_CTRL_READ_BASE as *const Core0CtrlPage);
        while ctrl_ro.smp_enter_serve_loop.load(Ordering::Acquire) == 0 {
            arch::pause();
        }
    }

    // 8. Reload AP's own `CR3` (`mov rax, cr3; mov cr3, rax`) to flush `< 1 MiB` trampoline TLB
    //    entries so `[0, 1 MiB)` is 100% unmapped before entering M2-certified steady state!
    arch::reload_cr3();

    // 9. Enter M2-certified steady-state entry trampoline.
    #[cfg(not(feature = "pod-vault"))]
    unsafe {
        crate::uws_ap_enter_serve_loop()
    }
    #[cfg(feature = "pod-vault")]
    unsafe {
        if core_id.is_multiple_of(2) {
            crate::uws_ap_enter_frontend_serve_loop()
        } else {
            crate::uws_ap_enter_pod_vault_loop()
        }
    }
}

/// Publish public buddy pod topology (`num_cores`, `num_pods`, `slab_phys`, `nic_mac`) into
/// `BootSeedPage` and lock `BOOT_SEED_BASE` strictly `R-- | NX` before SIPI or `ARENA` lock-down.
fn finalize_and_lock_boot_seed(
    seed_rw_mapped: bool,
    online_cores: usize,
    slab_phys: &[u64; MAX_SMP_CORES],
    nic_mac: [u8; 6],
) {
    if !seed_rw_mapped {
        return;
    }
    // SAFETY: `BOOT_SEED_BASE` is temporarily mapped `RW- | NX` on single-threaded Core 0.
    unsafe {
        let seed = &mut *(BOOT_SEED_BASE as *mut BootSeedPage);
        seed.num_cores = online_cores as u32;
        seed.num_pods = (online_cores / 2) as u32;
        seed._pad_buddy = 0;
        let mut copy = [0u64; MAX_SMP_CORES];
        for (dst, &src) in copy.iter_mut().zip(slab_phys.iter()).take(online_cores) {
            *dst = src;
        }
        seed.slab_phys = copy;
        seed.nic_mac = nic_mac;
        seed._pad_mac = [0u8; 2];
    }
    assert!(
        mmu::lock_fixed_vma_page_ro(BOOT_SEED_BASE),
        "failed to lock BOOT_SEED_BASE read-only"
    );
}

/// Build `shared_ro_ranges`, `single_writer_ranges` (including all `slab_phys[0..num_online_cores]`),
/// and `mmio_ranges` and invoke Verus-verified `verify_buddy_pods_isolated_exec` (or
/// `verify_smp_arenas_isolated_exec` if buddy slabs were unavailable) across all `arenas[0..num_online_cores]`.
/// Fails closed (scrubs secrets + halts/reboots) if verification fails!
#[allow(clippy::too_many_arguments)]
fn verify_and_assert_smp_isolation(
    num_online_cores: usize,
    ap_arena_audit_base: u64,
    boot_mmu: &mmu::BootMmuInfo,
    acpi_info: &PreEbsAcpiInfo,
    lapic_mapped: bool,
    extra_mmio_pages: &[u64],
    buddy_cfg: Option<&BuddyPodConfig>,
    #[cfg(feature = "pod-vault")] pod_vault_cfg: Option<&PodVaultConfig>,
) -> (usize, usize) {
    let mut shared_ro = [PhysRange {
        start_phys: 0,
        num_pages: 0,
    }; MAX_PE_SECTIONS + 4];
    let mut ro_len = 0usize;

    // PE headers (`R--`)
    let hdr_pages = boot_mmu.layout.headers_len.div_ceil(PAGE_SIZE);
    shared_ro[ro_len] = PhysRange {
        start_phys: boot_mmu.layout.image_base as u64,
        num_pages: hdr_pages,
    };
    ro_len += 1;

    // All non-writable PE sections (`.text`, `.rdata`, etc.)
    for i in 0..boot_mmu.num_sections {
        let sec = boot_mmu.sections[i];
        if sec.len > 0 && !sec.is_write && ro_len < shared_ro.len() {
            shared_ro[ro_len] = PhysRange {
                start_phys: sec.start as u64,
                num_pages: sec.len.div_ceil(PAGE_SIZE),
            };
            ro_len += 1;
        }
    }
    if acpi_info.pages_ok && acpi_info.boot_seed_pa != 0 && ro_len < shared_ro.len() {
        shared_ro[ro_len] = PhysRange {
            start_phys: acpi_info.boot_seed_pa,
            num_pages: 1,
        };
        ro_len += 1;
    }

    // Single-writer frames: `core0_ctrl_pa` owned strictly by Core 0 + each core's `slab_phys[c]`.
    let mut sw = [SingleWriterRange {
        owner_core: 0,
        start_phys: 0,
        num_pages: 0,
    }; MAX_SMP_CORES + 2];
    let mut sw_len = 0usize;
    if acpi_info.pages_ok && acpi_info.core0_ctrl_pa != 0 {
        sw[sw_len] = SingleWriterRange {
            owner_core: 0,
            start_phys: acpi_info.core0_ctrl_pa,
            num_pages: 1,
        };
        sw_len += 1;
    }
    if let Some(cfg) = buddy_cfg {
        for c in 0..cfg.num_cores.min(num_online_cores) {
            if sw_len < sw.len() {
                sw[sw_len] = SingleWriterRange {
                    owner_core: c,
                    start_phys: cfg.slab_phys[c],
                    num_pages: BUDDY_SLAB_PAGES,
                };
                sw_len += 1;
            }
        }
    }

    // Uncacheable MMIO frames (`PWT | PCD | NX`).
    let mut mmio = [PhysRange {
        start_phys: 0,
        num_pages: 0,
    }; MAX_SMP_CORES * 2 + 8];
    let mut mmio_len = 0usize;
    let push_mmio = |arr: &mut [PhysRange], len: &mut usize, pa: u64| {
        if pa == 0 || (pa & 0xfff) != 0 {
            return;
        }
        for entry in arr.iter().take(*len) {
            if entry.start_phys == pa {
                return;
            }
        }
        if *len < arr.len() {
            arr[*len] = PhysRange {
                start_phys: pa,
                num_pages: 1,
            };
            *len += 1;
        }
    };
    if lapic_mapped {
        push_mmio(&mut mmio, &mut mmio_len, acpi_info.topology.lapic_phys_base);
    }
    if boot_mmu.notify_uncacheable {
        push_mmio(&mut mmio, &mut mmio_len, boot_mmu.notify_pa0);
        push_mmio(&mut mmio, &mut mmio_len, boot_mmu.notify_pa1);
    }
    if boot_mmu.isr_uncacheable {
        push_mmio(&mut mmio, &mut mmio_len, boot_mmu.isr_pa);
    }
    for &pa in extra_mmio_pages {
        push_mmio(&mut mmio, &mut mmio_len, pa);
    }

    // Build `&PageTableArena` slice: index 0 = Core 0's `ARENA`, indices 1..N = read-only aliases
    // of `ap_arena[1..N]` mapped at `ap_arena_audit_base` (`PD[259]`, disjoint from buddy slabs).
    // SAFETY: Core 0's `ARENA` is locked `R-- | NX`; `ap_arena[1..N]` are mapped `R-- | NX` at
    // `ap_arena_audit_base + (c - 1) * size_of::<PageTableArena>()`.
    let core0_arena = unsafe { mmu::arena_ref() };
    let mut arena_refs: [&PageTableArena; MAX_SMP_CORES] = [core0_arena; MAX_SMP_CORES];
    let core0_pool_used = core0_arena.pool_used;
    let mut max_pool_used = core0_pool_used;
    for (c, slot) in arena_refs
        .iter_mut()
        .enumerate()
        .take(num_online_cores)
        .skip(1)
    {
        let va = ap_arena_audit_base + ((c - 1) * size_of::<PageTableArena>()) as u64;
        // SAFETY: `va` is mapped `R-- | NX` to AP `c`'s initialized `PageTableArena`.
        let ap_ref = unsafe { &*(va as *const PageTableArena) };
        if ap_ref.pool_used > max_pool_used {
            max_pool_used = ap_ref.pool_used;
        }
        *slot = ap_ref;
    }

    #[cfg(feature = "pod-vault")]
    let ok = if let (Some(cfg), Some(pv)) = (buddy_cfg, pod_vault_cfg) {
        verify_pod_vault_isolated_exec(
            &arena_refs[..num_online_cores],
            cfg,
            pv,
            &shared_ro[..ro_len],
            &sw[..sw_len],
            &mmio[..mmio_len],
        )
    } else {
        false
    };
    #[cfg(not(feature = "pod-vault"))]
    let ok = if let Some(cfg) = buddy_cfg {
        verify_buddy_pods_isolated_exec(
            &arena_refs[..num_online_cores],
            cfg,
            &shared_ro[..ro_len],
            &sw[..sw_len],
            &mmio[..mmio_len],
        )
    } else {
        verify_smp_arenas_isolated_exec(
            &arena_refs[..num_online_cores],
            &shared_ro[..ro_len],
            &sw[..sw_len],
            &mmio[..mmio_len],
        )
    };
    if !ok {
        println!(
            "uws: FATAL: SMP/pod-vault hardware-MMU isolation verifier REJECTED page tables (cores=",
            num_online_cores, "); scrubbing secrets and halting"
        );
        crate::scrub_live_secrets();
        arch::fatal_reboot_or_halt();
    }
    (core0_pool_used, max_pool_used)
}

#[cfg(feature = "pod-vault")]
fn fatal_pod_vault_requires_smp(reason: &str) -> ! {
    println!(
        "uws: FATAL: --features pod-vault requires >= 2 cores (num_pods >= 1): ",
        reason
    );
    crate::scrub_live_secrets();
    arch::fatal_reboot_or_halt()
}

/// Lock Core 0's `ARENA` read-only, map Core 0's standalone buddy TX + dummy RX slabs, lock
/// `BOOT_SEED_BASE` `R--`, and run `verify_buddy_pods_isolated_exec` in single-core mode (`1` core).
#[cfg(not(feature = "pod-vault"))]
fn lock_down_single_core(
    nic: &VirtioNet,
    boot_mmu: &mmu::BootMmuInfo,
    acpi_info: &PreEbsAcpiInfo,
    lapic_mapped: bool,
    seed_rw_mapped: bool,
    alloc: &mut BootFrameAlloc,
) {
    let mut slab_phys = [0u64; MAX_SMP_CORES];
    let mut buddy_cfg_opt: Option<BuddyPodConfig> = None;
    if let (Some(tx_pa), Some(rx_dummy_pa)) = (
        alloc.alloc_contiguous_below_4g(BUDDY_SLAB_PAGES),
        alloc.alloc_contiguous_below_4g(BUDDY_SLAB_PAGES),
    ) && zero_phys_pages_via_scratch(tx_pa, BUDDY_SLAB_PAGES)
        && zero_phys_pages_via_scratch(rx_dummy_pa, BUDDY_SLAB_PAGES)
    {
        assert!(
            mmu::map_core0_buddy_slabs(tx_pa, rx_dummy_pa),
            "failed to map Core 0 standalone buddy slabs"
        );
        slab_phys[0] = tx_pa;
        buddy_cfg_opt = Some(BuddyPodConfig {
            num_cores: 1,
            slab_phys,
            standalone_rx_dummy_pa: rx_dummy_pa,
        });
    }
    finalize_and_lock_boot_seed(seed_rw_mapped, 1, &slab_phys, nic.mac);
    assert!(
        mmu::unmap_boot_mmio_ranges(),
        "failed to unmap boot MMIO ranges"
    );
    assert!(
        mmu::lock_arena_ro_and_flush(),
        "failed to lock Core 0 ARENA read-only"
    );
    let (core0_pool_used, _) = verify_and_assert_smp_isolation(
        1,
        0,
        boot_mmu,
        acpi_info,
        lapic_mapped,
        &[],
        buddy_cfg_opt.as_ref(),
    );
    println!(
        "uws: SMP: 1 core online (active_pairs=1, pods=0, buddy_slabs=",
        buddy_cfg_opt.is_some() as u8,
        ", mq=",
        nic.mq_negotiated() as u8,
        ", pool=",
        core0_pool_used,
        "/128), buddy slabs verified, CR3 isolation verified, ARENA locked R--"
    );
}

/// Post-`boot_phase` SMP bring-up, AP cloning, SIPI boot, Stage 2 Buddy Slab allocation & mapping,
/// `BOOT_SEED_BASE` + `ARENA` read-only lock-down, and runtime Verus-verified
/// `verify_buddy_pods_isolated_exec` gate.
///
/// Runs strictly on Core 0 between `serve::boot_phase` and `uws_enter_serve_loop -> serve_loop`.
#[inline(never)]
pub fn bring_up_aps(
    nic: &mut VirtioNet,
    acpi_info: PreEbsAcpiInfo,
    lapic_mapped: bool,
    seed_rw_mapped: bool,
    mmap_size: usize,
    desc_size: usize,
) {
    let boot_mmu = mmu::boot_mmu_info();
    let madt_cores = acpi_info.topology.num_cores.clamp(1, MAX_SMP_CORES);
    let max_pairs = nic.max_virtqueue_pairs().max(1) as usize;
    let active_pairs_target = if nic.mq_negotiated() && max_pairs > 1 {
        madt_cores.min(max_pairs)
    } else {
        1
    };

    // Build physical frame allocator from persisted `MMAP_BUF` (used in both 1-core and N-core modes
    // so Core 0 always carves contiguous `< 4 GiB` 70-page zeroed buddy slabs!).
    let excludes = [
        (boot_mmu.image_start as u64, boot_mmu.image_end as u64),
        (
            acpi_info.boot_seed_pa,
            acpi_info.boot_seed_pa.saturating_add(PAGE_SIZE as u64),
        ),
        (
            acpi_info.core0_ctrl_pa,
            acpi_info.core0_ctrl_pa.saturating_add(PAGE_SIZE as u64),
        ),
    ];
    // SAFETY: single-threaded Core 0 post-`boot_phase`; `MMAP_BUF` holds the final UEFI memory map.
    let mmap_slice = unsafe {
        let ptr = crate::mmap_buf_vma() as *const u8;
        let len = mmap_size.min(crate::mmap_buf_pages() * PAGE_SIZE);
        core::slice::from_raw_parts(ptr, len)
    };
    let mut alloc =
        BootFrameAlloc::from_uefi_mmap(mmap_slice, desc_size, boot_mmu.max_phys_bits, &excludes);

    // Single-core fast path (or fallback when LAPIC / ACPI control pages are unavailable).
    if madt_cores <= 1 || !lapic_mapped || !arch::lapic_is_active() || !acpi_info.pages_ok {
        #[cfg(feature = "pod-vault")]
        fatal_pod_vault_requires_smp("madt_cores < 2 or LAPIC/ACPI unavailable");
        #[cfg(not(feature = "pod-vault"))]
        {
            alloc.exclude_below_1mib();
            lock_down_single_core(
                nic,
                &boot_mmu,
                &acpi_info,
                lapic_mapped,
                seed_rw_mapped,
                &mut alloc,
            );
            return;
        }
    }

    let Some(trampoline_pa) = alloc.alloc_low_trampoline_frame() else {
        #[cfg(feature = "pod-vault")]
        fatal_pod_vault_requires_smp("no < 1 MiB SIPI trampoline frame");
        #[cfg(not(feature = "pod-vault"))]
        {
            println!("uws: SMP: no low < 1 MiB trampoline frame available; falling back to 1 core");
            alloc.exclude_below_1mib();
            lock_down_single_core(
                nic,
                &boot_mmu,
                &acpi_info,
                lapic_mapped,
                seed_rw_mapped,
                &mut alloc,
            );
            return;
        }
    };
    alloc.exclude_below_1mib();

    // Compute exact per-AP page budget so we fall back gracefully if RAM is tight.
    let (arena_va, arena_pages) = mmu::arena_vma_and_pages();
    let arena_end = arena_va + (arena_pages * PAGE_SIZE) as u64;
    let mmap_va = crate::mmap_buf_vma() as u64;
    let mmap_pages = crate::mmap_buf_pages();
    let mmap_end = mmap_va + (mmap_pages * PAGE_SIZE) as u64;
    let (rxq_va, txq_va, buf_rx_va, buf_tx_va) = VirtioNet::dma_vmas();
    let sg_hdrs_va = VirtioNet::sg_tx_hdrs_vma();
    let rxq_pages = VIRTIO_QUEUE_MEM_BYTES / PAGE_SIZE;
    let txq_pages = VIRTIO_QUEUE_MEM_BYTES / PAGE_SIZE;
    let buf_rx_pages = VIRTIO_RX_POOL_BYTES / PAGE_SIZE;
    let buf_tx_pages = VIRTIO_TX_POOL_BYTES / PAGE_SIZE;
    let sg_hdrs_pages = 1usize;
    let rxq_end = rxq_va + VIRTIO_QUEUE_MEM_BYTES as u64;
    let txq_end = txq_va + VIRTIO_QUEUE_MEM_BYTES as u64;
    let buf_rx_end = buf_rx_va + VIRTIO_RX_POOL_BYTES as u64;
    let buf_tx_end = buf_tx_va + VIRTIO_TX_POOL_BYTES as u64;
    let sg_hdrs_end = sg_hdrs_va + PAGE_SIZE as u64;

    let kstack_va = boot_mmu.layout.k_guard as u64;
    let kstack_end = (boot_mmu.layout.k_top_guard + PAGE_SIZE) as u64;
    let dfstack_va = boot_mmu.layout.df_guard as u64;
    let dfstack_end = (boot_mmu.layout.df_stack_usable_start
        + boot_mmu.layout.df_stack_usable_pages * PAGE_SIZE) as u64;

    let mut writable_non_dma_pages = 0usize;
    for s_idx in 0..boot_mmu.num_sections {
        let sec = boot_mmu.sections[s_idx];
        if !sec.is_write || sec.len == 0 {
            continue;
        }
        let sec_start = sec.start as u64;
        let sec_end = sec_start + (sec.len.div_ceil(PAGE_SIZE) * PAGE_SIZE) as u64;
        let mut va = sec_start;
        while va < sec_end {
            let skip = (va >= arena_va && va < arena_end)
                || (va >= mmap_va && va < mmap_end)
                || va == boot_mmu.layout.k_guard as u64
                || va == boot_mmu.layout.k_top_guard as u64
                || va == boot_mmu.layout.df_guard as u64
                || (va >= rxq_va && va < rxq_end)
                || (va >= txq_va && va < txq_end)
                || (va >= buf_rx_va && va < buf_rx_end)
                || (va >= buf_tx_va && va < buf_tx_end)
                || (va >= sg_hdrs_va && va < sg_hdrs_end);
            if !skip {
                writable_non_dma_pages += 1;
            }
            va += PAGE_SIZE as u64;
        }
    }
    let total_remaps_per_ap = writable_non_dma_pages
        + rxq_pages
        + txq_pages
        + buf_rx_pages
        + buf_tx_pages
        + sg_hdrs_pages;
    if total_remaps_per_ap > MAX_AP_REMAPS {
        #[cfg(feature = "pod-vault")]
        fatal_pod_vault_requires_smp("per-AP writable page count exceeds MAX_AP_REMAPS");
        #[cfg(not(feature = "pod-vault"))]
        {
            println!(
                "uws: SMP: per-AP writable page count ",
                total_remaps_per_ap, " exceeds MAX_AP_REMAPS; falling back to 1 core"
            );
            lock_down_single_core(
                nic,
                &boot_mmu,
                &acpi_info,
                lapic_mapped,
                seed_rw_mapped,
                &mut alloc,
            );
            return;
        }
    }

    // Reserve Core 0's TX slab + possible odd standalone RX dummy slab before sizing APs.
    let buddy_reserve_pages = 2 * BUDDY_SLAB_PAGES;
    let pages_per_ap = total_remaps_per_ap + ARENA_PAGES + BUDDY_SLAB_PAGES + 4; // + dummy_ctrl + dummy_notify slack
    let free_pages = alloc.free_pages_below_4g();
    let max_aps_by_ram = free_pages.saturating_sub(buddy_reserve_pages) / pages_per_ap;
    #[cfg(not(feature = "pod-vault"))]
    let target_cores = madt_cores.min(1 + max_aps_by_ram);
    #[cfg(feature = "pod-vault")]
    let target_cores = madt_cores.min(1 + max_aps_by_ram) & !1usize;
    #[cfg(not(feature = "pod-vault"))]
    let active_pairs = active_pairs_target.min(target_cores);
    #[cfg(feature = "pod-vault")]
    let active_pairs = active_pairs_target.min(target_cores / 2).max(1);
    if target_cores <= 1 {
        #[cfg(feature = "pod-vault")]
        fatal_pod_vault_requires_smp("insufficient <4G RAM for >= 2 cores (1 pod)");
        #[cfg(not(feature = "pod-vault"))]
        {
            println!(
                "uws: SMP: insufficient <4G RAM (",
                free_pages, " pages < ", pages_per_ap, " needed per AP); falling back to 1 core"
            );
            lock_down_single_core(
                nic,
                &boot_mmu,
                &acpi_info,
                lapic_mapped,
                seed_rw_mapped,
                &mut alloc,
            );
            return;
        }
    }

    // Pre-carve contiguous `< 4 GiB` 70-page (`280 KiB`) zeroed `slab_phys[0..target_cores]`
    // (plus one zeroed 70-page dummy RX slab when `target_cores` is odd) BEFORE building AP
    // page tables so even-indexed cores `2p` already know `slab_phys[2p + 1]` for `BUDDY_RX_*_VMA`.
    let mut slab_phys = [0u64; MAX_SMP_CORES];
    let mut slabs_ok = true;
    for slot in slab_phys.iter_mut().take(target_cores) {
        let Some(pa) = alloc.alloc_contiguous_below_4g(BUDDY_SLAB_PAGES) else {
            slabs_ok = false;
            break;
        };
        if !zero_phys_pages_via_scratch(pa, BUDDY_SLAB_PAGES) {
            slabs_ok = false;
            break;
        }
        *slot = pa;
    }
    let extra_dummy_slab_pa = if slabs_ok && (target_cores % 2 == 1) {
        match alloc.alloc_contiguous_below_4g(BUDDY_SLAB_PAGES) {
            Some(pa) if zero_phys_pages_via_scratch(pa, BUDDY_SLAB_PAGES) => pa,
            _ => {
                slabs_ok = false;
                0
            }
        }
    } else {
        0
    };
    if !slabs_ok {
        #[cfg(feature = "pod-vault")]
        fatal_pod_vault_requires_smp("failed to allocate 280 KiB buddy slabs");
        #[cfg(not(feature = "pod-vault"))]
        {
            println!("uws: SMP: failed to allocate 280 KiB buddy slabs; falling back to 1 core");
            lock_down_single_core(
                nic,
                &boot_mmu,
                &acpi_info,
                lapic_mapped,
                seed_rw_mapped,
                &mut alloc,
            );
            return;
        }
    }

    // Write the 16 -> 32 -> 64-bit SIPI trampoline into `trampoline_pa`.
    // Enable strictly `CR4.PAE` (`1 << 5`) in 32-bit protected mode before `EFER.LMA == 1`
    // (avoiding `#GP(0)` from any 64-bit-only `CR4` bits such as `PCIDE` left set by UEFI);
    // `SMEP`/`SMAP` and `OSFXSR`/`OSXSAVE` are enabled in 64-bit `ap_rust_init` post-`lidt`.
    let tramp_cr4: u32 = 1u32 << 5;
    if !write_sipi_trampoline(
        trampoline_pa,
        tramp_cr4,
        mmu::kernel_stack_top() as u64,
        ap_rust_init as *const () as u64,
    ) {
        #[cfg(feature = "pod-vault")]
        fatal_pod_vault_requires_smp("failed to write SIPI trampoline");
        #[cfg(not(feature = "pod-vault"))]
        {
            println!("uws: SMP: failed to write SIPI trampoline; falling back to 1 core");
            lock_down_single_core(
                nic,
                &boot_mmu,
                &acpi_info,
                lapic_mapped,
                seed_rw_mapped,
                &mut alloc,
            );
            return;
        }
    }

    let mut ap_arena_pas = [0u64; MAX_SMP_CORES];
    let mut ap_pml4_pas = [0u64; MAX_SMP_CORES];
    let mut ap_dummy_ctrl_pas = [0u64; MAX_SMP_CORES];
    let mut extra_mmio_pages = [0u64; MAX_SMP_CORES * 2];
    let mut extra_mmio_len = 0usize;
    let mut remaps = [ApRemapEntry {
        vaddr: 0,
        phys: 0,
        flags: 0,
    }; MAX_AP_REMAPS];

    let rw_wb_flags = PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX;
    let rw_uc_flags =
        PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX;

    let live_net_core_id_va = unsafe { addr_of!(crate::serve::LIVE_NET.inner.core_id) as u64 };
    let live_drbg_va = addr_of!(crate::serve::LIVE_DRBG) as u64;
    let live_nic_va = addr_of!(crate::LIVE_NIC) as u64;
    #[cfg(feature = "pod-vault")]
    let vault_page_va = crate::serve::live_tls_cfg_vault_page_vma();
    #[cfg(feature = "pod-vault")]
    let (live_net_va, live_net_pages) = crate::serve::live_net_vma_and_pages();
    #[cfg(feature = "pod-vault")]
    let live_net_end = live_net_va + (live_net_pages * PAGE_SIZE) as u64;
    #[cfg(feature = "pod-vault")]
    let pod_role_va = crate::serve::pod_vault_scrub_role_vma();

    let mut built_cores = 1usize;
    let mut active_pairs_configured = 1usize;

    for c in 1..target_cores {
        let apic_id = acpi_info.topology.apic_ids[c];
        #[cfg(feature = "pod-vault")]
        let is_vault_ap = (c % 2) == 1;
        #[cfg(not(feature = "pod-vault"))]
        let is_vault_ap = false;

        // 1. Allocate contiguous `< 4 GiB` DMA spans (Frontend APs only) + AP `PageTableArena` + dummy ctrl page.
        let (ap_rxq_pa, ap_txq_pa, ap_buf_rx_pa, ap_buf_tx_pa, ap_sg_hdrs_pa) = if !is_vault_ap {
            let Some(rxq) = alloc.alloc_contiguous_below_4g(rxq_pages) else {
                break;
            };
            let Some(txq) = alloc.alloc_contiguous_below_4g(txq_pages) else {
                break;
            };
            let Some(brx) = alloc.alloc_contiguous_below_4g(buf_rx_pages) else {
                break;
            };
            let Some(btx) = alloc.alloc_contiguous_below_4g(buf_tx_pages) else {
                break;
            };
            let Some(sgh) = alloc.alloc_contiguous_below_4g(sg_hdrs_pages) else {
                break;
            };
            if !zero_phys_pages_via_scratch(rxq, rxq_pages)
                || !zero_phys_pages_via_scratch(txq, txq_pages)
                || !zero_phys_pages_via_scratch(brx, buf_rx_pages)
                || !zero_phys_pages_via_scratch(btx, buf_tx_pages)
                || !zero_phys_pages_via_scratch(sgh, sg_hdrs_pages)
            {
                break;
            }
            (rxq, txq, brx, btx, sgh)
        } else {
            (0, 0, 0, 0, 0)
        };
        let Some(ap_arena_pa) = alloc.alloc_contiguous_below_4g(ARENA_PAGES) else {
            break;
        };
        let Some(ap_dummy_ctrl_pa) = alloc.alloc_contiguous_below_4g(1) else {
            break;
        };
        if !zero_phys_pages_via_scratch(ap_arena_pa, ARENA_PAGES)
            || !zero_phys_pages_via_scratch(ap_dummy_ctrl_pa, 1)
        {
            break;
        }

        // 2. Build `remaps` for all writable `.data` + `.bss` + stacks (skipping `ARENA`,
        //    `MMAP_BUF`, the 3 stack guard pages, and under `--features pod-vault`:
        //    - Frontend AP `2p`: skip `LIVE_TLS_CFG + 0x2000` (`LongTermKeyVault`)!
        //    - Vault AP `2p + 1`: skip `LIVE_NET`, `BUFFERS`, `{RX,TX}_QUEUE_MEM`, `SG_TX_HDRS`!).
        let mut rlen = 0usize;
        let mut alloc_ok = true;
        for s_idx in 0..boot_mmu.num_sections {
            let sec = boot_mmu.sections[s_idx];
            if !sec.is_write || sec.len == 0 {
                continue;
            }
            let sec_start = sec.start as u64;
            let sec_end = sec_start + (sec.len.div_ceil(PAGE_SIZE) * PAGE_SIZE) as u64;
            let mut va = sec_start;
            while va < sec_end {
                #[allow(unused_mut)]
                let mut skip_va = (va >= arena_va && va < arena_end)
                    || (va >= mmap_va && va < mmap_end)
                    || va == boot_mmu.layout.k_guard as u64
                    || va == boot_mmu.layout.k_top_guard as u64
                    || va == boot_mmu.layout.df_guard as u64;
                #[cfg(feature = "pod-vault")]
                {
                    if !is_vault_ap && va == vault_page_va {
                        skip_va = true;
                    }
                    if is_vault_ap
                        && ((va >= live_net_va && va < live_net_end)
                            || (va >= rxq_va && va < rxq_end)
                            || (va >= txq_va && va < txq_end)
                            || (va >= buf_rx_va && va < buf_rx_end)
                            || (va >= buf_tx_va && va < buf_tx_end)
                            || (va >= sg_hdrs_va && va < sg_hdrs_end))
                    {
                        skip_va = true;
                    }
                }
                if skip_va {
                    va += PAGE_SIZE as u64;
                    continue;
                }
                let pa = if va >= rxq_va && va < rxq_end {
                    ap_rxq_pa + (va - rxq_va)
                } else if va >= txq_va && va < txq_end {
                    ap_txq_pa + (va - txq_va)
                } else if va >= buf_rx_va && va < buf_rx_end {
                    ap_buf_rx_pa + (va - buf_rx_va)
                } else if va >= buf_tx_va && va < buf_tx_end {
                    ap_buf_tx_pa + (va - buf_tx_va)
                } else if va >= sg_hdrs_va && va < sg_hdrs_end {
                    ap_sg_hdrs_pa + (va - sg_hdrs_va)
                } else {
                    let Some(frame_pa) = alloc.alloc_contiguous_below_4g(1) else {
                        alloc_ok = false;
                        break;
                    };
                    let is_stack = (va >= kstack_va && va < kstack_end)
                        || (va >= dfstack_va && va < dfstack_end);
                    let ok = if is_stack {
                        zero_phys_pages_via_scratch(frame_pa, 1)
                    } else {
                        copy_page_to_phys_via_scratch(va, frame_pa)
                    };
                    if !ok {
                        alloc_ok = false;
                        break;
                    }
                    frame_pa
                };
                if rlen >= MAX_AP_REMAPS {
                    alloc_ok = false;
                    break;
                }
                remaps[rlen] = ApRemapEntry {
                    vaddr: va,
                    phys: pa,
                    flags: rw_wb_flags,
                };
                rlen += 1;
                va += PAGE_SIZE as u64;
            }
            if !alloc_ok {
                break;
            }
        }
        if !alloc_ok {
            break;
        }

        // 3. Patch AP `c`'s private `LIVE_DRBG` (+ `POD_VAULT_SCRUB_ROLE` under `pod-vault`),
        //    and on non-vault APs patch `LIVE_NET.inner.core_id` + `LIVE_NIC`.
        if !zero_ap_vma_bytes(
            &remaps[..rlen],
            live_drbg_va,
            size_of::<uws_tls::drbg::FastKeyErasureDrbg>(),
        ) {
            break;
        }
        #[cfg(feature = "pod-vault")]
        {
            let role = if is_vault_ap {
                crate::serve::POD_VAULT_ROLE_VAULT
            } else {
                crate::serve::POD_VAULT_ROLE_FRONTEND
            };
            if !write_ap_vma_bytes(&remaps[..rlen], pod_role_va, &role.to_le_bytes()) {
                break;
            }
        }
        if !is_vault_ap && !write_ap_vma_bytes(&remaps[..rlen], live_net_core_id_va, &[c as u8]) {
            break;
        }

        // Clone Core 0's `VirtioNet` handle into a stack copy to patch for AP `c` (non-vault APs).
        // SAFETY: `nic` is a valid initialized `&mut VirtioNet`; `VirtioNet` is `#[repr(C)]` plain data.
        let mut ap_nic_bytes = [0u8; size_of::<VirtioNet>()];
        unsafe {
            copy_nonoverlapping(
                (nic as *const VirtioNet).cast::<u8>(),
                ap_nic_bytes.as_mut_ptr(),
                size_of::<VirtioNet>(),
            );
        }
        // SAFETY: `ap_nic_bytes` holds an exact bitwise copy of initialized `VirtioNet`.
        let ap_nic = unsafe { &mut *(ap_nic_bytes.as_mut_ptr().cast::<VirtioNet>()) };

        #[cfg(not(feature = "pod-vault"))]
        let ap_pair_idx_opt = if c < active_pairs { Some(c) } else { None };
        #[cfg(feature = "pod-vault")]
        let ap_pair_idx_opt = if !is_vault_ap && (c / 2) < active_pairs {
            Some(c / 2)
        } else {
            None
        };

        let (ap_rx_notify_pa, ap_tx_notify_pa, ap_notify_uc, ap_isr_pa, ap_isr_uc) = if is_vault_ap
        {
            // Vault AP `2p + 1`: pass dummy non-MMIO page to `build_ap_page_tables` and
            // immediately unmap `MMIO_NOTIFY_BASE` (2 pages) + `MMIO_ISR_BASE` (1 page) below!
            let dummy_pa = VirtioNet::legacy_dummy_isr_pa();
            (dummy_pa, dummy_pa, false, dummy_pa, false)
        } else if let Some(pair_idx) = ap_pair_idx_opt {
            if let Some(cfg) = nic.configure_ap_queue_pair(
                pair_idx as u16,
                apic_id,
                ap_rxq_pa,
                ap_txq_pa,
                ap_buf_rx_pa,
                ap_buf_tx_pa,
            ) {
                ap_nic.apply_ap_queue_config(&cfg);
                active_pairs_configured = pair_idx + 1;
                if nic.is_modern() {
                    if extra_mmio_len < extra_mmio_pages.len() {
                        extra_mmio_pages[extra_mmio_len] = cfg.rx_notify_page_pa;
                        extra_mmio_len += 1;
                    }
                    if extra_mmio_len < extra_mmio_pages.len() {
                        extra_mmio_pages[extra_mmio_len] = cfg.tx_notify_page_pa;
                        extra_mmio_len += 1;
                    }
                    (
                        cfg.rx_notify_page_pa,
                        cfg.tx_notify_page_pa,
                        true,
                        boot_mmu.isr_pa,
                        boot_mmu.isr_uncacheable,
                    )
                } else {
                    let Some(dummy_notify_pa) = alloc.alloc_contiguous_below_4g(1) else {
                        break;
                    };
                    if !zero_phys_pages_via_scratch(dummy_notify_pa, 1) {
                        break;
                    }
                    (
                        dummy_notify_pa,
                        dummy_notify_pa,
                        false,
                        VirtioNet::legacy_dummy_isr_pa(),
                        false,
                    )
                }
            } else {
                let Some(dummy_notify_pa) = alloc.alloc_contiguous_below_4g(1) else {
                    break;
                };
                if !zero_phys_pages_via_scratch(dummy_notify_pa, 1) {
                    break;
                }
                ap_nic.configure_idle_ap(ap_buf_rx_pa, ap_buf_tx_pa);
                (
                    dummy_notify_pa,
                    dummy_notify_pa,
                    false,
                    VirtioNet::legacy_dummy_isr_pa(),
                    false,
                )
            }
        } else {
            let Some(dummy_notify_pa) = alloc.alloc_contiguous_below_4g(1) else {
                break;
            };
            if !zero_phys_pages_via_scratch(dummy_notify_pa, 1) {
                break;
            }
            ap_nic.configure_idle_ap(ap_buf_rx_pa, ap_buf_tx_pa);
            (
                dummy_notify_pa,
                dummy_notify_pa,
                false,
                VirtioNet::legacy_dummy_isr_pa(),
                false,
            )
        };

        let ap_buddy_rx_pa = if (c ^ 1) < target_cores {
            slab_phys[c ^ 1]
        } else {
            extra_dummy_slab_pa
        };
        if !is_vault_ap {
            if ap_buddy_rx_pa != 0 {
                ap_nic.enable_buddy_sg2(
                    ap_sg_hdrs_pa,
                    ap_buddy_rx_pa + uws_net::BUDDY_CT_OFFSET as u64,
                );
            }
            if !write_ap_vma_bytes(&remaps[..rlen], live_nic_va, &ap_nic_bytes) {
                break;
            }
        }

        // 4. Build `CR3[c]` via Verus-verified `uws_mmu::build_ap_page_tables`.
        if !mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, ap_arena_pa, ARENA_PAGES, true) {
            break;
        }
        let ap_pml4_pa = ap_arena_pa + (offset_of!(PageTableArena, pml4) as u64);
        let ap_pool_pa = ap_arena_pa + (offset_of!(PageTableArena, pool) as u64);
        let fixed = ApFixedMappings {
            boot_seed_pa: acpi_info.boot_seed_pa,
            core0_ctrl_read_pa: acpi_info.core0_ctrl_pa,
            core0_ctrl_write_dummy_pa: ap_dummy_ctrl_pa,
            notify_pa: ap_rx_notify_pa,
            notify_uncacheable: ap_notify_uc,
            isr_pa: ap_isr_pa,
            isr_uncacheable: ap_isr_uc,
            lapic_pa: acpi_info.topology.lapic_phys_base,
            bsp_arena_va: arena_va,
            bsp_arena_pages: arena_pages,
            mmap_buf_va: mmap_va,
            mmap_buf_pages: mmap_pages,
            buddy_tx_slab_pa: slab_phys[c],
            buddy_rx_slab_pa: ap_buddy_rx_pa,
        };
        // SAFETY: `BOOT_SCRATCH_BASE` maps `ap_arena_pa` (`ARENA_PAGES` zeroed pages) `RW- | NX`.
        let build_ok = unsafe {
            let ap_arena = &mut *(BOOT_SCRATCH_BASE as *mut PageTableArena);
            match build_ap_page_tables(
                ap_arena,
                ap_pml4_pa,
                ap_pool_pa,
                boot_mmu.max_phys_bits,
                &boot_mmu.layout,
                &boot_mmu.sections[..boot_mmu.num_sections],
                &remaps[..rlen],
                &fixed,
            ) {
                Ok(_) => {
                    let mut ok = true;
                    #[cfg(feature = "pod-vault")]
                    if is_vault_ap
                        && (unmap_vma_range(ap_arena, MMIO_NOTIFY_BASE as u64, 2).is_err()
                            || unmap_vma_range(ap_arena, MMIO_ISR_BASE as u64, 1).is_err())
                    {
                        ok = false;
                    }
                    if ok && !is_vault_ap && ap_tx_notify_pa != ap_rx_notify_pa {
                        let nf = if ap_notify_uc {
                            rw_uc_flags
                        } else {
                            rw_wb_flags
                        };
                        if ap_arena
                            .map_page_4k((MMIO_NOTIFY_BASE + PAGE_SIZE) as u64, ap_tx_notify_pa, nf)
                            .is_err()
                        {
                            ok = false;
                        }
                    }
                    // Temporarily map `trampoline_pa` 1:1 `R-X` for SIPI bring-up only.
                    if ok
                        && ap_arena
                            .map_page_4k(trampoline_pa, trampoline_pa, PTE_PRESENT | PTE_ACCESSED)
                            .is_err()
                    {
                        ok = false;
                    }
                    ok
                }
                Err(_) => false,
            }
        };
        let _ = mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, ARENA_PAGES);
        if !build_ok {
            println!("uws: SMP: build_ap_page_tables failed for AP ", c);
            break;
        }

        ap_arena_pas[c] = ap_arena_pa;
        ap_pml4_pas[c] = ap_pml4_pa;
        ap_dummy_ctrl_pas[c] = ap_dummy_ctrl_pa;
        built_cores = c + 1;
    }

    #[cfg(feature = "pod-vault")]
    if built_cores < 2 || !built_cores.is_multiple_of(2) {
        let _ = zero_phys_pages_via_scratch(trampoline_pa, 1);
        fatal_pod_vault_requires_smp("built_cores < 2 or odd");
    }
    #[cfg(not(feature = "pod-vault"))]
    if built_cores <= 1 {
        let _ = zero_phys_pages_via_scratch(trampoline_pa, 1);
        lock_down_single_core(
            nic,
            &boot_mmu,
            &acpi_info,
            lapic_mapped,
            seed_rw_mapped,
            &mut alloc,
        );
        return;
    }

    // 4b. Map Core 0's TX (`slab_phys[0]`, RW- | NX) and RX (`slab_phys[1]`, R-- | NX) buddy slabs,
    //     record public buddy topology (`num_cores`, `num_pods`, `slab_phys`, `nic_mac`) in
    //     `BootSeedPage`, and lock `BOOT_SEED_BASE` strictly `R-- | NX` BEFORE sending SIPI to APs!
    assert!(
        mmu::map_core0_buddy_slabs(slab_phys[0], slab_phys[1]),
        "failed to map Core 0 buddy slabs"
    );
    if slab_phys[1] != 0 {
        nic.enable_buddy_sg2(
            VirtioNet::sg_tx_hdrs_vma(),
            slab_phys[1] + uws_net::BUDDY_CT_OFFSET as u64,
        );
    }
    finalize_and_lock_boot_seed(seed_rw_mapped, built_cores, &slab_phys, nic.mac);

    // 5. Boot each prepared AP `c in 1..built_cores` sequentially via INIT -> 10 ms -> SIPI -> 200 us -> SIPI.
    let sipi_vec = (trampoline_pa >> 12) as u8;
    let mut online_cores = 1usize;
    for c in 1..built_cores {
        let apic_id = acpi_info.topology.apic_ids[c];
        if !patch_trampoline_mailbox(trampoline_pa, ap_pml4_pas[c] as u32, c as u64) {
            println!(
                "uws: SMP: FATAL: failed to patch trampoline mailbox for AP ",
                c
            );
            crate::scrub_live_secrets();
            arch::fatal_reboot_or_halt();
        }
        arch::lapic_send_init_ipi(apic_id);
        arch::delay_us_pit(10_000);
        arch::lapic_send_sipi(apic_id, sipi_vec);
        arch::delay_us_pit(200);
        if read_ap_boot_ack(ap_dummy_ctrl_pas[c]) == 0 {
            arch::lapic_send_sipi(apic_id, sipi_vec);
        }

        // Wait up to ~500 ms for AP `c` to complete `ap_rust_init` and set `ap_boot_ack = 1`.
        let mut acked = false;
        for _ in 0..500u32 {
            if read_ap_boot_ack(ap_dummy_ctrl_pas[c]) != 0 {
                acked = true;
                break;
            }
            arch::delay_us_pit(1_000);
        }
        if !acked {
            println!(
                "uws: SMP: FATAL: AP ",
                c,
                " (apic_id=",
                apic_id,
                ") timed out waiting for boot ack; scrubbing secrets and halting"
            );
            crate::scrub_live_secrets();
            arch::fatal_reboot_or_halt();
        }
        online_cores = c + 1;
    }

    // 6. Activate multi-queue steering over `CTRL_VQ` AFTER AP queues `2..2*active_pairs`
    //    are initialized and populated by APs (keeping `curr_queue_pairs == 1` during `boot_phase`!).
    let final_active_pairs = if active_pairs_configured > 1 {
        if !nic.set_mq_pairs(active_pairs_configured as u16) {
            println!(
                "uws: SMP: FATAL: CTRL_VQ VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET(",
                active_pairs_configured, ") failed"
            );
            crate::scrub_live_secrets();
            arch::fatal_reboot_or_halt();
        }
        active_pairs_configured
    } else {
        1
    };

    // 7. Strict Lock-Down on Core 0 BEFORE releasing `SMP_ENTER_SERVE_LOOP = 1`:
    //    (7a) Unmap `trampoline_pa` from EVERY AP `CR3[c]` (`1..online_cores`) and zero physical
    //         `trampoline_pa` (`4096 B`).
    for &ap_arena_pa in ap_arena_pas.iter().take(online_cores).skip(1) {
        assert!(
            mmu::map_scratch_range(BOOT_SCRATCH_BASE as u64, ap_arena_pa, ARENA_PAGES, true),
            "failed to map AP arena for trampoline unmap"
        );
        // SAFETY: `BOOT_SCRATCH_BASE` maps AP `c`'s `PageTableArena` `RW- | NX`.
        unsafe {
            let ap_arena = &mut *(BOOT_SCRATCH_BASE as *mut PageTableArena);
            assert!(
                ap_arena.unmap_page_4k(trampoline_pa).is_ok(),
                "failed to unmap trampoline_pa from AP CR3"
            );
        }
        assert!(
            mmu::unmap_scratch_range(BOOT_SCRATCH_BASE as u64, ARENA_PAGES),
            "failed to unmap BOOT_SCRATCH_BASE after trampoline unmap"
        );
    }
    assert!(
        zero_phys_pages_via_scratch(trampoline_pa, 1),
        "failed to zero physical trampoline_pa"
    );

    //    (7b) Unmap boot-only MMIO ranges from Core 0's `CR3[0]`.
    assert!(
        mmu::unmap_boot_mmio_ranges(),
        "failed to unmap boot MMIO ranges from Core 0 CR3"
    );

    //    (7b2) Under `--features pod-vault`, Core 0 is Frontend Core 0:
    //          switch `POD_VAULT_SCRUB_ROLE` to Frontend, volatile-zero Core 0's local
    //          `[LIVE_TLS_CFG + 0x2000 .. +0x3000)` page, and UNMAP it from `CR3[0]`!
    #[cfg(feature = "pod-vault")]
    {
        crate::serve::set_pod_vault_scrub_role(crate::serve::POD_VAULT_ROLE_FRONTEND);
        crate::serve::scrub_core0_vault_page_before_unmap();
        assert!(
            mmu::unmap_vma_range_and_flush(vault_page_va, 1),
            "failed to unmap LIVE_TLS_CFG.vault from Core 0 CR3"
        );
    }

    //    (7c) Map `ap_arena[1..online_cores]` strictly `R-- | NX` at `AP_ARENA_AUDIT_BASE`
    //         (`0x1_6060_0000`, `PD[259]` — completely disjoint from `PD[257]`/`PD[258]` buddy slabs!)
    //         so `verify_buddy_pods_isolated_exec` verifies the exact final immutable tables with
    //         ZERO writable page-table mappings on ANY core `(I-2)`.
    for (c, &ap_arena_pa) in ap_arena_pas.iter().enumerate().take(online_cores).skip(1) {
        let ro_va = (AP_ARENA_AUDIT_BASE as u64) + ((c - 1) * size_of::<PageTableArena>()) as u64;
        assert!(
            mmu::map_scratch_range(ro_va, ap_arena_pa, ARENA_PAGES, false),
            "failed to map AP arena R-- for isolation audit"
        );
    }

    //    (7d) Lock Core 0's `ARENA` strictly `R-- | NX` and reload `CR3[0]` to flush TLB.
    assert!(
        mmu::lock_arena_ro_and_flush(),
        "failed to lock Core 0 ARENA read-only"
    );

    //    (7e) Run Verus-verified `verify_buddy_pods_isolated_exec` (`theorem_smp_buddy_pod_isolation`,
    //         checking `(I-1)..(I-5)` + intra-pod single-writer + cross-pod non-aliasing + unmapped
    //         `1,768 KiB` guard + PT/RO/MMIO disjointness across ALL `0..online_cores`!) — fail closed!
    let mut active_slab_phys = [0u64; MAX_SMP_CORES];
    for (dst, &src) in active_slab_phys
        .iter_mut()
        .zip(slab_phys.iter())
        .take(online_cores)
    {
        *dst = src;
    }
    let standalone_rx_dummy_pa = if online_cores % 2 == 1 {
        if online_cores < target_cores {
            slab_phys[online_cores]
        } else {
            extra_dummy_slab_pa
        }
    } else {
        0
    };
    let buddy_cfg = BuddyPodConfig {
        num_cores: online_cores,
        slab_phys: active_slab_phys,
        standalone_rx_dummy_pa,
    };
    #[cfg(feature = "pod-vault")]
    let pv_cfg = {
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
            start_va: live_net_va,
            num_pages: live_net_pages,
        };
        nic_ranges[3] = VmaRange {
            start_va: buf_rx_va,
            num_pages: buf_rx_pages,
        };
        nic_ranges[4] = VmaRange {
            start_va: buf_tx_va,
            num_pages: buf_tx_pages,
        };
        nic_ranges[5] = VmaRange {
            start_va: rxq_va,
            num_pages: rxq_pages,
        };
        nic_ranges[6] = VmaRange {
            start_va: txq_va,
            num_pages: txq_pages,
        };
        nic_ranges[7] = VmaRange {
            start_va: sg_hdrs_va,
            num_pages: sg_hdrs_pages,
        };
        PodVaultConfig {
            vault_page_va,
            nic_unmapped_ranges: nic_ranges,
            num_nic_ranges: 8,
        }
    };
    let (core0_pool_used, max_pool_used) = verify_and_assert_smp_isolation(
        online_cores,
        AP_ARENA_AUDIT_BASE as u64,
        &boot_mmu,
        &acpi_info,
        lapic_mapped,
        &extra_mmio_pages[..extra_mmio_len],
        Some(&buddy_cfg),
        #[cfg(feature = "pod-vault")]
        Some(&pv_cfg),
    );

    //    (7f) Publish `SMP_ENTER_SERVE_LOOP = 1` into `CORE0_CTRL_WRITE_BASE` so all APs
    //         reload their `CR3` (flushing `< 1 MiB` trampoline TLB entries) and enter
    //         M2-certified steady state!
    // SAFETY: `CORE0_CTRL_WRITE_BASE` is mapped `RW- | NX` on Core 0 to `core0_ctrl_pa`.
    unsafe {
        let ctrl_rw = &*(CORE0_CTRL_WRITE_BASE as *const Core0CtrlPage);
        ctrl_rw.smp_enter_serve_loop.store(1, Ordering::Release);
    }
    fence(Ordering::SeqCst);

    #[cfg(not(feature = "pod-vault"))]
    println!(
        "uws: SMP: ",
        online_cores,
        " cores online (active_pairs=",
        final_active_pairs,
        ", pods=",
        online_cores / 2,
        ", mq=",
        nic.mq_negotiated() as u8,
        ", pool=",
        core0_pool_used,
        "/",
        max_pool_used,
        "/128, trampoline=",
        serial::Hex(trampoline_pa),
        " unmapped+zeroed), buddy slabs verified, CR3 isolation verified, ARENA locked R--"
    );
    #[cfg(feature = "pod-vault")]
    println!(
        "uws: SMP: ",
        online_cores,
        " cores online (pod-vault=1, active_pairs=",
        final_active_pairs,
        ", pods=",
        online_cores / 2,
        ", mq=",
        nic.mq_negotiated() as u8,
        ", pool=",
        core0_pool_used,
        "/",
        max_pool_used,
        "/128, trampoline=",
        serial::Hex(trampoline_pa),
        " unmapped+zeroed): Core 0 frontend vault-unmapped, Core 1 pod-vault NIC-unmapped, pod-vault isolation verified, buddy slabs verified, CR3 isolation verified, ARENA locked R--"
    );
}
