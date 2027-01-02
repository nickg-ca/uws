//! Pre-`ExitBootServices` ACPI MADT (`"APIC"`) topology parser, `BootSeedPage`, and
//! Core 0 wait-free seqlock broadcast control page (`Core0CtrlPage`).
//!
//! Strictly public metadata only (**zero secrets**). Fails safe to `num_cores = 1`
//! if ACPI tables are missing, truncated, misaligned, or fail checksum verification.

use core::arch::asm;
use core::ptr::{read_unaligned, write_volatile};
use core::sync::atomic::AtomicU64;

use crate::uefi;

pub const MAX_CORES: usize = 64;
pub const DEFAULT_LAPIC_PHYS_BASE: u64 = 0xfee0_0000;
const IA32_APIC_BASE_MSR: u32 = 0x1b;
const IA32_APIC_BASE_ENABLE: u64 = 1 << 11;
const IA32_APIC_BASE_X2APIC: u64 = 1 << 10;
const IA32_APIC_BASE_ADDR_MASK: u64 = 0x000f_ffff_ffff_f000;

/// Parsed ACPI MADT processor topology (strictly public).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct MadtTopology {
    pub lapic_phys_base: u64,
    pub bsp_apic_id: u32,
    pub num_cores: usize,
    pub apic_ids: [u32; MAX_CORES],
}

impl MadtTopology {
    pub const fn single_core_fallback(lapic_phys_base: u64, bsp_apic_id: u32) -> Self {
        let mut apic_ids = [0u32; MAX_CORES];
        apic_ids[0] = bsp_apic_id;
        Self {
            lapic_phys_base,
            bsp_apic_id,
            num_cores: 1,
            apic_ids,
        }
    }
}

/// Strictly public 4 KiB read-only boot-seed page mapped at `BOOT_SEED_BASE` (`R-- | NX`).
#[repr(C, align(4096))]
pub struct BootSeedPage {
    pub magic: u64,
    pub lapic_phys_base: u64,
    pub bsp_apic_id: u32,
    pub num_cores: u32,
    pub lapic_ticks_per_ms: u32,
    pub lapic_enabled: u32,
    pub apic_ids: [u32; MAX_CORES],
    /// Number of paired 2-core Stage 2 buddy pods (`online_cores / 2`, strictly public).
    pub num_pods: u32,
    pub _pad_buddy: u32,
    /// Per-core contiguous `280 KiB` (`70`-page) buddy slab guest-physical base addresses
    /// (`slab_phys[c]` for `c in 0..online_cores`, `0` otherwise; strictly public, 0 secrets).
    /// S2.2/S2.3 compute `buddy_rx_ct_dma_phys = slab_phys[c ^ 1] + 0x6000`.
    pub slab_phys: [u64; MAX_CORES],
    /// Public NIC MAC address written by Core 0 before locking `BOOT_SEED_BASE` `R-- | NX`,
    /// allowing Vault Cores `2p + 1` (which unmap `LIVE_NET` and `LIVE_NIC` under
    /// `--features pod-vault`) to tag ephemeral DRBG draws without NIC memory access.
    pub nic_mac: [u8; 6],
    pub _pad_mac: [u8; 2],
}

pub const BOOT_SEED_MAGIC: u64 = 0x5557_5342_5345_4544; // "UWSBSEED"

const _: () = assert!(core::mem::size_of::<BootSeedPage>() <= uws_mmu::PAGE_SIZE);

/// Strictly public 4 KiB Core 0 wait-free seqlock broadcast page:
/// - Mapped `R-- | NX` at `CORE0_CTRL_READ_BASE` (`0x1_6000_5000`) on all cores.
/// - Mapped `RW- | NX` at `CORE0_CTRL_WRITE_BASE` (`0x1_6000_6000`) on Core 0 only.
///
/// **Zero secrets.** Contains only public wall-clock/epoch/addressing state.
#[repr(C, align(4096))]
pub struct Core0CtrlPage {
    /// Even/odd seqlock sequence counter (`odd` = write in progress, `even` = stable snapshot).
    pub seq: AtomicU64,
    pub unix_secs: u64,
    pub uptime_ms: u64,
    pub stek_epoch: u64,
    pub syn_cookie_epoch: u32,
    pub ip: [u8; 4],
    pub subnet_mask: [u8; 4],
    pub router: [u8; 4],
    pub router_mac: [u8; 6],
    pub router_mac_known: u8,
    pub phase: u8,
    pub ipv6_addr: [u8; 16],
    pub ipv6_router_ll: [u8; 16],
    pub ipv6_router_mac: [u8; 6],
    pub ipv6_prefix_len: u8,
    /// Bit 0 = `addr_valid`, bit 1 = `router_known`.
    pub ipv6_flags: u8,
    pub ipv6_phase: u8,
    pub _pad: [u8; 5],
    /// Published `1` by Core 0 after `ARENA` is locked `R--` and `verify_smp_arenas_isolated_exec`
    /// succeeds; APs spin-wait on `CORE0_CTRL_READ_BASE` until this becomes `1`.
    pub smp_enter_serve_loop: AtomicU64,
    /// Per-AP boot ack slot written `1` by each AP `c` into its OWN isolated writable dummy page
    /// (`CORE0_CTRL_WRITE_BASE` -> `ap_dummy_ctrl_write_pa[c]`), polled by Core 0 via
    /// `BOOT_SCRATCH_BASE` (never shared writable across cores, preserving `(I-4)`).
    pub ap_boot_ack: AtomicU64,
}

const _: () = assert!(core::mem::size_of::<Core0CtrlPage>() <= uws_mmu::PAGE_SIZE);

/// Pre-EBS physical page addresses & parsed MADT topology returned before `ExitBootServices`.
#[derive(Clone, Copy)]
pub struct PreEbsAcpiInfo {
    pub topology: MadtTopology,
    pub boot_seed_pa: u64,
    pub core0_ctrl_pa: u64,
    pub acpi_ok: bool,
    pub pages_ok: bool,
}

#[inline]
fn rdmsr_apic_base() -> Option<u64> {
    let max_leaf: u32;
    let edx1: u32;
    // SAFETY: `cpuid` leaves 0 and 1 are architectural on x86_64; `rbx` is saved/restored.
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov eax, 0",
            "cpuid",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            out("eax") max_leaf,
            out("ecx") _,
            out("edx") _,
            options(nomem, nostack, preserves_flags)
        );
        if max_leaf < 1 {
            return None;
        }
        asm!(
            "mov {tmp}, rbx",
            "mov eax, 1",
            "cpuid",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            out("eax") _,
            out("ecx") _,
            out("edx") edx1,
            options(nomem, nostack, preserves_flags)
        );
    }
    // CPUID.01H:EDX[9] = On-chip APIC, EDX[5] = MSR support.
    if (edx1 & (1 << 9)) == 0 || (edx1 & (1 << 5)) == 0 {
        return None;
    }
    let lo: u32;
    let hi: u32;
    // SAFETY: CPUID confirmed APIC + MSR presence; `IA32_APIC_BASE` (0x1B) is architectural.
    unsafe {
        asm!(
            "rdmsr",
            in("ecx") IA32_APIC_BASE_MSR,
            out("eax") lo,
            out("edx") hi,
            options(nomem, nostack, preserves_flags)
        );
    }
    Some(((hi as u64) << 32) | (lo as u64))
}

#[inline]
fn cpuid_initial_apic_id() -> u32 {
    let ebx1: u32;
    // SAFETY: CPUID leaf 1 is architectural on x86_64; `rbx` is saved/restored.
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov eax, 1",
            "cpuid",
            "mov {ebx_out:e}, ebx",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            ebx_out = out(reg) ebx1,
            out("eax") _,
            out("ecx") _,
            out("edx") _,
            options(nomem, nostack, preserves_flags)
        );
    }
    ebx1 >> 24
}

#[inline]
fn acpi_checksum_ok(bytes: &[u8]) -> bool {
    let mut sum: u8 = 0;
    for &b in bytes {
        sum = sum.wrapping_add(b);
    }
    sum == 0
}

#[inline]
unsafe fn slice_from_pa<'a>(addr: u64, len: usize) -> Option<&'a [u8]> {
    if addr == 0 || len == 0 || addr > (u64::MAX - (len as u64)) {
        return None;
    }
    // Reject addresses above canonical 48-bit lower half or clearly invalid tiny addresses.
    if addr < 0x1000 || addr + (len as u64) >= uws_mmu::CANONICAL_LOWER_LIMIT {
        return None;
    }
    // SAFETY: caller only invokes this pre-ExitBootServices under UEFI's identity map
    // on firmware-advertised ACPI table addresses after signature/length checks.
    Some(unsafe { core::slice::from_raw_parts(addr as *const u8, len) })
}

#[inline]
fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let sub = bytes.get(off..off + 4)?;
    Some(u32::from_le_bytes([sub[0], sub[1], sub[2], sub[3]]))
}

#[inline]
fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let sub = bytes.get(off..off + 8)?;
    Some(u64::from_le_bytes([
        sub[0], sub[1], sub[2], sub[3], sub[4], sub[5], sub[6], sub[7],
    ]))
}

fn find_rsdp(st: &uefi::SystemTable) -> Option<u64> {
    if st.configuration_table.is_null() || st.number_of_table_entries == 0 {
        return None;
    }
    let count = st.number_of_table_entries.min(1024);
    let mut v1_rsdp: Option<u64> = None;
    for i in 0..count {
        // SAFETY: `st.configuration_table` holds `number_of_table_entries` entries pre-EBS.
        let entry = unsafe { read_unaligned(st.configuration_table.add(i)) };
        let pa = entry.vendor_table as u64;
        if pa == 0 {
            continue;
        }
        if entry.vendor_guid == uefi::ACPI_20_TABLE_GUID {
            return Some(pa);
        }
        if entry.vendor_guid == uefi::ACPI_TABLE_GUID && v1_rsdp.is_none() {
            v1_rsdp = Some(pa);
        }
    }
    v1_rsdp
}

fn parse_madt(madt_pa: u64, msr_lapic_base: u64, bsp_apic_id: u32) -> Option<MadtTopology> {
    // SAFETY: pre-EBS UEFI identity map. Read 36-byte SDT header first.
    let hdr = unsafe { slice_from_pa(madt_pa, 36)? };
    if &hdr[0..4] != b"APIC" {
        return None;
    }
    let total_len = read_u32_le(hdr, 4)? as usize;
    if !(44..=65_536).contains(&total_len) {
        return None;
    }
    // SAFETY: `total_len` validated in `44..=65_536`.
    let madt = unsafe { slice_from_pa(madt_pa, total_len)? };
    if !acpi_checksum_ok(madt) {
        return None;
    }
    let mut lapic_base = read_u32_le(madt, 36)? as u64;
    if lapic_base == 0 || (lapic_base & 0xfff) != 0 {
        lapic_base = msr_lapic_base;
    } else if msr_lapic_base != 0 && lapic_base != msr_lapic_base {
        // Prefer IA32_APIC_BASE MSR if it disagrees with MADT; fail safe if unaligned.
        lapic_base = msr_lapic_base;
    }

    let mut topo = MadtTopology::single_core_fallback(lapic_base, bsp_apic_id);
    let mut off = 44usize;
    while off + 2 <= total_len {
        let entry_type = madt[off];
        let entry_len = madt[off + 1] as usize;
        if entry_len < 2 || off + entry_len > total_len {
            break;
        }
        let mut apic_id_opt: Option<u32> = None;
        if entry_type == 0 && entry_len >= 8 {
            // Processor Local APIC (Type 0)
            let apic_id = madt[off + 3] as u32;
            let flags = read_u32_le(madt, off + 4).unwrap_or(0);
            // bit 0 = Processor Enabled, bit 1 = Online Capable
            if (flags & 0x3) != 0 {
                apic_id_opt = Some(apic_id);
            }
        } else if entry_type == 9 && entry_len >= 16 {
            // Processor Local x2APIC (Type 9)
            let x2_id = read_u32_le(madt, off + 4).unwrap_or(u32::MAX);
            let flags = read_u32_le(madt, off + 8).unwrap_or(0);
            if (flags & 0x3) != 0 && x2_id != u32::MAX {
                apic_id_opt = Some(x2_id);
            }
        }
        if let Some(aid) = apic_id_opt
            && aid != bsp_apic_id
            && topo.num_cores < MAX_CORES
        {
            let mut dup = false;
            for k in 0..topo.num_cores {
                if topo.apic_ids[k] == aid {
                    dup = true;
                    break;
                }
            }
            if !dup {
                topo.apic_ids[topo.num_cores] = aid;
                topo.num_cores += 1;
            }
        }
        off += entry_len;
    }
    Some(topo)
}

fn find_madt_pa(rsdp_pa: u64) -> Option<u64> {
    // SAFETY: pre-EBS UEFI identity map; ACPI 1.0 RSDP is 20 bytes.
    let rsdp_v1 = unsafe { slice_from_pa(rsdp_pa, 20)? };
    if &rsdp_v1[0..8] != b"RSD PTR " || !acpi_checksum_ok(rsdp_v1) {
        return None;
    }
    let rev = rsdp_v1[15];
    if rev >= 2 {
        // SAFETY: ACPI 2.0+ RSDP extended header is at least 36 bytes.
        if let Some(rsdp_v2) = unsafe { slice_from_pa(rsdp_pa, 36) } {
            let len = read_u32_le(rsdp_v2, 20).unwrap_or(0) as usize;
            if (36..=256).contains(&len)
                && let Some(full) = unsafe { slice_from_pa(rsdp_pa, len) }
                && acpi_checksum_ok(full)
                && let Some(xsdt_pa) = read_u64_le(full, 24)
                && let Some(xsdt_hdr) = unsafe { slice_from_pa(xsdt_pa, 36) }
                && &xsdt_hdr[0..4] == b"XSDT"
                && let Some(xlen) = read_u32_le(xsdt_hdr, 4).map(|v| v as usize)
                && (36..=65_536).contains(&xlen)
                && ((xlen - 36) & 7) == 0
                && let Some(xsdt) = unsafe { slice_from_pa(xsdt_pa, xlen) }
                && acpi_checksum_ok(xsdt)
            {
                let mut off = 36usize;
                while off + 8 <= xlen {
                    if let Some(tbl_pa) = read_u64_le(xsdt, off)
                        && let Some(thdr) = unsafe { slice_from_pa(tbl_pa, 4) }
                        && &thdr[0..4] == b"APIC"
                    {
                        return Some(tbl_pa);
                    }
                    off += 8;
                }
            }
        }
    }

    // Fallback to ACPI 1.0 RSDT (32-bit pointers).
    let rsdt_pa = read_u32_le(rsdp_v1, 16)? as u64;
    // SAFETY: pre-EBS UEFI identity map.
    let rsdt_hdr = unsafe { slice_from_pa(rsdt_pa, 36)? };
    if &rsdt_hdr[0..4] != b"RSDT" {
        return None;
    }
    let rlen = read_u32_le(rsdt_hdr, 4)? as usize;
    if !(36..=65_536).contains(&rlen) || ((rlen - 36) & 3) != 0 {
        return None;
    }
    // SAFETY: `rlen` validated.
    let rsdt = unsafe { slice_from_pa(rsdt_pa, rlen)? };
    if !acpi_checksum_ok(rsdt) {
        return None;
    }
    let mut off = 36usize;
    while off + 4 <= rlen {
        if let Some(tbl_pa) = read_u32_le(rsdt, off).map(|v| v as u64)
            && let Some(thdr) = unsafe { slice_from_pa(tbl_pa, 4) }
            && &thdr[0..4] == b"APIC"
        {
            return Some(tbl_pa);
        }
        off += 4;
    }
    None
}

unsafe fn alloc_zeroed_4k_page(bs: &uefi::BootServices) -> Option<u64> {
    let mut pa: u64 = 0;
    // SAFETY: called strictly pre-ExitBootServices via firmware BootServices::allocate_pages.
    let status =
        unsafe { (bs.allocate_pages)(uefi::ALLOCATE_ANY_PAGES, uefi::LOADER_DATA, 1, &mut pa) };
    if status != uefi::SUCCESS || pa == 0 || (pa & 0xfff) != 0 {
        return None;
    }
    let ptr = pa as *mut u8;
    for i in 0..uws_mmu::PAGE_SIZE {
        // SAFETY: `pa` is a freshly allocated 4 KiB page under UEFI identity map.
        unsafe { write_volatile(ptr.add(i), 0) };
    }
    Some(pa)
}

/// Synchronously parse ACPI MADT and allocate `boot_seed_pa` + `core0_ctrl_pa` BEFORE
/// `ExitBootServices`. Never panics; falls back safely to `num_cores = 1` on missing/corrupt ACPI.
pub fn parse_acpi_and_alloc_pages_pre_ebs(st: &uefi::SystemTable) -> PreEbsAcpiInfo {
    let msr_val = rdmsr_apic_base().unwrap_or(0);
    let msr_lapic_base =
        if (msr_val & IA32_APIC_BASE_ENABLE) != 0 && (msr_val & IA32_APIC_BASE_X2APIC) == 0 {
            let base = msr_val & IA32_APIC_BASE_ADDR_MASK;
            if base != 0 && (base & 0xfff) == 0 {
                base
            } else {
                DEFAULT_LAPIC_PHYS_BASE
            }
        } else {
            DEFAULT_LAPIC_PHYS_BASE
        };
    let bsp_apic_id = cpuid_initial_apic_id();

    let (topology, acpi_ok) = find_rsdp(st)
        .and_then(find_madt_pa)
        .and_then(|madt_pa| parse_madt(madt_pa, msr_lapic_base, bsp_apic_id))
        .map(|t| (t, true))
        .unwrap_or((
            MadtTopology::single_core_fallback(msr_lapic_base, bsp_apic_id),
            false,
        ));

    // SAFETY: caller guarantees `st.boot_services` is valid pre-ExitBootServices.
    let bs = unsafe { &*st.boot_services };
    let boot_seed_pa = unsafe { alloc_zeroed_4k_page(bs) }.unwrap_or(0);
    let core0_ctrl_pa = unsafe { alloc_zeroed_4k_page(bs) }.unwrap_or(0);
    let pages_ok = boot_seed_pa != 0 && core0_ctrl_pa != 0 && boot_seed_pa != core0_ctrl_pa;

    if pages_ok {
        // Populate initial strictly-public `BootSeedPage` (timer count filled later after calibration).
        // SAFETY: `boot_seed_pa` is a freshly allocated, zeroed, 4 KiB-aligned page under UEFI identity map.
        unsafe {
            let seed = &mut *(boot_seed_pa as *mut BootSeedPage);
            seed.magic = BOOT_SEED_MAGIC;
            seed.lapic_phys_base = topology.lapic_phys_base;
            seed.bsp_apic_id = topology.bsp_apic_id;
            seed.num_cores = topology.num_cores as u32;
            seed.lapic_ticks_per_ms = 0;
            seed.lapic_enabled = 0;
            seed.apic_ids = topology.apic_ids;
            seed.num_pods = 0;
            seed._pad_buddy = 0;
            seed.slab_phys = [0u64; MAX_CORES];
        }
    }

    PreEbsAcpiInfo {
        topology,
        boot_seed_pa,
        core0_ctrl_pa,
        acpi_ok,
        pages_ok,
    }
}
