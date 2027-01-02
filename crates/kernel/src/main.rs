//! uws kernel entry point.
//!
//! Boot & steady-state overview:
//! * Boot as a UEFI application, leave boot services, bring up COM1;
//! * Validate the embedded content table with the verified parser;
//! * Run the verified HTTP/1.1 + TCP + TLS 1.3 + `UWSTLS02` self-tests against the embedded content;
//! * Initialize the 1000 Hz PIT timer interrupt for `HLT`-based idle sleep;
//! * Discover and initialize `virtio-net` (Modern Virtio 1.0 or Legacy I/O);
//! * Run the verified `uws-net` + `uws-http` + `uws-tls` stack: acquire an IPv4 lease via
//!   DHCP, resolve the default gateway, respond to ARP and ICMPv4 Echo, sync the `UWSTLS02`
//!   certificate bundle from GCP Secret Manager (on GCE), and serve pre-compressed static
//!   content over TLS 1.3 HTTPS on TCP port 443.

#![no_std]
#![no_main]

mod acpi;
mod arch;
mod client;
mod mmu;
mod pci;
mod self_test;
mod serial;
mod serve;
mod smp;
mod uefi;
mod virtio_net;

use core::arch::{asm, global_asm};
use core::mem::MaybeUninit;
use core::panic::PanicInfo;
use core::ptr::addr_of_mut;

use uws_content_format::Content;

use crate::serial::Serial;
use crate::virtio_net::VirtioNet;

pub use serve::scrub_live_secrets;
pub(crate) use serve::{fatal_boot_sync_abort, rotate_tls_ephemeral_if_needed};

/// The content table, 8-byte aligned so the blob can be read in place.
/// Kept in `main.rs` so the linker symbol (`7CONTENT0`) stays unchanged.
#[repr(C, align(8))]
struct Aligned<T: ?Sized>(T);
static CONTENT: &Aligned<[u8]> =
    &Aligned(*include_bytes!(concat!(env!("OUT_DIR"), "/content.bin")));

/// Build-time Git commit revision (`12`-hex-char SHA, plus `-dirty` if modified),
/// printed on COM1 at boot and published to GCE Guest Attribute `uws/git_rev`.
pub(crate) const GIT_REV: &str = match option_env!("UWS_GIT_REV") {
    Some(s) if !s.is_empty() => s,
    _ => "unknown",
};
const _: () = assert!(
    GIT_REV.len() <= 128,
    "UWS_GIT_REV exceeds 128-byte Verus requires bound"
);

/// Buffer for the UEFI memory map (lives in .bss, 4 KiB-aligned so AP `CR3[c]` unmaps it cleanly).
const MMAP_BUF_LEN: usize = 64 * 1024;
#[repr(C, align(4096))]
struct MmapBuf([u8; MMAP_BUF_LEN]);
static mut MMAP_BUF: MmapBuf = MmapBuf([0; MMAP_BUF_LEN]);

#[inline]
pub(crate) fn mmap_buf_vma() -> usize {
    core::ptr::addr_of!(MMAP_BUF) as usize
}

#[inline]
pub(crate) fn mmap_buf_pages() -> usize {
    MMAP_BUF_LEN / uws_mmu::PAGE_SIZE
}

#[derive(Default)]
struct MemorySummary {
    usable_bytes: u64,
    regions: usize,
    map_size: usize,
    desc_size: usize,
}

#[repr(C, align(16))]
pub(crate) struct AlignedBss16<T>(pub(crate) T);
pub(crate) static mut LIVE_NIC: AlignedBss16<MaybeUninit<VirtioNet>> =
    AlignedBss16(MaybeUninit::zeroed());
static mut LIVE_CONTENT: AlignedBss16<MaybeUninit<Content<'static>>> =
    AlignedBss16(MaybeUninit::zeroed());

const KERNEL_STACK_TOP_OFFSET: usize = uws_mmu::PAGE_SIZE + 128 * uws_mmu::PAGE_SIZE;
const _: () = {
    assert!(KERNEL_STACK_TOP_OFFSET == 528_384);
    assert!(
        core::mem::size_of::<mmu::GuardedKernelStack>() - 2 * uws_mmu::PAGE_SIZE
            == KERNEL_STACK_TOP_OFFSET
    );
};

#[cfg(not(feature = "pod-vault"))]
global_asm!(
    ".global uws_post_ebs_enter_run_network",
    "uws_post_ebs_enter_run_network:",
    "cli",
    "cld",
    "lea rsp, [rip + {kstack} + 528384]",
    "lea rcx, [rip + {live_nic}]",
    "lea rdx, [rip + {live_content}]",
    "call {run_network}",
    "ud2",
    ".global uws_enter_serve_loop",
    "uws_enter_serve_loop:",
    "cli",
    "cld",
    "mov r8, rcx",
    "lea rsp, [rip + {kstack} + 528384]",
    "lea rcx, [rip + {live_nic}]",
    "lea rdx, [rip + {live_content}]",
    "call {serve_loop}",
    "ud2",
    ".global uws_ap_enter_serve_loop",
    "uws_ap_enter_serve_loop:",
    "cli",
    "cld",
    "lea rsp, [rip + {kstack} + 528384]",
    "lea rcx, [rip + {live_nic}]",
    "lea rdx, [rip + {live_content}]",
    // Pass `not_after_unix = 0` on APs: safe because only Core 0 runs the GCE heartbeat that reads `not_after_unix`.
    "xor r8d, r8d",
    "call {serve_loop}",
    "ud2",
    kstack = sym mmu::KERNEL_STACK,
    live_nic = sym LIVE_NIC,
    live_content = sym LIVE_CONTENT,
    run_network = sym serve::run_network,
    serve_loop = sym serve::serve_loop,
);

#[cfg(feature = "pod-vault")]
global_asm!(
    ".global uws_post_ebs_enter_run_network",
    "uws_post_ebs_enter_run_network:",
    "cli",
    "cld",
    "lea rsp, [rip + {kstack} + 528384]",
    "lea rcx, [rip + {live_nic}]",
    "lea rdx, [rip + {live_content}]",
    "call {run_network}",
    "ud2",
    ".global uws_enter_frontend_serve_loop",
    "uws_enter_frontend_serve_loop:",
    "cli",
    "cld",
    "mov r8, rcx",
    "lea rsp, [rip + {kstack} + 528384]",
    "lea rcx, [rip + {live_nic}]",
    "lea rdx, [rip + {live_content}]",
    "call {frontend_serve_loop}",
    "ud2",
    ".global uws_ap_enter_frontend_serve_loop",
    "uws_ap_enter_frontend_serve_loop:",
    "cli",
    "cld",
    "lea rsp, [rip + {kstack} + 528384]",
    "lea rcx, [rip + {live_nic}]",
    "lea rdx, [rip + {live_content}]",
    "xor r8d, r8d",
    "call {frontend_serve_loop}",
    "ud2",
    ".global uws_ap_enter_pod_vault_loop",
    "uws_ap_enter_pod_vault_loop:",
    "cli",
    "cld",
    "lea rsp, [rip + {kstack} + 528384]",
    "lea rcx, [rip + {live_content}]",
    "call {pod_vault_worker_loop}",
    "ud2",
    kstack = sym mmu::KERNEL_STACK,
    live_nic = sym LIVE_NIC,
    live_content = sym LIVE_CONTENT,
    run_network = sym serve::run_network,
    frontend_serve_loop = sym serve::frontend_serve_loop,
    pod_vault_worker_loop = sym serve::pod_vault_worker_loop,
);

unsafe extern "C" {
    fn uws_post_ebs_enter_run_network() -> !;
    #[cfg(not(feature = "pod-vault"))]
    fn uws_enter_serve_loop(not_after_unix: u64) -> !;
    #[cfg(not(feature = "pod-vault"))]
    pub(crate) fn uws_ap_enter_serve_loop() -> !;
    #[cfg(feature = "pod-vault")]
    fn uws_enter_frontend_serve_loop(not_after_unix: u64) -> !;
    #[cfg(feature = "pod-vault")]
    pub(crate) fn uws_ap_enter_frontend_serve_loop() -> !;
    #[cfg(feature = "pod-vault")]
    pub(crate) fn uws_ap_enter_pod_vault_loop() -> !;
}

/// Stage `nic` and `content` into `.bss` (`LIVE_NIC` / `LIVE_CONTENT`) after re-verifying
/// `nic.notify_base() == MMIO_NOTIFY_BASE` and `nic.isr_base() == MMIO_ISR_BASE`
/// (aborting via `fatal_boot_sync_abort` on mismatch).
#[inline(never)]
pub(crate) extern "C" fn post_ebs_stage_handoff(nic: &VirtioNet, content: &Content<'static>) {
    if nic.notify_base() != uws_mmu::MMIO_NOTIFY_BASE || nic.isr_base() != uws_mmu::MMIO_ISR_BASE {
        fatal_boot_sync_abort();
    }
    // SAFETY: single-threaded post-ExitBootServices handoff; `LIVE_NIC` and `LIVE_CONTENT` are
    // 16-byte-aligned statics in mapped `RW-` `.bss`, disjoint from `nic` and `content`.
    unsafe {
        core::ptr::copy_nonoverlapping(
            nic as *const VirtioNet,
            (*addr_of_mut!(LIVE_NIC)).0.as_mut_ptr(),
            1,
        );
        core::ptr::copy_nonoverlapping(
            content as *const Content<'static>,
            (*addr_of_mut!(LIVE_CONTENT)).0.as_mut_ptr(),
            1,
        );
    }
}

const fn build_raw_origin_verify_token() -> (bool, [u8; 64]) {
    match option_env!("UWS_ORIGIN_VERIFY_TOKEN") {
        None => (false, [0u8; 64]),
        Some(s) => {
            let b = s.as_bytes();
            if b.is_empty() {
                return (false, [0u8; 64]);
            }
            assert!(
                b.len() == 64,
                "UWS_ORIGIN_VERIFY_TOKEN must be empty or exactly 64 ASCII bytes"
            );
            let mut tok = [0u8; 64];
            let mut i = 0;
            while i < 64 {
                tok[i] = b[i];
                i += 1;
            }
            (true, tok)
        }
    }
}

const ORIGIN_VERIFY_TOKEN_INIT: (bool, [u8; 64]) = build_raw_origin_verify_token();

#[used]
#[unsafe(no_mangle)]
pub(crate) static RAW_ORIGIN_VERIFY_TOKEN: [u8; 64] = ORIGIN_VERIFY_TOKEN_INIT.1;

#[used]
#[unsafe(no_mangle)]
static HAS_ORIGIN_VERIFY_TOKEN: u8 = ORIGIN_VERIFY_TOKEN_INIT.0 as u8;

pub(crate) fn parse_origin_verify_token() -> Option<[u8; 64]> {
    // SAFETY: `HAS_ORIGIN_VERIFY_TOKEN` and `RAW_ORIGIN_VERIFY_TOKEN` are immutable `.rdata` statics;
    // `read_volatile` prevents LTO from constant-folding secret token bytes into `.text` immediates.
    let has_tok = unsafe { core::ptr::read_volatile(&raw const HAS_ORIGIN_VERIFY_TOKEN) };
    if has_tok != 0 {
        let mut tok = [0u8; 64];
        let src = &raw const RAW_ORIGIN_VERIFY_TOKEN as *const u8;
        let mut i = 0;
        while i < 64 {
            // SAFETY: `i < 64` is in bounds of the 64-byte `RAW_ORIGIN_VERIFY_TOKEN` static.
            tok[i] = unsafe { core::ptr::read_volatile(src.add(i)) };
            i += 1;
        }
        Some(tok)
    } else {
        None
    }
}

static mut PRE_EBS_ACPI: acpi::PreEbsAcpiInfo = acpi::PreEbsAcpiInfo {
    topology: acpi::MadtTopology::single_core_fallback(acpi::DEFAULT_LAPIC_PHYS_BASE, 0),
    boot_seed_pa: 0,
    core0_ctrl_pa: 0,
    acpi_ok: false,
    pages_ok: false,
};
static mut PRE_EBS_MMAP_SIZE: usize = 0;
static mut PRE_EBS_DESC_SIZE: usize = 0;

#[allow(clippy::not_unsafe_ptr_arg_deref)]
#[unsafe(no_mangle)]
pub extern "efiapi" fn efi_main(image: uefi::Handle, st: *const uefi::SystemTable) -> uefi::Status {
    Serial::init();
    println!();
    println!(
        "uws ",
        env!("CARGO_PKG_VERSION"),
        " (",
        GIT_REV,
        ") booting"
    );

    // Parse ACPI MADT & allocate strictly public `BootSeedPage` + `Core0CtrlPage`
    // synchronously BEFORE `ExitBootServices`.
    // SAFETY: firmware provides a valid SystemTable pre-ExitBootServices.
    let acpi_info = acpi::parse_acpi_and_alloc_pages_pre_ebs(unsafe { &*st });
    // SAFETY: single-threaded pre-ExitBootServices initialization.
    unsafe { PRE_EBS_ACPI = acpi_info };

    let mem = exit_boot_services(image, st);
    // SAFETY: single-threaded post-ExitBootServices before switching to `kernel_post_ebs`.
    unsafe {
        PRE_EBS_MMAP_SIZE = mem.map_size;
        PRE_EBS_DESC_SIZE = mem.desc_size;
    }
    let stack_top = mmu::kernel_stack_top();
    // SAFETY: post-ExitBootServices, single-threaded ring 0; `stack_top` is 4096-byte
    // aligned in `.bss`, and `call` pushes an 8-byte return address as required by `sysv64`.
    unsafe {
        asm!(
            "cli",
            "mov rsp, {stack_top}",
            "xor ebp, ebp",
            "call {entry}",
            "ud2",
            stack_top = in(reg) stack_top,
            entry = sym kernel_post_ebs,
            in("rdi") mem.usable_bytes,
            in("rsi") mem.regions,
            options(noreturn)
        );
    }
}

extern "sysv64" fn kernel_post_ebs(usable_bytes: u64, regions: usize) -> ! {
    println!(
        "uws: boot services exited; ",
        usable_bytes >> 20,
        " MiB usable in ",
        regions,
        " regions (switched to 512 KiB kernel stack)"
    );

    arch::init_gdt_tss_and_exceptions();
    println!("uws: GDT/TSS (IST1=#DF) + IDT[0..31] exception gates active");

    mmu::init_kernel_page_tables(efi_main as *const () as usize, &CONTENT.0);

    // SAFETY: single-threaded post-EBS boot; `PRE_EBS_ACPI` was written once in `efi_main`.
    let acpi_info = unsafe { PRE_EBS_ACPI };
    let lapic_mapped = mmu::map_fixed_vma_page(
        uws_mmu::MMIO_LAPIC_BASE,
        acpi_info.topology.lapic_phys_base,
        true,
        true,
    );
    let ctrl_mapped = acpi_info.pages_ok
        && mmu::map_fixed_vma_page(
            uws_mmu::CORE0_CTRL_READ_BASE,
            acpi_info.core0_ctrl_pa,
            false,
            false,
        )
        && mmu::map_fixed_vma_page(
            uws_mmu::CORE0_CTRL_WRITE_BASE,
            acpi_info.core0_ctrl_pa,
            true,
            false,
        );
    serve::set_core0_ctrl_active(ctrl_mapped);
    let seed_rw_mapped = acpi_info.pages_ok
        && mmu::map_fixed_vma_page(uws_mmu::BOOT_SEED_BASE, acpi_info.boot_seed_pa, true, false);
    println!(
        "uws: ACPI MADT ok=",
        acpi_info.acpi_ok as u8,
        " cores=",
        acpi_info.topology.num_cores,
        " bsp_apic_id=",
        acpi_info.topology.bsp_apic_id,
        " lapic=",
        serial::Hex(acpi_info.topology.lapic_phys_base),
        " ctrl_mapped=",
        ctrl_mapped as u8
    );

    let _ = arch::init_cpu_rng_caps();
    let simd_caps = arch::init_cpu_simd_caps();
    println!(
        "uws: CPU SIMD caps: bmi2+adx=",
        (simd_caps & arch::SIMD_CAP_BMI2_ADX) != 0,
        " aesni+pclmul=",
        (simd_caps & arch::SIMD_CAP_AESNI_PCLMUL) != 0,
        " avx2=",
        (simd_caps & arch::SIMD_CAP_AVX2) != 0,
        " mxcsr=0x1f80"
    );

    match arch::enable_hardware_doit() {
        arch::DoitStatus::Enabled => {
            println!(
                "uws: hardware DOIT enabled (IA32_ARCH_CAPABILITIES[12]=1, IA32_UARCH_MISC_CTL[0]=1)"
            );
        }
        arch::DoitStatus::DoitmNotEnumerated => {
            println!("uws: hardware DOIT not enumerated by IA32_ARCH_CAPABILITIES[12]");
        }
        arch::DoitStatus::NoArchCapabilities => {
            println!(
                "uws: IA32_ARCH_CAPABILITIES not enumerated by CPUID.(7,0):EDX[29]; hardware DOIT unavailable"
            );
        }
    }

    let spec_mask = arch::enable_spec_ctrl();
    if spec_mask != 0 {
        println!(
            "uws: IA32_SPEC_CTRL enabled (mask=",
            serial::Hex(spec_mask as u64),
            ": IBRS=",
            spec_mask & 1,
            " STIBP=",
            (spec_mask >> 1) & 1,
            " SSBD=",
            (spec_mask >> 2) & 1,
            ")"
        );
    } else {
        println!("uws: IA32_SPEC_CTRL not enumerated by CPUID.(7,0):EDX");
    }

    let boot_unix = arch::unix_time_secs();
    println!("uws: CMOS RTC UTC clock: ", boot_unix, " unix_secs");

    let content = self_test::self_test_content(&CONTENT.0);
    self_test::self_test_http_tcp(&content);
    self_test::self_test_ipv6(&content);
    self_test::self_test_drbg();
    self_test::self_test_aead_simd(simd_caps);
    self_test::self_test_hs_simd(simd_caps);

    let (lapic_enabled, lapic_ticks_per_ms) = arch::init_timer_interrupt(lapic_mapped);
    if seed_rw_mapped {
        // SAFETY: `BOOT_SEED_BASE` stays temporarily mapped `RW- | NX` on single-threaded Core 0
        // until `smp::bring_up_aps` records public buddy slab topology (`num_pods`, `slab_phys`)
        // and locks `BOOT_SEED_BASE` strictly `R-- | NX` before SIPI / `ARENA` lock-down.
        unsafe {
            let seed = &mut *(uws_mmu::BOOT_SEED_BASE as *mut acpi::BootSeedPage);
            seed.lapic_ticks_per_ms = lapic_ticks_per_ms;
            seed.lapic_enabled = lapic_enabled as u32;
        }
    }
    println!(
        "uws: timer active: lapic=",
        lapic_enabled as u8, " ticks_per_ms=", lapic_ticks_per_ms
    );
    let nic =
        VirtioNet::init(acpi_info.topology.bsp_apic_id).expect("no virtio-net PCI device found");
    println!(
        "uws: virtio-net cap: max_pairs=",
        nic.max_virtqueue_pairs(),
        " mq=",
        nic.mq_negotiated() as u8,
        " ctrlq=",
        nic.ctrlq_idx(),
        " msix=",
        nic.msix_enabled() as u8
    );
    println!(
        "uws: MAC ",
        serial::Hex02(nic.mac[0]),
        ":",
        serial::Hex02(nic.mac[1]),
        ":",
        serial::Hex02(nic.mac[2]),
        ":",
        serial::Hex02(nic.mac[3]),
        ":",
        serial::Hex02(nic.mac[4]),
        ":",
        serial::Hex02(nic.mac[5])
    );

    // [H-1]: verify `LIVE_NIC.transport.notify_base` equals fixed `MMIO_NOTIFY_BASE` (RW- | NX)
    // and `LIVE_NIC.transport.isr_base` equals fixed `MMIO_ISR_BASE` (R-- | NX) before entering
    // `run_network` / `serve_loop`.
    mmu::assert_notify_page_mapped(nic.notify_base());
    mmu::assert_isr_page_mapped(nic.isr_base());

    post_ebs_stage_handoff(&nic, &content);
    // Keep unified `uws_post_ebs_enter_run_network -> run_network` linked in `.text` for
    // M2 (`boot_phase` + `serve_loop`) and M3 (`check_boot_to_serve_layout_compatibility`)
    // without executing it directly at runtime (Core 0 executes `boot_phase` -> `smp::bring_up_aps`
    // -> `uws_enter_serve_loop -> serve_loop`).
    if core::hint::black_box(false) {
        // SAFETY: unreachable (`black_box(false)`).
        unsafe { uws_post_ebs_enter_run_network() }
    }
    // 1. Run M2-certified `boot_phase` on Core 0 with `curr_queue_pairs == 1`.
    // SAFETY: `post_ebs_stage_handoff` initialized `LIVE_NIC` and `LIVE_CONTENT`.
    let not_after_unix = unsafe {
        let live_nic = (*addr_of_mut!(LIVE_NIC)).0.assume_init_mut();
        let live_content = (*addr_of_mut!(LIVE_CONTENT)).0.assume_init_ref();
        serve::boot_phase(live_nic, live_content)
    };
    // 2. Clone hydrated `.data`/`.bss` to APs, boot APs via SIPI, lock `ARENA` `R--`,
    //    verify `verify_smp_arenas_isolated_exec`, and publish `SMP_ENTER_SERVE_LOOP = 1`.
    // SAFETY: single-threaded Core 0 post-`boot_phase`; `LIVE_NIC` & `PRE_EBS_*` initialized.
    unsafe {
        let live_nic = (*addr_of_mut!(LIVE_NIC)).0.assume_init_mut();
        let map_size = PRE_EBS_MMAP_SIZE;
        let desc_size = PRE_EBS_DESC_SIZE;
        smp::bring_up_aps(
            live_nic,
            acpi_info,
            lapic_mapped,
            seed_rw_mapped,
            map_size,
            desc_size,
        );
    }
    // 3. Enter M2/M3-certified serve loop with full 512 KiB stack.
    // SAFETY: `ARENA` locked `R--`, hardware MMU isolation verified, `LIVE_NIC` &
    // `LIVE_CONTENT` initialized.
    #[cfg(not(feature = "pod-vault"))]
    unsafe {
        uws_enter_serve_loop(not_after_unix)
    }
    #[cfg(feature = "pod-vault")]
    unsafe {
        uws_enter_frontend_serve_loop(not_after_unix)
    }
}

/// Obtain the final memory map and call `ExitBootServices`. After this we own
/// the machine: no firmware calls, no firmware console.
fn exit_boot_services(image: uefi::Handle, st: *const uefi::SystemTable) -> MemorySummary {
    // SAFETY: firmware passes a valid system table; we check signatures before use.
    let st = unsafe { &*st };
    assert!(
        st.hdr.signature == uefi::SYSTEM_TABLE_SIGNATURE,
        "bad system table"
    );
    // SAFETY: as above.
    let bs = unsafe { &*st.boot_services };
    assert!(
        bs.hdr.signature == uefi::BOOT_SERVICES_SIGNATURE,
        "bad boot services"
    );

    // SAFETY: single-threaded, pre-ExitBootServices; nothing else aliases MMAP_BUF.
    let buf = unsafe { &mut *core::ptr::addr_of_mut!(MMAP_BUF) };

    for _attempt in 0..4 {
        let mut size = MMAP_BUF_LEN;
        let mut key = 0usize;
        let mut desc_size = 0usize;
        let mut desc_version = 0u32;
        // SAFETY: pointers reference live locals / our static buffer of `size` bytes.
        let status = unsafe {
            (bs.get_memory_map)(
                &mut size,
                buf.0.as_mut_ptr(),
                &mut key,
                &mut desc_size,
                &mut desc_version,
            )
        };
        if status == uefi::BUFFER_TOO_SMALL {
            println!(
                "uws: memory map needs ",
                size, " bytes (buffer ", MMAP_BUF_LEN, ")"
            );
            panic!("memory map buffer too small");
        }
        if status != uefi::SUCCESS {
            println!("uws: GetMemoryMap failed: ", serial::Hex(status as u64));
            panic!("GetMemoryMap failed");
        }
        assert!(
            desc_size >= size_of::<uefi::MemoryDescriptor>(),
            "bad descriptor size"
        );

        // SAFETY: `image` is our handle and `key` is the latest map key.
        if unsafe { (bs.exit_boot_services)(image, key) } == uefi::SUCCESS {
            let mut s = summarize(&buf.0[..size], desc_size);
            s.map_size = size;
            s.desc_size = desc_size;
            return s;
        }
    }
    panic!("ExitBootServices kept failing");
}

fn summarize(map: &[u8], desc_size: usize) -> MemorySummary {
    let mut s = MemorySummary::default();
    for chunk in map.chunks_exact(desc_size) {
        // SAFETY: each chunk is at least size_of::<MemoryDescriptor>() bytes
        // (checked above) and read_unaligned has no alignment requirement.
        let d =
            unsafe { core::ptr::read_unaligned(chunk.as_ptr().cast::<uefi::MemoryDescriptor>()) };
        let usable = matches!(
            d.ty,
            uefi::CONVENTIONAL_MEMORY | uefi::BOOT_SERVICES_CODE | uefi::BOOT_SERVICES_DATA
        );
        if usable {
            s.usable_bytes = s
                .usable_bytes
                .saturating_add(d.number_of_pages.saturating_mul(4096));
            s.regions = s.regions.saturating_add(1);
        }
    }
    s
}

#[inline(never)]
pub(crate) extern "C" fn panic_claim_and_scrub() {
    // SAFETY: diverging/panic front-end; mask interrupts immediately before scrubbing secrets.
    unsafe { asm!("cli", options(nomem, nostack)) };
    let (should_scrub, reentrant) = arch::claim_fatal_scrub();
    if should_scrub {
        scrub_live_secrets();
        if !reentrant {
            arch::lapic_send_nmi_all_excl_self_and_wait();
        }
    }
    if reentrant {
        arch::fatal_reboot_or_halt();
    }
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    panic_claim_and_scrub();
    let msg = info.message().as_str().unwrap_or("<panic>");
    if let Some(loc) = info.location() {
        println!(
            "uws: PANIC: ",
            msg,
            " at ",
            loc.file(),
            ":",
            loc.line(),
            ":",
            loc.column(),
            " (secrets zeroized; resetting)"
        );
    } else {
        println!("uws: PANIC: ", msg, " (secrets zeroized; resetting)");
    }
    arch::fatal_reboot_or_halt()
}
