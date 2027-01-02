//! x86_64 primitives. This module, `mmu`, `uefi`, `pci`, and `virtio_net` form
//! the hardware shim: they are small, audited by hand, and the only places
//! `unsafe` is allowed.

use core::arch::{asm, global_asm};
use core::ops::{Deref, DerefMut};
use core::ptr::{addr_of, addr_of_mut, write_volatile};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering, compiler_fence};

pub const KERNEL_CS: u16 = 0x08;

#[inline]
pub fn outb(port: u16, value: u8) {
    // SAFETY: port I/O to devices owned by the kernel.
    unsafe {
        asm!("out dx, al", in("dx") port, in("al") value, options(nomem, nostack, preserves_flags))
    }
}

#[inline]
pub fn inb(port: u16) -> u8 {
    let value: u8;
    // SAFETY: see `outb`.
    unsafe {
        asm!("in al, dx", out("al") value, in("dx") port, options(nomem, nostack, preserves_flags))
    }
    value
}

#[inline]
pub fn outw(port: u16, value: u16) {
    // SAFETY: see `outb`.
    unsafe {
        asm!("out dx, ax", in("dx") port, in("ax") value, options(nomem, nostack, preserves_flags))
    }
}

#[inline]
pub fn inw(port: u16) -> u16 {
    let value: u16;
    // SAFETY: see `outb`.
    unsafe {
        asm!("in ax, dx", out("ax") value, in("dx") port, options(nomem, nostack, preserves_flags))
    }
    value
}

#[inline]
pub fn outl(port: u16, value: u32) {
    // SAFETY: see `outb`.
    unsafe {
        asm!("out dx, eax", in("dx") port, in("eax") value, options(nomem, nostack, preserves_flags))
    }
}

#[inline]
pub fn inl(port: u16) -> u32 {
    let value: u32;
    // SAFETY: see `outb`.
    unsafe {
        asm!("in eax, dx", out("eax") value, in("dx") port, options(nomem, nostack, preserves_flags))
    }
    value
}

/// Serialize prior loads and block speculative execution past bounds checks (`LFENCE`).
#[inline(always)]
pub fn lfence() {
    // SAFETY: `lfence` is architectural on all x86_64 CPUs and has no memory side effects.
    unsafe { asm!("lfence", options(nomem, nostack, preserves_flags)) }
}

/// Scrub `buf` in place using volatile byte stores + a `SeqCst` compiler fence
/// so LLVM cannot eliminate the scrub as a dead store.
#[inline(never)]
pub fn zeroize_bytes(buf: &mut [u8]) {
    let mut i: usize = 0;
    while i < buf.len() {
        // SAFETY: `i < buf.len()` so `buf.as_mut_ptr().add(i)` is valid for a 1-byte volatile
        // write. The empty `asm!` barrier prevents LLVM from 8x-unrolling with a `len & 7`
        // prologue while emitting zero extra instructions and preserving volatile scrubbing.
        unsafe {
            write_volatile(buf.as_mut_ptr().add(i), 0);
            asm!("/* zeroize */", options(nostack, preserves_flags));
        }
        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
}

/// Stack buffer wrapper that scrubs its contents via [`zeroize_bytes`] when dropped.
pub struct ZeroizeBuf<const N: usize>(pub [u8; N]);

impl<const N: usize> ZeroizeBuf<N> {
    #[inline]
    pub const fn new() -> Self {
        Self([0u8; N])
    }
}

impl<const N: usize> Deref for ZeroizeBuf<N> {
    type Target = [u8; N];

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const N: usize> DerefMut for ZeroizeBuf<N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<const N: usize> Drop for ZeroizeBuf<N> {
    #[inline]
    fn drop(&mut self) {
        zeroize_bytes(&mut self.0);
    }
}

/// Read the 64-bit Time Stamp Counter (`RDTSC`).
#[inline]
pub fn rdtsc() -> u64 {
    let lo: u32;
    let hi: u32;
    // SAFETY: `rdtsc` is always available on x86_64 and has no memory effects.
    unsafe { asm!("rdtsc", out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags)) }
    ((hi as u64) << 32) | (lo as u64)
}

static LAST_UNIX_SECS: AtomicU64 = AtomicU64::new(0);
/// Cached CPUID hardware RNG capability bits probed once at boot:
/// bit 0 = probed, bit 1 = `RDRAND` (`CPUID.01H:ECX[30]`), bit 2 = `RDSEED` (`CPUID.(7,0):EBX[18]`).
static CPU_RNG_CAPS: AtomicU64 = AtomicU64::new(0);

const RNG_CAP_PROBED: u64 = 1 << 0;
const RNG_CAP_RDRAND: u64 = 1 << 1;
const RNG_CAP_RDSEED: u64 = 1 << 2;

/// Cached CPUID SIMD/BMI2/ADX capability bits probed once at boot:
/// - bit 0 (`SIMD_CAP_PROBED`): `init_cpu_simd_caps()` completed
/// - bit 1 (`SIMD_CAP_BMI2_ADX`): `BMI2` (`CPUID.(7,0):EBX[8]`) && `ADX` (`CPUID.(7,0):EBX[19]`)
/// - bit 2 (`SIMD_CAP_AESNI_PCLMUL`): `SSE2` + `OSFXSR` + `MXCSR=0x1F80` + `OSXSAVE` + `XCR0==0x7` + `SSSE3` + `SSE4.1` + `AES` + `PCLMULQDQ`
/// - bit 3 (`SIMD_CAP_AVX2`): `OSXSAVE` + `XCR0==0x7` + `AVX` + `AVX2` + `SSSE3` + `SSE4.1`
/// - bit 4 (internal): `SSE2` + `OSFXSR` + `MXCSR=0x1F80` active (safe to execute `pxor xmm`)
pub const SIMD_CAP_PROBED: u64 = 1 << 0;
pub const SIMD_CAP_BMI2_ADX: u64 = 1 << 1;
pub const SIMD_CAP_AESNI_PCLMUL: u64 = 1 << 2;
pub const SIMD_CAP_AVX2: u64 = 1 << 3;
const SIMD_CAP_SSE2_MXCSR: u64 = 1 << 4;

static CPU_SIMD_CAPS: AtomicU64 = AtomicU64::new(0);

/// Probe `CPUID` leaves 1, 7(0), and 0x0D(0) once at boot, enable `CR0.MP` (clearing `CR0.EM`),
/// `CR4.OSFXSR | CR4.OSXMMEXCPT`, `MXCSR = 0x1F80` (Intel MCDT constant-time safety),
/// and `CR4.OSXSAVE` + pinned `XCR0 = 0x7` (x87 + SSE + AVX YMM, clearing `XCR0[63:3]`) when
/// `XSAVE + AVX + max_leaf >= 0x0D` and `CPUID.(0x0D,0):EAX[2:0] == 0b111`.
#[inline(never)]
pub fn init_cpu_simd_caps() -> u64 {
    let mut caps = SIMD_CAP_PROBED;

    let max_leaf: u32;
    // SAFETY: `cpuid` leaf 0 is supported on all x86_64 CPUs; `rbx` is saved/restored.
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
    }

    let ecx1: u32;
    let edx1: u32;
    // SAFETY: `cpuid` leaf 1 is supported on all x86_64 CPUs; `rbx` is saved/restored.
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov eax, 1",
            "cpuid",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            out("eax") _,
            out("ecx") ecx1,
            out("edx") edx1,
            options(nomem, nostack, preserves_flags)
        );
    }

    let mut ebx7: u32 = 0;
    if max_leaf >= 7 {
        // SAFETY: `max_leaf >= 7`; `rbx` is saved/restored.
        unsafe {
            asm!(
                "mov {tmp}, rbx",
                "mov eax, 7",
                "mov ecx, 0",
                "cpuid",
                "mov {ebx_out:e}, ebx",
                "mov rbx, {tmp}",
                tmp = out(reg) _,
                ebx_out = out(reg) ebx7,
                out("eax") _,
                out("ecx") _,
                out("edx") _,
                options(nomem, nostack, preserves_flags)
            );
        }
    }

    let has_bmi2 = (ebx7 & (1 << 8)) != 0;
    let has_adx = (ebx7 & (1 << 19)) != 0;
    if has_bmi2 && has_adx {
        caps |= SIMD_CAP_BMI2_ADX;
    }

    let has_sse2 = (edx1 & (1 << 26)) != 0;
    let has_ssse3 = (ecx1 & (1 << 9)) != 0;
    let has_sse41 = (ecx1 & (1 << 19)) != 0;
    let has_aes = (ecx1 & (1 << 25)) != 0;
    let has_pclmul = (ecx1 & (1 << 1)) != 0;
    let has_xsave = (ecx1 & (1 << 26)) != 0;
    let has_avx = (ecx1 & (1 << 28)) != 0;
    let has_avx2 = (ebx7 & (1 << 5)) != 0;

    if has_sse2 {
        // Clear CR0.EM (bit 2), set CR0.MP (bit 1), set CR4.OSFXSR (bit 9) | CR4.OSXMMEXCPT (bit 10),
        // and load canonical MXCSR = 0x1F80 (DAZ=0, FTZ=0, all FP exceptions masked) per Intel MCDT.
        let mxcsr: u32 = 0x1F80;
        // SAFETY: ring 0 post-ExitBootServices with SSE2 enumerated by `CPUID.01H:EDX[26]`.
        unsafe {
            let mut cr0: u64;
            asm!("mov {}, cr0", out(reg) cr0, options(nomem, nostack, preserves_flags));
            cr0 = (cr0 & !(1u64 << 2)) | (1u64 << 1);
            asm!("mov cr0, {}", in(reg) cr0, options(nomem, nostack, preserves_flags));

            let mut cr4: u64;
            asm!("mov {}, cr4", out(reg) cr4, options(nomem, nostack, preserves_flags));
            cr4 |= (1u64 << 9) | (1u64 << 10);
            asm!("mov cr4, {}", in(reg) cr4, options(nomem, nostack, preserves_flags));

            asm!("ldmxcsr [{}]", in(reg) &mxcsr, options(readonly, nostack, preserves_flags));
        }
        caps |= SIMD_CAP_SSE2_MXCSR;

        if has_xsave && has_avx && max_leaf >= 0x0d {
            let xcr0_ok: bool;
            // SAFETY: ring 0 with `SSE2`, `XSAVE`, `AVX`, and `max_leaf >= 0x0D` enumerated by `CPUID`.
            unsafe {
                let mut cr4: u64;
                asm!("mov {}, cr4", out(reg) cr4, options(nomem, nostack, preserves_flags));
                cr4 |= 1u64 << 18; // CR4.OSXSAVE
                asm!("mov cr4, {}", in(reg) cr4, options(nomem, nostack, preserves_flags));

                let eax_0d: u32;
                asm!(
                    "mov {tmp}, rbx",
                    "mov eax, 0x0d",
                    "mov ecx, 0",
                    "cpuid",
                    "mov rbx, {tmp}",
                    tmp = out(reg) _,
                    out("eax") eax_0d,
                    out("ecx") _,
                    out("edx") _,
                    options(nomem, nostack, preserves_flags)
                );

                if (eax_0d & 0b111u32) == 0b111u32 {
                    // Explicitly pin XCR0 = 0x7 (x87 + SSE + AVX YMM), clearing XCR0[63:3]
                    // (including AVX-512 opmask/ZMM bits XCR0[7:5]) so any accidental EVEX
                    // instruction raises #UD in hardware too.
                    asm!(
                        "xsetbv",
                        in("ecx") 0u32,
                        in("eax") 0b111u32,
                        in("edx") 0u32,
                        options(nomem, nostack, preserves_flags)
                    );
                    let check_lo: u32;
                    let check_hi: u32;
                    asm!(
                        "xgetbv",
                        in("ecx") 0u32,
                        out("eax") check_lo,
                        out("edx") check_hi,
                        options(nomem, nostack, preserves_flags)
                    );
                    xcr0_ok = check_lo == 0b111u32 && check_hi == 0u32;
                } else {
                    xcr0_ok = false;
                }
            }
            if xcr0_ok {
                // All `uws` AES-NI/PCLMUL kernels use VEX.128 encoding, which requires
                // `CR4.OSXSAVE == 1` and `XCR0[2:1] == 0b11`.
                if has_ssse3 && has_sse41 && has_aes && has_pclmul {
                    caps |= SIMD_CAP_AESNI_PCLMUL;
                }
                if has_avx2 && has_ssse3 && has_sse41 {
                    caps |= SIMD_CAP_AVX2;
                }
            }
        }
    }

    CPU_SIMD_CAPS.store(caps, Ordering::Relaxed);
    uws_tls::set_tls_simd_caps(caps & 0x0f);
    caps
}

/// Read the cached `CPU_SIMD_CAPS` bitmask (public bits `0..=3` only).
#[allow(dead_code)]
#[inline]
pub fn cpu_simd_caps() -> u64 {
    let caps = CPU_SIMD_CAPS.load(Ordering::Relaxed);
    if (caps & SIMD_CAP_PROBED) != 0 {
        caps & 0x0f
    } else {
        init_cpu_simd_caps() & 0x0f
    }
}

/// Zero all architectural vector registers (`vzeroall` if AVX2 enabled, else `pxor xmm0..15`
/// if SSE2 + OSFXSR enabled) prior to fatal reset/halt.
/// Retained as a helper for when `uses_simd` leaves are wired into `symbolic/block.rs`
/// and `fatal_reboot_or_halt` can be verified with SIMD scrubbing; currently not called
/// from scalar `fatal_reboot_or_halt()` because M2/M3 reject SIMD instructions inside
/// `uses_simd == false` functions (`block.rs` does not yet wire `step_sym_simd`).
#[allow(dead_code)]
#[inline(always)]
fn scrub_vector_regs() {
    let caps = CPU_SIMD_CAPS.load(Ordering::Relaxed);
    if (caps & SIMD_CAP_AVX2) != 0 {
        // SAFETY: `SIMD_CAP_AVX2` is only set after `CR4.OSXSAVE` and `XCR0[2:1]=0b11` succeed.
        unsafe {
            asm!("vzeroall", options(nomem, nostack, preserves_flags));
        }
    } else if (caps & SIMD_CAP_SSE2_MXCSR) != 0 {
        // SAFETY: `SIMD_CAP_SSE2_MXCSR` is only set after `SSE2` and `CR4.OSFXSR` are active.
        unsafe {
            asm!(
                "pxor xmm0, xmm0",
                "pxor xmm1, xmm1",
                "pxor xmm2, xmm2",
                "pxor xmm3, xmm3",
                "pxor xmm4, xmm4",
                "pxor xmm5, xmm5",
                "pxor xmm6, xmm6",
                "pxor xmm7, xmm7",
                "pxor xmm8, xmm8",
                "pxor xmm9, xmm9",
                "pxor xmm10, xmm10",
                "pxor xmm11, xmm11",
                "pxor xmm12, xmm12",
                "pxor xmm13, xmm13",
                "pxor xmm14, xmm14",
                "pxor xmm15, xmm15",
                options(nomem, nostack, preserves_flags)
            );
        }
    }
}

/// Probe `CPUID` once at boot for `RDRAND` and `RDSEED` support and cache the result in
/// `CPU_RNG_CAPS`, eliminating repeated `CPUID` VMEXITs on every `hardware_entropy_32` call.
#[inline(never)]
pub fn init_cpu_rng_caps() -> u64 {
    let mut caps = RNG_CAP_PROBED;
    let ecx1: u32;
    // SAFETY: `cpuid` leaf 1 is supported on all x86_64 processors; `rbx` is saved/restored in a register.
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov eax, 1",
            "cpuid",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            out("eax") _,
            out("ecx") ecx1,
            out("edx") _,
            options(nomem, nostack, preserves_flags)
        );
    }
    if (ecx1 & (1 << 30)) != 0 {
        caps |= RNG_CAP_RDRAND;
    }

    let max_leaf: u32;
    // SAFETY: `cpuid` leaf 0 is supported on all x86_64 processors; `rbx` is saved/restored in a register.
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
    }
    if max_leaf >= 7 {
        let ebx7: u32;
        // SAFETY: `max_leaf >= 7`; `rbx` is saved/restored in a register.
        unsafe {
            asm!(
                "mov {tmp}, rbx",
                "mov eax, 7",
                "mov ecx, 0",
                "cpuid",
                "mov {ebx_out:e}, ebx",
                "mov rbx, {tmp}",
                tmp = out(reg) _,
                ebx_out = out(reg) ebx7,
                out("eax") _,
                out("ecx") _,
                out("edx") _,
                options(nomem, nostack, preserves_flags)
            );
        }
        if (ebx7 & (1 << 18)) != 0 {
            caps |= RNG_CAP_RDSEED;
        }
    }
    CPU_RNG_CAPS.store(caps, Ordering::Relaxed);
    caps
}

#[inline]
fn cached_cpu_rng_caps() -> u64 {
    let caps = CPU_RNG_CAPS.load(Ordering::Relaxed);
    if (caps & RNG_CAP_PROBED) != 0 {
        caps
    } else {
        init_cpu_rng_caps()
    }
}

#[inline]
fn cmos_read(reg: u8) -> u8 {
    outb(0x70, reg & 0x7f);
    inb(0x71)
}

#[inline]
fn cmos_wait_ready() {
    for _ in 0..100_000 {
        if (cmos_read(0x0a) & 0x80) == 0 {
            return;
        }
        pause();
    }
}

#[inline]
fn bcd_to_bin(v: u8) -> u8 {
    ((v >> 4) * 10).wrapping_add(v & 0x0f)
}

/// Read the `x86_64` `MC146818` `CMOS RTC` (`0x70`/`0x71`) using UIP-free double-read
/// snapshot consistency and convert UTC calendar fields into Unix epoch seconds.
pub fn read_cmos_rtc_unix() -> Option<u64> {
    for _ in 0..8 {
        cmos_wait_ready();
        let s1 = [
            cmos_read(0x00),
            cmos_read(0x02),
            cmos_read(0x04),
            cmos_read(0x07),
            cmos_read(0x08),
            cmos_read(0x09),
            cmos_read(0x32),
            cmos_read(0x0b),
        ];
        if (cmos_read(0x0a) & 0x80) != 0 {
            continue;
        }
        let s2 = [
            cmos_read(0x00),
            cmos_read(0x02),
            cmos_read(0x04),
            cmos_read(0x07),
            cmos_read(0x08),
            cmos_read(0x09),
            cmos_read(0x32),
            cmos_read(0x0b),
        ];
        if s1 != s2 || (cmos_read(0x0a) & 0x80) != 0 {
            continue;
        }

        let reg_b = s1[7];
        let is_binary = (reg_b & 0x04) != 0;
        let is_24h = (reg_b & 0x02) != 0;
        let dec = |x: u8| if is_binary { x } else { bcd_to_bin(x) };

        let sec = dec(s1[0]) as u32;
        let min = dec(s1[1]) as u32;
        let hr = if is_24h {
            dec(s1[2]) as u32
        } else {
            let pm = (s1[2] & 0x80) != 0;
            let h12 = (dec(s1[2] & 0x7f) % 12) as u32;
            if pm { h12 + 12 } else { h12 }
        };
        let day = dec(s1[3]) as u32;
        let mon = dec(s1[4]) as u32;
        let yr2 = dec(s1[5]) as u32;
        let cent_raw = dec(s1[6]) as u32;
        let year = if (19..=99).contains(&cent_raw) {
            cent_raw * 100 + yr2
        } else {
            2000 + yr2
        };
        if !(2025..=2099).contains(&year) {
            continue;
        }

        if let Some(ts) = uws_tls::x509::civil_to_unix_secs(year, mon, day, hr, min, sec) {
            return Some(ts);
        }
    }
    None
}

/// Return `true` once `LAST_UNIX_SECS` has been seeded from the hardware `CMOS RTC` (`> 0`).
#[inline(always)]
pub fn has_boot_clock() -> bool {
    LAST_UNIX_SECS.load(Ordering::Relaxed) != 0
}

/// Return monotonic UTC Unix epoch seconds backed by the hardware `CMOS RTC`.
pub fn unix_time_secs() -> u64 {
    let prev = LAST_UNIX_SECS.load(Ordering::Relaxed);
    let cur = read_cmos_rtc_unix().unwrap_or(prev);
    let next = if prev > 0 && cur > prev.saturating_add(3600) {
        // Confirm jumps > 1h with two additional CMOS reads so VM suspend/resume
        // recovers cleanly while single-sample glitches are still rejected.
        pause();
        let r2 = read_cmos_rtc_unix();
        pause();
        let r3 = read_cmos_rtc_unix();
        match (r2, r3) {
            (Some(t2), Some(t3))
                if t2 >= cur
                    && t2 <= cur.saturating_add(2)
                    && t3 >= t2
                    && t3 <= cur.saturating_add(2) =>
            {
                t3
            }
            _ => prev,
        }
    } else {
        cur.max(prev)
    };
    if next > prev {
        LAST_UNIX_SECS.store(next, Ordering::Relaxed);
    }
    next
}

/// Check cached `CPUID.01H:ECX.RDRAND[bit 30]` and read 64 bits from the hardware CSPRNG (`RDRAND`).
#[inline]
pub fn rdrand64() -> Option<u64> {
    if (cached_cpu_rng_caps() & RNG_CAP_RDRAND) == 0 {
        return None;
    }
    for _ in 0..16 {
        let val: u64;
        let ok: u8;
        // SAFETY: `RDRAND` support was verified via cached CPUID leaf 1 ECX bit 30.
        unsafe {
            asm!(
                "rdrand {val}",
                "setc {ok}",
                val = out(reg) val,
                ok = out(reg_byte) ok,
                options(nomem, nostack)
            );
        }
        if ok != 0 {
            let mut chk = [0u8; 32];
            chk[0..8].copy_from_slice(&val.to_le_bytes());
            let is_zero = uws_tls::aead::ct_is_zero_32(&chk);
            chk[0..8].copy_from_slice(&(!val).to_le_bytes());
            let is_ones = uws_tls::aead::ct_is_zero_32(&chk);
            zeroize_bytes(&mut chk);
            if !is_zero && !is_ones {
                return Some(val);
            }
        }
        pause();
    }
    None
}

/// Check cached `CPUID.(EAX=7, ECX=0):EBX.RDSEED[bit 18]` and read 64 bits from the
/// hardware physical entropy source (`RDSEED`) when available.
#[inline]
pub fn rdseed64() -> Option<u64> {
    if (cached_cpu_rng_caps() & RNG_CAP_RDSEED) == 0 {
        return None;
    }
    for _ in 0..64 {
        let val: u64;
        let ok: u8;
        // SAFETY: `RDSEED` support was verified via cached `CPUID.(7,0):EBX[18]`.
        unsafe {
            asm!(
                "rdseed {val}",
                "setc {ok}",
                val = out(reg) val,
                ok = out(reg_byte) ok,
                options(nomem, nostack)
            );
        }
        if ok != 0 {
            let mut chk = [0u8; 32];
            chk[0..8].copy_from_slice(&val.to_le_bytes());
            let is_zero = uws_tls::aead::ct_is_zero_32(&chk);
            chk[0..8].copy_from_slice(&(!val).to_le_bytes());
            let is_ones = uws_tls::aead::ct_is_zero_32(&chk);
            zeroize_bytes(&mut chk);
            if !is_zero && !is_ones {
                return Some(val);
            }
        }
        pause();
    }
    None
}

/// Generate 32 bytes of cryptographic entropy by mixing 256 bits of mandatory
/// hardware `RDRAND`, 256 bits of `RDSEED` (when enumerated), `RDTSC`, the NIC
/// MAC address, a monotonic counter, and an 8-byte domain tag through `SHA-256`.
///
/// Fails closed (`panic!`) if hardware `RDRAND` is unavailable or exhausted —
/// never falls back to `RDTSC` or predictable counters.
pub fn hardware_entropy_32(tag: &[u8; 8], mac: &[u8; 6], counter: u64) -> [u8; 32] {
    let mut seed = [0u8; 94];
    seed[0..8].copy_from_slice(tag);
    seed[8..14].copy_from_slice(mac);
    seed[14..22].copy_from_slice(&counter.to_le_bytes());
    seed[22..30].copy_from_slice(&rdtsc().to_le_bytes());
    let mut rwords = [0u64; 4];
    for i in 0..4 {
        let Some(r) = rdrand64() else {
            zeroize_bytes(&mut seed);
            crate::scrub_live_secrets();
            crate::println!(
                "uws: FATAL: hardware CSPRNG (RDRAND) unavailable or exhausted (secrets zeroized; resetting)"
            );
            fatal_reboot_or_halt();
        };
        rwords[i] = r;
        seed[30 + i * 8..38 + i * 8].copy_from_slice(&r.to_le_bytes());
    }
    let mut diff_buf = [0u8; 32];
    diff_buf[0..8].copy_from_slice(&(rwords[0] ^ rwords[1]).to_le_bytes());
    diff_buf[8..16].copy_from_slice(&(rwords[1] ^ rwords[2]).to_le_bytes());
    diff_buf[16..24].copy_from_slice(&(rwords[2] ^ rwords[3]).to_le_bytes());
    let all_same = uws_tls::aead::ct_is_zero_32(&diff_buf);
    zeroize_bytes(&mut diff_buf);
    if all_same {
        zeroize_bytes(&mut seed);
        crate::scrub_live_secrets();
        crate::println!(
            "uws: FATAL: hardware CSPRNG (RDRAND) returned identical repeated words (secrets zeroized; resetting)"
        );
        fatal_reboot_or_halt();
    }
    for i in 0..4 {
        let s = rdseed64().unwrap_or(0);
        seed[62 + i * 8..70 + i * 8].copy_from_slice(&s.to_le_bytes());
    }
    let out = uws_tls::sha256::sha256(&seed);
    zeroize_bytes(&mut seed);
    out
}

/// Result of probing and enabling Intel Data Operand Independent Timing (`DOITM`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DoitStatus {
    /// `CPUID.(EAX=7, ECX=0):EDX[29]` is clear (`IA32_ARCH_CAPABILITIES` not enumerated).
    NoArchCapabilities,
    /// `IA32_ARCH_CAPABILITIES[12]` (`DOITM`) is clear, or `IA32_UARCH_MISC_CTL[0]` failed readback.
    DoitmNotEnumerated,
    /// `IA32_ARCH_CAPABILITIES[12] == 1` and `IA32_UARCH_MISC_CTL[0]` verified `1`.
    Enabled,
}

/// Check `CPUID.(EAX=7, ECX=0):EDX[29]` (`IA32_ARCH_CAPABILITIES`) and `IA32_ARCH_CAPABILITIES[12]`
/// (`DOITM`, `MSR 0x10a`) per Intel *CPUID Enumeration and Architectural MSRs* and *Data Operand
/// Independent Timing ISA Guidance*. If enumerated, set `IA32_UARCH_MISC_CTL[0] = 1` (`MSR 0x1b01`)
/// and read back to confirm it latched.
pub fn enable_hardware_doit() -> DoitStatus {
    let max_basic_leaf: u32;
    // SAFETY: `cpuid` leaf 0 is supported on all x86_64 CPUs; `rbx` is saved/restored in a register.
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov eax, 0",
            "cpuid",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            out("eax") max_basic_leaf,
            out("ecx") _,
            out("edx") _,
            options(nomem, nostack, preserves_flags)
        );
    }
    if max_basic_leaf < 7 {
        return DoitStatus::NoArchCapabilities;
    }

    let leaf7_sub0_edx: u32;
    // SAFETY: `max_basic_leaf >= 7`; `rbx` is saved/restored in a register.
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov eax, 7",
            "mov ecx, 0",
            "cpuid",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            out("eax") _,
            out("ecx") _,
            out("edx") leaf7_sub0_edx,
            options(nomem, nostack, preserves_flags)
        );
    }
    // CPUID.(EAX=7, ECX=0):EDX[29] enumerates presence of `IA32_ARCH_CAPABILITIES` (MSR 0x10a).
    if (leaf7_sub0_edx & (1u32 << 29)) == 0 {
        return DoitStatus::NoArchCapabilities;
    }

    const IA32_ARCH_CAPABILITIES: u32 = 0x10a;
    let arch_cap_lo: u32;
    // SAFETY: Ring 0 post-ExitBootServices and `CPUID.(EAX=7,ECX=0):EDX[29] == 1` guarantees
    // architectural presence of `IA32_ARCH_CAPABILITIES` (`MSR 0x10a`).
    unsafe {
        asm!(
            "rdmsr",
            in("ecx") IA32_ARCH_CAPABILITIES,
            out("eax") arch_cap_lo,
            out("edx") _,
            options(nomem, nostack, preserves_flags)
        );
    }
    // `IA32_ARCH_CAPABILITIES[12]` enumerates `DOITM` (`IA32_UARCH_MISC_CTL` MSR 0x1b01).
    if (arch_cap_lo & (1u32 << 12)) == 0 {
        return DoitStatus::DoitmNotEnumerated;
    }

    // IA32_UARCH_MISC_CTL = 0x1b01, bit 0 = DOIT.
    const IA32_UARCH_MISC_CTL: u32 = 0x1b01;
    let lo: u32;
    let hi: u32;
    let verify_lo: u32;
    // SAFETY: Ring 0 post-ExitBootServices and `IA32_ARCH_CAPABILITIES[12] == 1` (`DOITM`)
    // guarantees architectural support for `IA32_UARCH_MISC_CTL` (`MSR 0x1b01`) bit 0.
    unsafe {
        asm!(
            "rdmsr",
            in("ecx") IA32_UARCH_MISC_CTL,
            out("eax") lo,
            out("edx") hi,
            options(nomem, nostack, preserves_flags)
        );
        asm!(
            "wrmsr",
            in("ecx") IA32_UARCH_MISC_CTL,
            in("eax") lo | 1,
            in("edx") hi,
            options(nomem, nostack, preserves_flags)
        );
        asm!(
            "rdmsr",
            in("ecx") IA32_UARCH_MISC_CTL,
            out("eax") verify_lo,
            out("edx") _,
            options(nomem, nostack, preserves_flags)
        );
    }
    if (verify_lo & 1) != 0 {
        DoitStatus::Enabled
    } else {
        DoitStatus::DoitmNotEnumerated
    }
}

/// Enable shared-core speculative-execution mitigations in `IA32_SPEC_CTRL` (`MSR 0x48`):
/// * Bit 0: `IBRS` when `CPUID.(7,0):EDX[26] == 1`
/// * Bit 1: `STIBP` when `CPUID.(7,0):EDX[27] == 1`
/// * Bit 2: `SSBD` when `CPUID.(7,0):EDX[31] == 1`
///
/// Returns the bitmask of `IA32_SPEC_CTRL` bits enabled (`0` if unenumerated).
pub fn enable_spec_ctrl() -> u32 {
    let max_leaf: u32;
    // SAFETY: `cpuid` leaf 0 is supported on all x86_64 CPUs; `rbx` is saved/restored in a register.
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
    }
    if max_leaf < 7 {
        return 0;
    }

    let edx7: u32;
    // SAFETY: `max_leaf >= 7`; `rbx` is saved/restored in a register.
    unsafe {
        asm!(
            "mov {tmp}, rbx",
            "mov eax, 7",
            "mov ecx, 0",
            "cpuid",
            "mov rbx, {tmp}",
            tmp = out(reg) _,
            out("eax") _,
            out("ecx") _,
            out("edx") edx7,
            options(nomem, nostack, preserves_flags)
        );
    }

    let mut mask = 0u32;
    if (edx7 & (1 << 26)) != 0 {
        mask |= 1 << 0; // IBRS
    }
    if (edx7 & (1 << 27)) != 0 {
        mask |= 1 << 1; // STIBP
    }
    if (edx7 & (1 << 31)) != 0 {
        mask |= 1 << 2; // SSBD
    }
    if mask == 0 {
        return 0;
    }

    const IA32_SPEC_CTRL: u32 = 0x48;
    let lo: u32;
    let hi: u32;
    // SAFETY: Ring 0 and `CPUID.(7,0):EDX` enumerated architectural support for `IA32_SPEC_CTRL`.
    unsafe {
        asm!(
            "rdmsr",
            in("ecx") IA32_SPEC_CTRL,
            out("eax") lo,
            out("edx") hi,
            options(nomem, nostack, preserves_flags)
        );
        asm!(
            "wrmsr",
            in("ecx") IA32_SPEC_CTRL,
            in("eax") lo | mask,
            in("edx") hi,
            options(nomem, nostack, preserves_flags)
        );
    }
    mask
}

#[inline]
pub fn pause() {
    // SAFETY: `pause` is a hint instruction with no side effects.
    unsafe { asm!("pause", options(nomem, nostack, preserves_flags)) }
}

// ---------------------------------------------------------------------------
// Kernel-owned GDT + 64-bit TSS (`IST1` = `#DF` stack) + IDT (`0..255`)
// ---------------------------------------------------------------------------

#[repr(C, packed)]
struct Tss64 {
    reserved0: u32,
    rsp0: u64,
    rsp1: u64,
    rsp2: u64,
    reserved1: u64,
    ist1: u64,
    ist2: u64,
    ist3: u64,
    ist4: u64,
    ist5: u64,
    ist6: u64,
    ist7: u64,
    reserved2: u64,
    reserved3: u16,
    iomap_base: u16,
}

const _: () = assert!(size_of::<Tss64>() == 104);

#[repr(C, align(16))]
struct Gdt([u64; 5]);

#[repr(C, packed)]
struct DescriptorTablePtr {
    limit: u16,
    base: u64,
}

#[repr(C)]
#[derive(Copy, Clone)]
struct IdtEntry {
    offset_low: u16,
    selector: u16,
    ist: u8,
    type_attr: u8,
    offset_mid: u16,
    offset_high: u32,
    reserved: u32,
}

impl IdtEntry {
    const ZERO: Self = Self {
        offset_low: 0,
        selector: 0,
        ist: 0,
        type_attr: 0,
        offset_mid: 0,
        offset_high: 0,
        reserved: 0,
    };

    fn gate(handler: usize, cs: u16, ist: u8) -> Self {
        Self {
            offset_low: handler as u16,
            selector: cs,
            ist: ist & 0x7,
            type_attr: 0x8e, // Present, DPL=0, 64-bit Interrupt Gate (clears IF on entry)
            offset_mid: (handler >> 16) as u16,
            offset_high: (handler >> 32) as u32,
            reserved: 0,
        }
    }
}

#[repr(C, align(16))]
struct Idt([IdtEntry; 256]);

static mut TSS: Tss64 = Tss64 {
    reserved0: 0,
    rsp0: 0,
    rsp1: 0,
    rsp2: 0,
    reserved1: 0,
    ist1: 0,
    ist2: 0,
    ist3: 0,
    ist4: 0,
    ist5: 0,
    ist6: 0,
    ist7: 0,
    reserved2: 0,
    reserved3: 0,
    iomap_base: size_of::<Tss64>() as u16,
};

static mut GDT: Gdt = Gdt([0; 5]);
static mut IDT: Idt = Idt([IdtEntry::ZERO; 256]);
static EXC_ACTIVE: AtomicBool = AtomicBool::new(false);
static EXC_SCRUB_DONE: AtomicBool = AtomicBool::new(false);
static LAPIC_ACTIVE: AtomicBool = AtomicBool::new(false);

/// Return `true` iff the Priority-Class-3 Local APIC timer/EOI path is active.
#[inline]
pub fn lapic_is_active() -> bool {
    LAPIC_ACTIVE.load(Ordering::Relaxed)
}

const LAPIC_TPR: usize = 0x080;
const LAPIC_EOI: usize = 0x0b0;
const LAPIC_SVR: usize = 0x0f0;
const LAPIC_ISR_30_3F: usize = 0x110;
const LAPIC_ICR_LOW: usize = 0x300;
const LAPIC_ICR_HIGH: usize = 0x310;
const LAPIC_LVT_TIMER: usize = 0x320;
const LAPIC_TIMER_INIT_CNT: usize = 0x380;
const LAPIC_TIMER_CUR_CNT: usize = 0x390;
const LAPIC_TIMER_DIV: usize = 0x3e0;

#[inline(always)]
fn lapic_read(off: usize) -> u32 {
    // SAFETY: caller ensures `MMIO_LAPIC_BASE` is mapped `RW- | UC | NX` (`LAPIC_ACTIVE` true
    // or during LAPIC probe/init).
    unsafe { core::ptr::read_volatile((uws_mmu::MMIO_LAPIC_BASE + off) as *const u32) }
}

#[inline(always)]
fn lapic_write(off: usize, val: u32) {
    // SAFETY: caller ensures `MMIO_LAPIC_BASE` is mapped `RW- | UC | NX`.
    unsafe { core::ptr::write_volatile((uws_mmu::MMIO_LAPIC_BASE + off) as *mut u32, val) }
}

#[inline(always)]
fn lapic_isr_30_3f() -> u32 {
    lapic_read(LAPIC_ISR_30_3F) & 0xffff_0000
}

#[inline(always)]
fn lapic_write_eoi() {
    lapic_write(LAPIC_EOI, 0);
}

#[inline(never)]
pub fn lapic_send_nmi_all_excl_self_and_wait() {
    if !LAPIC_ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    // All-Excluding-Self, Assert, NMI delivery mode (`0x000C_4400`).
    lapic_write(LAPIC_ICR_LOW, 0x000c_4400);
    for _ in 0..200_000 {
        pause();
    }
}

/// Read the current `CR4` register value (boot-only helper for matching BSP `CR4` on APs).
pub fn read_cr4() -> u64 {
    let val: u64;
    // SAFETY: ring 0 read of architectural `CR4`.
    unsafe { asm!("mov {0}, cr4", out(reg) val, options(nomem, nostack, preserves_flags)) };
    val
}

/// Reload `CR3` with its current value (`mov rax, cr3; mov cr3, rax`) to flush all non-global
/// TLB entries on the executing core.
pub fn reload_cr3() {
    // SAFETY: ring 0 TLB flush; current `CR3` is valid and active.
    unsafe {
        asm!(
            "mov {tmp}, cr3",
            "mov cr3, {tmp}",
            tmp = out(reg) _,
            options(nostack, preserves_flags)
        );
    }
}

fn lapic_wait_icr_idle() {
    for _ in 0..1_000_000u32 {
        if (lapic_read(LAPIC_ICR_LOW) & (1 << 12)) == 0 {
            return;
        }
        pause();
    }
}

/// Send an INIT IPI (assert) to target Local APIC `apic_id` (boot-only).
pub fn lapic_send_init_ipi(apic_id: u32) {
    lapic_wait_icr_idle();
    lapic_write(LAPIC_ICR_HIGH, (apic_id & 0xff) << 24);
    lapic_write(LAPIC_ICR_LOW, 0x0000_4500); // INIT, Level=Assert, Physical dest
    lapic_wait_icr_idle();
}

/// Send a Startup IPI (SIPI) with 4 KiB page vector `vector` (`trampoline_pa >> 12`) to
/// target Local APIC `apic_id` (boot-only).
pub fn lapic_send_sipi(apic_id: u32, vector: u8) {
    lapic_wait_icr_idle();
    lapic_write(LAPIC_ICR_HIGH, (apic_id & 0xff) << 24);
    lapic_write(LAPIC_ICR_LOW, 0x0000_4600 | (vector as u32));
    lapic_wait_icr_idle();
}

/// Delay for approximately `us` microseconds using PIT channel 2 mode 0 one-shot (boot-only).
pub fn delay_us_pit(mut us: u32) {
    while us > 0 {
        let chunk = us.min(10_000);
        // 1_193_182 Hz ~= 1.193182 ticks/us.
        let ticks = (((chunk as u64) * 1_193_182) / 1_000_000).clamp(1, 65_535) as u16;
        let gate = (inb(0x61) & !0x02) | 0x01;
        outb(0x61, gate & !0x01); // reset gate low
        outb(0x61, gate); // gate high
        outb(0x43, 0xb0); // ch2, lobyte/hibyte, mode 0
        outb(0x42, (ticks & 0xff) as u8);
        outb(0x42, (ticks >> 8) as u8);
        let mut spins: u32 = 0;
        while (inb(0x61) & 0x20) == 0 {
            spins += 1;
            if spins >= 50_000_000 {
                break;
            }
            pause();
        }
        us -= chunk;
    }
}

/// Initialize an Application Processor's private GDT, 64-bit TSS (`IST1 = DF_STACK`),
/// and IDT (exception gates `0..31` with `IST1` on `#NMI`/`#DF`/`#PF`, plus Priority-Class-3
/// LAPIC vectors `0x30..=0x32` -> `uws_lapic_noop_isr`) (boot-only).
pub fn init_ap_gdt_tss_idt() {
    init_gdt_tss_and_exceptions();
    let eoi = uws_irq_eoi_isr as *const () as usize;
    let lapic_noop = uws_lapic_noop_isr as *const () as usize;
    // SAFETY: AP boot with interrupts disabled (`cli`); updates AP's private `IDT`.
    unsafe {
        let idt = &mut *addr_of_mut!(IDT);
        for i in 0x20..0x30 {
            idt.0[i] = IdtEntry::gate(eoi, KERNEL_CS, 0);
        }
        idt.0[0x30] = IdtEntry::gate(lapic_noop, KERNEL_CS, 0);
        idt.0[0x31] = IdtEntry::gate(lapic_noop, KERNEL_CS, 0);
        idt.0[0x32] = IdtEntry::gate(lapic_noop, KERNEL_CS, 0);
        let desc = DescriptorTablePtr {
            limit: (size_of::<Idt>() - 1) as u16,
            base: addr_of!(IDT) as u64,
        };
        asm!("lidt [{0}]", in(reg) &desc, options(readonly, nostack, preserves_flags));
    }
}

/// Initialize an AP's Local APIC (`SVR = 0x1FF`, `TPR = 0`) and start its 1000 Hz periodic
/// timer using the calibrated `ticks_per_ms` read from `BOOT_SEED_BASE` (boot-only).
pub fn init_ap_lapic_timer(ticks_per_ms: u32) {
    lapic_write(LAPIC_SVR, 0x1ff);
    lapic_write(LAPIC_TPR, 0);
    if ticks_per_ms > 0 {
        lapic_write(LAPIC_TIMER_DIV, 0x03); // divide by 16
        lapic_write(LAPIC_LVT_TIMER, 0x2_0030); // periodic, unmasked, vector 0x30
        lapic_write(LAPIC_TIMER_INIT_CNT, ticks_per_ms);
    }
    LAPIC_ACTIVE.store(true, Ordering::Relaxed);
}

global_asm!(
    ".macro UWS_EXC_NOERR vec",
    ".global uws_exc_\\vec",
    "uws_exc_\\vec:",
    "push 0",
    "push \\vec",
    "jmp uws_exc_common",
    ".endm",
    ".macro UWS_EXC_ERR vec",
    ".global uws_exc_\\vec",
    "uws_exc_\\vec:",
    "push \\vec",
    "jmp uws_exc_common",
    ".endm",
    "UWS_EXC_NOERR 0",
    "UWS_EXC_NOERR 1",
    "UWS_EXC_NOERR 2",
    "UWS_EXC_NOERR 3",
    "UWS_EXC_NOERR 4",
    "UWS_EXC_NOERR 5",
    "UWS_EXC_NOERR 6",
    "UWS_EXC_NOERR 7",
    "UWS_EXC_ERR   8",
    "UWS_EXC_NOERR 9",
    "UWS_EXC_ERR   10",
    "UWS_EXC_ERR   11",
    "UWS_EXC_ERR   12",
    "UWS_EXC_ERR   13",
    "UWS_EXC_ERR   14",
    "UWS_EXC_NOERR 15",
    "UWS_EXC_NOERR 16",
    "UWS_EXC_ERR   17",
    "UWS_EXC_NOERR 18",
    "UWS_EXC_NOERR 19",
    "UWS_EXC_NOERR 20",
    "UWS_EXC_ERR   21",
    "UWS_EXC_NOERR 22",
    "UWS_EXC_NOERR 23",
    "UWS_EXC_NOERR 24",
    "UWS_EXC_NOERR 25",
    "UWS_EXC_NOERR 26",
    "UWS_EXC_NOERR 27",
    "UWS_EXC_NOERR 28",
    "UWS_EXC_ERR   29",
    "UWS_EXC_ERR   30",
    "UWS_EXC_NOERR 31",
    ".global uws_exc_common",
    "uws_exc_common:",
    "cli",
    "cld",
    "mov rdi, [rsp]",
    "mov rsi, [rsp + 8]",
    "mov rdx, [rsp + 16]",
    "mov rcx, cr2",
    "and rsp, -16",
    "call uws_cpu_exception_handler",
    "ud2",
    ".global uws_irq_eoi_isr",
    "uws_irq_eoi_isr:",
    "push rax",
    "mov al, 0xff",
    "out 0x21, al",
    "out 0xa1, al",
    "mov al, 0x20",
    "out 0xa0, al",
    "out 0x20, al",
    "pop rax",
    "iretq",
    ".global uws_noop_isr",
    "uws_noop_isr:",
    "iretq",
    ".global uws_lapic_noop_isr",
    "uws_lapic_noop_isr:",
    "iretq",
);

unsafe extern "C" {
    fn uws_exc_0();
    fn uws_exc_1();
    fn uws_exc_2();
    fn uws_exc_3();
    fn uws_exc_4();
    fn uws_exc_5();
    fn uws_exc_6();
    fn uws_exc_7();
    fn uws_exc_8();
    fn uws_exc_9();
    fn uws_exc_10();
    fn uws_exc_11();
    fn uws_exc_12();
    fn uws_exc_13();
    fn uws_exc_14();
    fn uws_exc_15();
    fn uws_exc_16();
    fn uws_exc_17();
    fn uws_exc_18();
    fn uws_exc_19();
    fn uws_exc_20();
    fn uws_exc_21();
    fn uws_exc_22();
    fn uws_exc_23();
    fn uws_exc_24();
    fn uws_exc_25();
    fn uws_exc_26();
    fn uws_exc_27();
    fn uws_exc_28();
    fn uws_exc_29();
    fn uws_exc_30();
    fn uws_exc_31();
    fn uws_irq_eoi_isr();
    fn uws_noop_isr();
    fn uws_lapic_noop_isr();
}

/// Atomically mark a fatal exception/panic active and claim the one-shot secret scrub.
/// Returns `(should_scrub, reentrant)`.
#[inline]
pub fn claim_fatal_scrub() -> (bool, bool) {
    let reentrant = EXC_ACTIVE.swap(true, Ordering::SeqCst);
    let scrub_already_started = EXC_SCRUB_DONE.swap(true, Ordering::SeqCst);
    (!reentrant && !scrub_already_started, reentrant)
}

#[unsafe(no_mangle)]
extern "sysv64" fn uws_cpu_exception_handler(vec: u64, err: u64, rip: u64, cr2: u64) -> ! {
    // Peer core `#NMI` recipient fast-path: strictly scrub local secrets and halt forever
    // (no NMI re-broadcast, no `0xcf9` reset, no COM1 race).
    if vec == 2 {
        crate::scrub_live_secrets();
        halt_forever();
    }
    let (should_scrub, reentrant) = claim_fatal_scrub();
    if should_scrub {
        crate::scrub_live_secrets();
        if !reentrant {
            lapic_send_nmi_all_excl_self_and_wait();
        }
    }
    if reentrant {
        fatal_reboot_or_halt();
    }
    crate::println!(
        "uws: CPU EXCEPTION vec=",
        vec,
        " err=",
        crate::serial::Hex(err),
        " rip=",
        crate::serial::Hex(rip),
        " cr2=",
        crate::serial::Hex(cr2),
        " (secrets zeroized; rebooting)"
    );
    fatal_reboot_or_halt()
}

/// Install the kernel-owned GDT (`0x08` 64-bit code, `0x10` data, `0x18` 64-bit TSS
/// with `IST1` pointing at `DF_STACK`) and IDT exception gates `0..31` (routing `#DF`
/// vector `8` and `#PF` vector `14` onto `IST1`) before activating `W^X` page tables.
pub fn init_gdt_tss_and_exceptions() {
    let exc_stubs: [usize; 32] = [
        uws_exc_0 as *const () as usize,
        uws_exc_1 as *const () as usize,
        uws_exc_2 as *const () as usize,
        uws_exc_3 as *const () as usize,
        uws_exc_4 as *const () as usize,
        uws_exc_5 as *const () as usize,
        uws_exc_6 as *const () as usize,
        uws_exc_7 as *const () as usize,
        uws_exc_8 as *const () as usize,
        uws_exc_9 as *const () as usize,
        uws_exc_10 as *const () as usize,
        uws_exc_11 as *const () as usize,
        uws_exc_12 as *const () as usize,
        uws_exc_13 as *const () as usize,
        uws_exc_14 as *const () as usize,
        uws_exc_15 as *const () as usize,
        uws_exc_16 as *const () as usize,
        uws_exc_17 as *const () as usize,
        uws_exc_18 as *const () as usize,
        uws_exc_19 as *const () as usize,
        uws_exc_20 as *const () as usize,
        uws_exc_21 as *const () as usize,
        uws_exc_22 as *const () as usize,
        uws_exc_23 as *const () as usize,
        uws_exc_24 as *const () as usize,
        uws_exc_25 as *const () as usize,
        uws_exc_26 as *const () as usize,
        uws_exc_27 as *const () as usize,
        uws_exc_28 as *const () as usize,
        uws_exc_29 as *const () as usize,
        uws_exc_30 as *const () as usize,
        uws_exc_31 as *const () as usize,
    ];
    let noop = uws_noop_isr as *const () as usize;

    // SAFETY: single-threaded unikernel with interrupts disabled (`cli`).
    unsafe {
        asm!("cli", options(nomem, nostack));

        let tss_ptr = addr_of_mut!(TSS);
        (*tss_ptr).rsp0 = crate::mmu::kernel_stack_top() as u64;
        (*tss_ptr).ist1 = crate::mmu::df_stack_top() as u64;
        (*tss_ptr).iomap_base = size_of::<Tss64>() as u16;

        let tss_base = tss_ptr as u64;
        let tss_limit = (size_of::<Tss64>() - 1) as u64;
        let tss_low = (tss_limit & 0xffff)
            | ((tss_base & 0xffff) << 16)
            | (((tss_base >> 16) & 0xff) << 32)
            | (0x89u64 << 40) // Present, DPL=0, 64-bit Available TSS
            | (((tss_limit >> 16) & 0xf) << 48)
            | (((tss_base >> 24) & 0xff) << 56);
        let tss_high = tss_base >> 32;

        let gdt = &mut *addr_of_mut!(GDT);
        gdt.0[0] = 0;
        gdt.0[1] = 0x00af_9b00_0000_ffff; // 0x08: 64-bit ring-0 code segment
        gdt.0[2] = 0x00cf_9300_0000_ffff; // 0x10: ring-0 data/stack segment
        gdt.0[3] = tss_low; // 0x18: 64-bit TSS low
        gdt.0[4] = tss_high; // 0x20: 64-bit TSS high

        let gdt_desc = DescriptorTablePtr {
            limit: (size_of::<Gdt>() - 1) as u16,
            base: addr_of!(GDT) as u64,
        };
        asm!(
            "lgdt [{gdt_desc}]",
            "push 0x08",
            "lea {tmp}, [rip + 2f]",
            "push {tmp}",
            ".byte 0x48, 0xcb", // retfq
            "2:",
            "mov ax, 0x10",
            "mov ds, ax",
            "mov es, ax",
            "mov ss, ax",
            "xor eax, eax",
            "mov fs, ax",
            "mov gs, ax",
            "mov ax, 0x18",
            "ltr ax",
            gdt_desc = in(reg) &gdt_desc,
            tmp = out(reg) _,
            out("rax") _,
        );

        let idt = &mut *addr_of_mut!(IDT);
        for (vec, &stub) in exc_stubs.iter().enumerate() {
            // Route `#NMI` (2), `#DF` (8), and `#PF` (14) onto `IST1` (`DF_STACK`).
            let ist = if vec == 2 || vec == 8 || vec == 14 {
                1
            } else {
                0
            };
            idt.0[vec] = IdtEntry::gate(stub, KERNEL_CS, ist);
        }
        for i in 32..256 {
            idt.0[i] = IdtEntry::gate(noop, KERNEL_CS, 0);
        }
        let idt_desc = DescriptorTablePtr {
            limit: (size_of::<Idt>() - 1) as u16,
            base: addr_of!(IDT) as u64,
        };
        asm!("lidt [{0}]", in(reg) &idt_desc, options(readonly, nostack, preserves_flags));
    }
}

/// Calibrate the LAPIC timer over ~10 ms using PIT channel 2 (mode 0 one-shot)
/// and return ticks per millisecond (or `0` if calibration failed).
fn calibrate_lapic_timer_against_pit() -> u32 {
    // Enable PIT channel 2 gate (port 0x61 bit 0), disable speaker output (bit 1).
    let gate = (inb(0x61) & !0x02) | 0x01;
    outb(0x61, gate);
    // 1193182 Hz / 100 Hz = 11932 ticks (~10 ms).
    let pit_count: u16 = 11_932;
    outb(0x43, 0xb0); // ch2, lobyte/hibyte, mode 0 (interrupt on terminal count)
    outb(0x42, (pit_count & 0xff) as u8);
    outb(0x42, (pit_count >> 8) as u8);

    // Start LAPIC timer one-shot, masked, divide-by-16.
    lapic_write(LAPIC_TIMER_DIV, 0x03);
    lapic_write(LAPIC_LVT_TIMER, 0x1_0030);
    lapic_write(LAPIC_TIMER_INIT_CNT, u32::MAX);

    let mut spins: u32 = 0;
    while (inb(0x61) & 0x20) == 0 {
        spins += 1;
        if spins >= 50_000_000 {
            lapic_write(LAPIC_TIMER_INIT_CNT, 0);
            return 0;
        }
        pause();
    }
    let cur = lapic_read(LAPIC_TIMER_CUR_CNT);
    lapic_write(LAPIC_TIMER_INIT_CNT, 0);
    let elapsed = u32::MAX.wrapping_sub(cur);
    if elapsed == 0 || elapsed == u32::MAX {
        return 0;
    }
    (elapsed / 10).max(1)
}

/// Program Priority-Class-3 LAPIC vectors `0x30..=0x32` -> `uws_lapic_noop_isr: iretq`,
/// remap/mask the legacy 8259 PIC, and start a ~1000 Hz periodic timer (preferring LAPIC
/// timer when `lapic_mapped == true`, falling back cleanly to 8259 PIC + 8254 PIT).
///
/// Returns `(lapic_enabled, lapic_ticks_per_ms)`.
pub fn init_timer_interrupt(lapic_mapped: bool) -> (bool, u32) {
    let eoi = uws_irq_eoi_isr as *const () as usize;
    let lapic_noop = uws_lapic_noop_isr as *const () as usize;
    // SAFETY: single-threaded kernel with interrupts disabled (`cli`); `IDT[0..32]` untouched.
    unsafe {
        asm!("cli", options(nomem, nostack));
        let idt = &mut *addr_of_mut!(IDT);
        for i in 0x20..0x30 {
            idt.0[i] = IdtEntry::gate(eoi, KERNEL_CS, 0);
        }
        // Priority Class 3 (`0x30..=0x32`): timer, Virtio MSI-X, Virtio config.
        idt.0[0x30] = IdtEntry::gate(lapic_noop, KERNEL_CS, 0);
        idt.0[0x31] = IdtEntry::gate(lapic_noop, KERNEL_CS, 0);
        idt.0[0x32] = IdtEntry::gate(lapic_noop, KERNEL_CS, 0);
        let desc = DescriptorTablePtr {
            limit: (size_of::<Idt>() - 1) as u16,
            base: addr_of!(IDT) as u64,
        };
        asm!("lidt [{0}]", in(reg) &desc, options(readonly, nostack, preserves_flags));
    }

    // Remap 8259 PIC to vectors 0x20..0x2F so spurious legacy IRQs never collide with exceptions.
    outb(0x20, 0x11);
    outb(0xa0, 0x11);
    outb(0x21, 0x20);
    outb(0xa1, 0x28);
    outb(0x21, 0x04);
    outb(0xa1, 0x02);
    outb(0x21, 0x01);
    outb(0xa1, 0x01);
    outb(0x21, 0xff);
    outb(0xa1, 0xff);

    if lapic_mapped {
        lapic_write(LAPIC_SVR, 0x1ff); // Software enable + spurious vector 0xFF (uws_noop_isr)
        lapic_write(LAPIC_TPR, 0);
        let ticks_per_ms = calibrate_lapic_timer_against_pit();
        if ticks_per_ms > 0 {
            lapic_write(LAPIC_TIMER_DIV, 0x03); // divide by 16
            lapic_write(LAPIC_LVT_TIMER, 0x2_0030); // periodic, unmasked, vector 0x30
            lapic_write(LAPIC_TIMER_INIT_CNT, ticks_per_ms);
            LAPIC_ACTIVE.store(true, Ordering::Relaxed);
            return (true, ticks_per_ms);
        }
        // Calibration failed: disable LAPIC timer and fall back to legacy 8259 PIC.
        lapic_write(LAPIC_LVT_TIMER, 0x1_0030);
    }

    LAPIC_ACTIVE.store(false, Ordering::Relaxed);
    outb(0x21, 0xfe); // Unmask IRQ 0 only
    outb(0xa1, 0xff); // Mask all slave IRQs

    // Program PIT channel 0 to ~1000 Hz (1193182 / 1193 ~= 1000.15 Hz), mode 2.
    let divisor: u16 = 1193;
    outb(0x43, 0x34);
    outb(0x40, (divisor & 0xff) as u8);
    outb(0x40, (divisor >> 8) as u8);
    (false, 0)
}

/// Sleep until the next interrupt (~1 ms timer tick), then re-disable interrupts and drain EOI.
/// @ct_contract(id = ArchIdleWait, public_only)
#[inline(never)]
pub fn idle_wait() {
    if LAPIC_ACTIVE.load(Ordering::Relaxed) {
        // SAFETY: `sti; hlt` atomically enables interrupts at `hlt`; Priority-Class-3
        // `uws_lapic_noop_isr` blocks nested class-3 IRQs until `cli` re-disables IF.
        unsafe { asm!("sub rsp, 8", "sti", "hlt", "cli", "add rsp, 8",) }
        for _ in 0..4 {
            if lapic_isr_30_3f() == 0 {
                break;
            }
            lapic_write_eoi();
        }
        return;
    }
    outb(0x21, 0xfe); // Unmask IRQ 0 (PIT) only
    outb(0xa1, 0xff); // Mask all slave IRQs
    // SAFETY: `sti; hlt` atomically enables interrupts at the boundary of `hlt`,
    // wakes on the 1000 Hz PIT IRQ (`uws_irq_eoi_isr` re-masks both PICs before
    // EOI + `iretq`), and `cli` disables interrupts again.
    // Subtracting 8 from RSP keeps RSP strictly inside the callee's M2 stack
    // frame (and 16-byte aligned) when the hardware pushes the 40-byte IRQ frame.
    unsafe { asm!("sub rsp, 8", "sti", "hlt", "cli", "add rsp, 8",) }
}

/// Sleep until either the next 1000 Hz timer tick or (on legacy 8259 PIC fallback) the given
/// PCI INTx line (`irq_line` in `1..=15`) fires.
#[inline(never)]
pub fn idle_wait_irq(irq_line: u8) {
    if LAPIC_ACTIVE.load(Ordering::Relaxed) {
        // SAFETY: Priority-Class-3 vectors `0x30..=0x32` block nested IRQs until `cli`;
        // EOI is drained strictly post-`cli` via a bounded loop.
        unsafe { asm!("sub rsp, 8", "sti", "hlt", "cli", "add rsp, 8",) }
        for _ in 0..4 {
            if lapic_isr_30_3f() == 0 {
                break;
            }
            lapic_write_eoi();
        }
        return;
    }
    let mut master_mask: u8 = 0xfe; // IRQ 0 (PIT) unmasked
    let mut slave_mask: u8 = 0xff;
    if (1..=7).contains(&irq_line) {
        master_mask &= !(1u8 << irq_line);
    } else if (8..=15).contains(&irq_line) {
        master_mask &= !(1u8 << 2); // cascade IRQ 2
        slave_mask &= !(1u8 << (irq_line - 8));
    }
    outb(0x21, master_mask);
    outb(0xa1, slave_mask);
    // SAFETY: `sti; hlt` atomically enables interrupts at `hlt`; `uws_irq_eoi_isr`
    // masks both PICs before EOI + `iretq`, and `cli` re-disables IF immediately.
    // Subtracting 8 keeps RSP aligned and inside the callee's M2 stack frame.
    unsafe { asm!("sub rsp, 8", "sti", "hlt", "cli", "add rsp, 8",) }
}

/// Disable interrupts and halt forever.
#[cfg_attr(not(feature = "qemu-exit"), allow(dead_code))]
pub fn halt_forever() -> ! {
    loop {
        // SAFETY: `cli; hlt` only stops this CPU.
        unsafe { asm!("cli", "hlt", options(nomem, nostack)) }
    }
}

/// Immediately terminate on QEMU (`qemu-exit`) or trigger a hardware VM reset on GCE / bare metal
/// (PCI reset `0xcf9`, i8042 reset `0x64`, then masked `cli; hlt`) so panics
/// or CPU faults recover automatically rather than hanging with live secrets.
#[cfg(feature = "qemu-exit")]
pub fn fatal_reboot_or_halt() -> ! {
    qemu_exit(QEMU_EXIT_FAILURE);
    halt_forever()
}

#[cfg(not(feature = "qemu-exit"))]
pub fn fatal_reboot_or_halt() -> ! {
    // SAFETY: Ring 0 diverging fault-recovery path after live secrets have been scrubbed.
    unsafe { asm!("cli", options(nomem, nostack)) };
    // 1. PCI Reset Control Register (0xcf9): system reset + hard reset pulse.
    outb(0xcf9, 0x02);
    pause();
    outb(0xcf9, 0x06);
    for _ in 0..10_000 {
        pause();
    }
    // 2. Legacy 8042 controller CPU reset pulse (0x64 <- 0xfe).
    outb(0x64, 0xfe);
    for _ in 0..10_000 {
        pause();
    }
    // 3. If both hardware reset ports are ignored, halt safely with interrupts masked (`cli; hlt`)
    //    so secrets remain scrubbed and execution never faults (modeled by x86-ct M2/M3).
    halt_forever()
}

/// QEMU `isa-debug-exit` (iobase 0xf4). QEMU exits with status `(code << 1) | 1`.
/// On real hardware / GCE nothing listens on this port and the write is ignored.
#[cfg(feature = "qemu-exit")]
pub fn qemu_exit(code: u32) {
    outl(0xf4, code);
}

#[cfg(not(feature = "qemu-exit"))]
#[allow(dead_code)]
pub fn qemu_exit(_code: u32) {}

#[cfg_attr(not(feature = "qemu-exit"), allow(dead_code))]
pub const QEMU_EXIT_SUCCESS: u32 = 0x10; // QEMU status 33
#[cfg_attr(not(feature = "qemu-exit"), allow(dead_code))]
pub const QEMU_EXIT_FAILURE: u32 = 0x11; // QEMU status 35

/// Heapless zero-on-drop `u16` buffer (e.g., `json_extract_string_field_ct` compaction shifts).
pub struct ZeroizeU16Buf<const N: usize>(pub [u16; N]);

impl<const N: usize> ZeroizeU16Buf<N> {
    #[inline]
    pub const fn new() -> Self {
        Self([0u16; N])
    }
}

impl<const N: usize> Deref for ZeroizeU16Buf<N> {
    type Target = [u16; N];

    #[inline]
    fn deref(&self) -> &[u16; N] {
        &self.0
    }
}

impl<const N: usize> DerefMut for ZeroizeU16Buf<N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [u16; N] {
        &mut self.0
    }
}

impl<const N: usize> Drop for ZeroizeU16Buf<N> {
    fn drop(&mut self) {
        for word in &mut self.0 {
            // SAFETY: zeroes stack-resident secret-dependent scratch buffers before release.
            unsafe { write_volatile(word, 0) };
        }
        compiler_fence(Ordering::SeqCst);
    }
}

/// Hardware-contract release barriers re-exported from `uws_tls::aead` (`RP-*`).
pub use uws_tls::aead::{ct_release_bool, ct_release_slice, ct_release_usize};

/// Hardware-contract release barrier for a `u16` value (`RP-*`).
#[allow(dead_code)]
#[inline(never)]
pub fn ct_release_u16(v: u16) -> u16 {
    core::hint::black_box(v)
}

/// Hardware-contract release barrier for branchless HTTP framing descriptors (`RP-2` / `RP-9` / `RP-10`).
#[inline(never)]
pub fn ct_release_http_framing(
    d: &uws_gcp_codecs::HttpFramingDesc,
) -> uws_gcp_codecs::HttpFramingDesc {
    core::hint::black_box(*d)
}
