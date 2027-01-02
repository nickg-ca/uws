# `uws` ARM64 (`aarch64-unknown-uefi`) Architecture & Formal Verification Plan

**Status:** Complete Technical Design & Verification Specification (Baseline: `c7a24b2`, Stages 1–3 complete)
**Target Triple:** `aarch64-unknown-uefi` (`EFI/BOOT/BOOTAA64.EFI`, PE32+ `IMAGE_FILE_MACHINE_ARM64 = 0xAA64`, UEFI Secure Boot Authenticode)
**Target Cloud & Local Silicon:**
- **GCE `t2a-standard-*` (Tau T2A):** Ampere Altra (`Armv8.2-A+`, Arm Neoverse-N1, `gVNIC` `GQI_QPL`, NVMe Persistent Disk)
- **GCE `c4a-standard-*` (Axion C4A):** Google Axion (`Armv9.0-A`, Arm Neoverse-V2, `FEAT_DIT` + `FEAT_SHA3` + `FEAT_RNG`, `gVNIC` `DQO_RDA`, Hyperdisk Balanced)
- **Local Development & CI:** Apple Silicon M1–M4 (`aarch64-apple-darwin` native silicon differential runner + HVF), Linux AArch64 (`ubuntu-24.04-arm`), and QEMU `qemu-system-aarch64 -M virt,gic-version=3,its=on` (`-cpu neoverse-n1` / `-cpu neoverse-v2` / `-cpu max` + `AAVMF_CODE.fd`)

Companion documents:
- [`AGENTS.md`](../AGENTS.md) — crate trust boundaries, invariants, and verification workflow.
- [`docs/design.md`](design.md) — system topology, threat model, and frozen `x86_64` Milestone M1–M3 theorem statements.
- [`docs/hardware-contract.md`](hardware-contract.md) — sequential `SpecObs` leakage model, `H-BOOT-1`, `H-HANDOFF-1`, `H-BUDDY-1`, and `RP-1..RP-10` cryptographic release policy.
- [`docs/operations.md`](operations.md) — GCP bootstrap, off-server ACME v2 DNS-01 certificate renewal, watchdog monitoring, and rollback.

---

## 1. Executive Summary & Crate Reuse Matrix

Porting `uws` to 64-bit ARM (`aarch64-unknown-uefi`) preserves the exact `#![no_std]`, zero-heap, single-address-space unikernel architecture and **100% of the mathematical, protocol, and cryptographic secrecy guarantees** proved on `x86_64` (`BOOTX64.EFI`), while exploiting four foundational properties of Armv8-A / Armv9-A that make the verified system **simpler, smaller in TCB, and stronger in hardware isolation** than `x86_64`:

1. **Fixed 4-byte (`u32` LE) aligned instructions & AAPCS64 uniformity:** Eliminates variable-length 1–15 byte x86 instruction-boundary/mid-instruction gadget hazards, partial GPR/flag-update quirks, `REP MOVS`/`REP STOS` microcode loops, and the `win64` vs. `sysv64` ABI split (`aarch64-unknown-uefi`, `aarch64-unknown-linux-gnu`, and `aarch64-apple-darwin` all use **AAPCS64** with `X18` platform-reserved).
2. **Authoritative machine-readable Arm ASL / `sail-arm` (`isla`) ISA oracle + native Apple Silicon differential testing:** Unlike `x86_64` (where no vendor machine-readable formal semantics exist), `uws-arm64-ct`'s Verus `spec_decode_aarch64` and `eval_aarch64_inst_spec` can be SMT-checked directly against Arm's official Architecture Specification Language (`sail-arm` / `isla`) *and* differentially tested on native developer Apple Silicon (`MAP_JIT`) and Linux AArch64 CI silicon.
3. **Hardware `W^X` (`SCTLR_EL1.WXN = 1`), zero-walker-writeback page tables (`TCR_EL1.HA = 0, HD = 0`), banked `EL1t`/`EL1h` stacks (`SP_EL0` / `SP_EL1`), `DAIF.I = 1` synchronous `WFI` wakeup, and direct 64-bit PSCI `CPU_ON`:** Eliminates x86's 16→32→64-bit `< 1 MiB` real-mode SIPI trampoline, eliminates legacy 8259 PIC / 8254 PIT calibration (`CNTFRQ_EL0` is architectural), eliminates hardware page-walker `A`/`D` writes to read-only page tables, and wakes `WFI` synchronously while `PSTATE.I == 1` stays masked—eliminating asynchronous IRQ vector jumps and hardware interrupt stack frames from steady-state `serve_loop`.
4. **32 × 128-bit vector registers (`V0..V31`, 2× x86 VEX-128) + `AESE`/`AESMC`, `PMULL`/`PMULL2`, `EOR3`/`RAX1`/`XAR`/`BCAX`, and `MUL`/`UMULH`:** Enables a **100% spill-free 8-block (`128 B/iter`) stitched AES-128-GCM** kernel keeping all 11 AES round keys *and* 8 reflected GHASH key powers simultaneously in `V0..V31` with zero stack spills.

```mermaid
flowchart TB
  subgraph Shared["100% Portable Verified Crates (Zero Arch Changes)"]
    cf["uws-content-format (812 LoC, 29 proofs)"]
    http["uws-http (6,722 LoC, 163 proofs)"]
    gcp["uws-gcp-codecs (7,376 LoC, 175 proofs)"]
    net["uws-net (31,196 LoC, 580+ proofs + Phase A4 gvnic.rs)"]
    tls_core["uws-tls Pure-Rust Core & Specs (85,266 LoC, 3,136 proofs)"]
  end

  subgraph ArchA64["AArch64 Hardware, MMU & Tier-3 Crypto Layer"]
    mmu64["uws-mmu-aarch64: Verified 4-Level 4KiB VMSA + SMP/Buddy/Pod-Vault"]
    kern64["uws-kernel arch/aarch64: EL2->EL1t, VBAR_EL1, GICv3+ITS, PSCI, ECAM, Virtio+gVNIC"]
    simd64["uws-tls simd_{aead,hs}_arm64.rs: 14 AAPCS64 NEON/CE/SHA3/UMULH Kernels"]
  end

  subgraph BinaryVerif["Post-Link BOOTAA64.EFI Machine-Code Proof Pipeline"]
    dag["uws-ct-dag: PE32+ 0xAA64 + 64-bit SymDag Tactics (98.7% shared)"]
    exp["uws-ct-explorer & uws-ct-contracts: AAPCS64 + ADRP Cache Normalizer"]
    armct["uws-arm64-ct: Verus AArch64 ISA + M1/M2/M3 Checkers (Sail-Arm Verified)"]
    asmeq["uws-asm-equiv-arm64: Verus Functional Equivalence for 14/14 Kernels"]
  end

  mmu64 --> kern64
  kern64 --> net
  net --> tls_core
  simd64 --> tls_core
  tls_core --> http
  tls_core --> gcp
  cf --> http
  dag --> exp
  exp --> armct
  armct -.->|"verifies linked BOOTAA64.EFI (M1, M2, M3)"| kern64
  asmeq -.->|"proves 14/14 global_asm! kernels == uws-tls specs"| simd64
```

### 1.1 Workspace Crate-by-Crate Reuse & Restructuring Matrix

Line counts and `verus!` module counts below are measured directly against commit `c7a24b2` (`609,224` total workspace LoC across Rust, `Cargo.toml`, and OpenTofu):

| Crate / Component | Live `c7a24b2` Size | `verus!` Mods | ARM64 Disposition | Exact Scope of Changes for `aarch64-unknown-uefi` |
|---|---:|---:|---|---|
| [`crates/content-format`](../crates/content-format) | `812` LoC (`3` files) | `1` | **100% Portable** | **0 lines changed.** Pure `#![no_std]`, `#![forbid(unsafe_code)]` little-endian `UWSC` content-table parser. |
| [`crates/http`](../crates/http) | `6,722` LoC (`5` files) | `4` | **100% Portable** | **0 lines changed.** Pure `#![no_std]`, `#![forbid(unsafe_code)]`; its 2 `external_body` barriers in [`auth.rs`](../crates/http/src/auth.rs) wrap `core::hint::black_box`. |
| [`crates/gcp-codecs`](../crates/gcp-codecs) | `7,376` LoC (`9` files) | `7` | **100% Portable** | **0 lines changed.** Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `0` `external_body` (`UWSTLS02`, CT HTTP/JSON/Base64). |
| [`crates/net`](../crates/net) | `31,196` LoC (`21` files) | `11` | **100% Portable + Additive `gvnic.rs`** | **0 lines changed** in existing 21 files (`buddy.rs`, `virtio.rs`, `pool.rs`, `tls_conn.rs`, `tcp.rs`, `ipv6.rs` compile unchanged on `aarch64`). Phase A4 adds pure-safe Verus-verified `crates/net/src/gvnic.rs` (~`1,800` LoC) for GCE `gVNIC` `adminq` + `GQI_QPL`/`DQO_RDA` ring arithmetic. |
| [`crates/site-build`](../crates/site-build) & [`crates/content-gen`](../crates/content-gen) | `502` LoC (`2` files) | `0` | **100% Portable** | **0 lines changed.** Host Markdown/HTML/Brotli/Gzip/`UWSC` build tools already run natively on `aarch64-apple-darwin`. |
| [`crates/tls`](../crates/tls) (Core & Specs) | `85,266` / `89,754` LoC (`55` / `57` files) | `51` | **100% Portable Core + Arch-Split Tier-3 Leaf ASM** | **95.0% (`85,266` LoC) compiles and verifies unchanged today** (including [`primitives.rs`](../crates/tls/src/primitives.rs)'s 20 `black_box` / volatile zeroizer wrappers, whose `asm!("/* zeroize */")` is valid LLVM AArch64 syntax; [`simd_aead.rs`](../crates/tls/src/simd_aead.rs) and [`simd_hs.rs`](../crates/tls/src/simd_hs.rs) already gate x86 `global_asm!` behind `#[cfg(target_arch = "x86_64")]`). Phase A3 adds `simd_aead_arm64.rs` and `simd_hs_arm64.rs` (~`4,500` LoC, `14` AAPCS64 `global_asm!` kernels). |
| [`crates/mmu`](../crates/mmu) → **New `crates/mmu-aarch64`** | `13,357` LoC (`6` files) | `5` | **Keep `crates/mmu` Frozen; Add `crates/mmu-aarch64`** | Keeping `crates/mmu` untouched preserves all 300+ x86_64 Verus proofs with zero churn. `crates/mmu-aarch64` (~`12,500` LoC, `5` `verus!` modules: `walk.rs`, `pe.rs`, `builder.rs`, `smp.rs`) proves Armv8-A 4-level `4 KiB` VMSA `TTBR0_EL1`, `PE32+` `0xAA64` header parsing, `W^X` (`PXN`/`UXN`), `AF` pre-set, Stage 1 SMP `(I-1)..(I-5)`, Stage 2 Buddy Pods (`L2[257]`/`L2[258]`), and Stage 2.5 `--features pod-vault` at the **exact same fixed VMAs** (`0x1_6000_0000..0x1_6060_0000`). |
| [`crates/kernel`](../crates/kernel) | `17,002` LoC (`17` files) | `0` | **Arch-Split `src/arch/{x86_64,aarch64}` (~68% Shared)** | `client/*` (`2,999` LoC), `self_test.rs` (`1,594` LoC), `uefi.rs` (`118` LoC, adding `GetTime` & `EFI_RNG_PROTOCOL`), `serial.rs` formatters (`225` LoC), and `serve.rs` (`3,668` LoC, upgrading `Core0CtrlPage` seqlock to 8-quadword `STLR`/`LDAR`) stay shared. Arch-split modules (`arch/`, `mmu/`, `acpi/`, `smp/`, `pci/`, `serial/` backend, plus `virtio_rng.rs` and Phase A4 `gvnic.rs`) total ~`5,400` new AArch64 LoC. |
| [`crates/ct-dag`](../crates/ct-dag) | `56,081` LoC (`31` files) | `0` | **98.7% Shared Unchanged** | `src/dag/*` (`50,689` LoC) and `src/loops.rs` (`4,265` LoC) are 100% ISA-agnostic 64-bit bit-vector/order/disjointness tactics. Only [`src/pe.rs`](../crates/ct-dag/src/pe.rs) (`734` LoC) adds `COFF.Machine == 0xAA64` validation alongside `0x8664` (`IMAGE_REL_BASED_DIR64 = 10` is identical on both architectures). |
| [`crates/ct-explorer`](../crates/ct-explorer) | `75,332` LoC (`30` files) | `0` | **Multi-Arch Parameterized (~75% Shared)** | Abstract state lattice, region overrides, `PubMemRange` join/widening, call binder, and disk codec stay shared; `contracts/` adds AAPCS64 register mapping (`X0..X7`, `X8` `sret`, `X19..X30` + `D8..D15` callee-saved, `0 B` caller home space), `step/` adds `step_arm64/`, and [`cert_cache.rs`](../crates/ct-explorer/src/cert_cache.rs) adds 4-byte `ADRP` + low-12-bit offset / `B` / `BL` PC-relative normalization. |
| [`crates/ct-contracts`](../crates/ct-contracts) | `35,561` LoC (`19` files) | `0` | **Multi-Arch Policy & `@ct_contract` (~85% Shared)** | Preserves identical `SteadyStatePlacement` regions, 20 `M3_SECRET_FIELDS` (`2,159,504 B`), 8 `M3_SINK_REGIONS`, 27 `RP-1..RP-8` declassification policies, and L0/L1/L2 compositional boundaries, adding target-arch ABI projection (`--arch aarch64` / `BOOTAA64.EFI`). |
| [`crates/x86-ct`](../crates/x86-ct) → **New `crates/arm64-ct`** (with optional `crates/ct-sym-core`) | `172,790` LoC (`52` files) | `38` | **Keep `crates/x86-ct` Frozen; Add `crates/arm64-ct`** | `crates/arm64-ct` (~`95,000` LoC across `8` CI shards — **~45% smaller** than `x86-ct` due to fixed 4-byte decoding, 4-bit `NZCV`, no `REP` string instructions, and no asynchronous `HLT` stack frames) implements Verus-verified `spec_decode_aarch64`, `eval_aarch64_inst_spec`, and frozen M1/M2/M3 checkers. Section 4.3 details how `symbolic/domain/` (`14,852` LoC) splits cleanly vs. shared `ct-sym-core`. |
| [`crates/asm-equiv`](../crates/asm-equiv) → **New `crates/asm-equiv-arm64`** | `84,444` LoC (`27` files) | `26` | **New `crates/asm-equiv-arm64` (3 CI Shards)** | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume` Verus machine-code equivalence proofs (~`55,000` LoC across `core`, `hs_neon`, `aead` shards) proving all **14/14** AArch64 `global_asm!` crypto kernels (+ Altra NEON Keccak companion) over `uws-arm64-ct` against `uws-tls`'s mathematical specs. |
| [`xtask`](../xtask) & [`infra`](../infra) | `18,004` LoC (`19` files) | `0` | **Multi-Arch CLI (`--arch`) & OpenTofu (`arch`)** | `xtask` adds `--arch x86_64\|aarch64` (`BOOTAA64.EFI` FAT16 8.3 entry, `qemu-system-aarch64` + `AAVMF_CODE.fd`, `sail-arm` + Apple Silicon / Linux AArch64 silicon differential runner). `infra/` adds `arch = "arm64"` (`t2a-standard-*` / `c4a-standard-*`, `GVNIC`, `pd-standard` vs. `hyperdisk-balanced`). |

### 1.2 Target Cloud & Local Silicon Feature Matrix

> [!IMPORTANT]
> **Critical Hardware Differences Between GCE `t2a` (Ampere Altra) and GCE `c4a` (Google Axion):**
> 1. **`FEAT_DIT` (Data Independent Timing):** Ampere Altra (`Neoverse-N1`, Armv8.2-A) **does NOT implement `FEAT_DIT`** (`ID_AA64PFR0_EL1.DIT == 0`), requiring explicit hardware assumption **`H-DOIT-ARM-1`**. Google Axion (`Neoverse-V2`, Armv9.0-A) and Apple Silicon M1–M4 **DO implement `FEAT_DIT`** (`msr dit, #1`), providing an architectural vendor timing guarantee.
> 2. **`FEAT_RNG` (`RNDR` / `RNDRRS`):** Ampere Altra **does NOT implement `FEAT_RNG`** (`ID_AA64ISAR0_EL1.RNDR == 0`), so `uws` on `t2a` **must** harvest boot + steady-state hardware entropy from `EFI_RNG_PROTOCOL` + PCI **`virtio-rng` (`0x1AF4:0x1005` / `0x1044`)** (exposed by GCE on `t2a` & `c4a` and by QEMU `virt`). Google Axion **DOES implement `FEAT_RNG`** (`RNDR` + `RNDRRS`), which `uws` mixes with `virtio-rng` when both are present.
> 3. **`FEAT_SHA3` (`EOR3`, `RAX1`, `XAR`, `BCAX`):** Present on Google Axion `c4a` and Apple M1–M4; **absent** on Ampere Altra `t2a` (which dispatches to the proved 2-way baseline NEON `Keccak-f[1600]` kernel).
> 4. **GCE Virtual NIC (`gVNIC` Mandatory on Both `t2a` and `c4a`):** Neither `t2a` nor `c4a` supports `VIRTIO_NET` on GCE (`VIRTIO_NET` is restricted to 1st/2nd-gen x86 series). Both `t2a` and `c4a` strictly require **`GVNIC` (`0x1AE0:0x0042`)** (`GQI_QPL` on `t2a`; `DQO_RDA` on `c4a`).

| Capability / Architectural Register | GCE `t2a-standard-*` (Ampere Altra) | GCE `c4a-standard-*` (Google Axion) | Apple Silicon M1–M4 (`macos` / HVF) | QEMU `virt` (`neoverse-n1` / `neoverse-v2` / `max`) | `uws` Runtime & Verification Policy |
|---|---|---|---|---|---|
| **Microarchitecture & Base ISA** | Arm Neoverse-N1 (`MIDR` part `0xD0C`), **Armv8.2-A+** (`1` thread/core, no SMT) | Arm Neoverse-V2 (`MIDR` part `0xD4F`), **Armv9.0-A** (`1` thread/core, no SMT) | Apple Avalanche/Everest (`Armv8.5-A..v9.2-A`, no SMT) | Configurable (`neoverse-n1` reproduces Altra; `neoverse-v2`/`max` reproduces Axion) | Compiled for baseline `aarch64-unknown-uefi` (`+neon`, `-C jump-tables=no`); extensions gated via `ID_AA64*_EL1` at boot. |
| **`FEAT_AES` + `FEAT_PMULL`** (`ID_AA64ISAR0_EL1.AES == 0b0010`) | **Yes** (`AESE`, `AESMC`, `PMULL`, `PMULL2`) | **Yes** (4× 128b crypto/SIMD pipes) | **Yes** | **Yes** | Gated on `SIMD_CAP_AES_PMULL`; runs 8-block stitched `uws_aes128_ctr_ghash_stitched_ce`. |
| **`FEAT_SHA256` & `FEAT_SHA512`** (`ID_AA64ISAR0_EL1.SHA2`) | **Yes** (`SHA256*` + `SHA512*`, `0b0010`) | **Yes** (`0b0010`) | **Yes** (`0b0010`) | **Yes** | Optional future SHA-2 leaf acceleration; pure-Rust SHA-256/384 already runs `< 3 µs` per handshake. |
| **`FEAT_SHA3`** (`ID_AA64ISAR0_EL1.SHA3 == 0b0001`: `EOR3`, `RAX1`, `XAR`, `BCAX`) | **No (`0b0000`)** | **Yes (`0b0001`)** | **Yes (`0b0001`)** | `neoverse-n1`: **No**; `neoverse-v2`/`max`: **Yes** | Dynamic public dispatch (`SIMD_CAP_SHA3`): `uws_keccak_f1600_x2_sha3` on Axion/Apple; `uws_keccak_f1600_x2_neon` on Altra. |
| **`FEAT_SVE` / `FEAT_SVE2`** (`ID_AA64PFR0_EL1.SVE`) | **No** | **Yes** (`SVE2` 128-bit VL + `SVE_AES`/`SVE_PMULL128`) | **No** (M1–M3) / SME (M4) | `neoverse-v2`/`max`: **Yes** | **Explicitly trapped off (`CPACR_EL1.ZEN = 0b00`, `SMEN = 0b00`)**—pins vector state strictly to fixed 128-bit `V0..V31` (matching x86 `XCR0 = 0x7`). |
| **`FEAT_DIT`** (`ID_AA64PFR0_EL1.DIT >= 0b0001`, `PSTATE.DIT`) | **No (`0b0000`)** — covered by **`H-DOIT-ARM-1`** | **Yes (`0b0001`)** — `msr dit, #1` at boot | **Yes (`0b0001`)** | `neoverse-n1`: **No**; `neoverse-v2`/`max`: **Yes** | Enabled & readback-verified at boot on Axion/Apple; `arm64-ct` enforces `pstate_dit` preservation across steady state. |
| **`FEAT_RNG`** (`ID_AA64ISAR0_EL1.RNDR >= 0b0001`, `RNDR`/`RNDRRS`) | **No (`0b0000`)** — uses `EFI_RNG_PROTOCOL` + **`virtio-rng`** | **Yes (`0b0001`)** — `RNDR` + `RNDRRS` (+ `virtio-rng`) | **No** (`RNDR` absent on M1–M3; uses `virtio-rng` in VM) | `neoverse-n1`: **No**; `neoverse-v2`/`max`: **Yes** (+ `-device virtio-rng-pci`) | Dual-source fail-closed entropy mixer (`RNDR`/`RNDRRS` when enumerated + PCI `virtio-rng` + pre-EBS `EFI_RNG_PROTOCOL` seed). |
| **`FEAT_LSE` & `FEAT_LRCPC`** (`ID_AA64ISAR0_EL1.Atomic`, `ID_AA64ISAR1_EL1.LRCPC`) | **Yes** (`LDADD`, `SWP`, `CAS`, `LDAPR`) | **Yes** (`FEAT_LSE2` + `LRCPC2`) | **Yes** | **Yes** | Steady-state SPSC/seqlock paths use baseline Armv8.0 **`LDAR` / `STLR`** (`0` `LDXR`/`STXR` loops, `0` LSE retries); fault claim uses `SWPALB` / `AtomicBool::swap`. |
| **Speculation Controls** (`CSV2`, `CSV3`, `FEAT_SB`, `FEAT_SSBS`, `FEAT_BTI`) | **`CSV2` + `CSV3` + `SB` + `SSBS`** (no `BTI`) | **`CSV2` + `CSV3` + `SB` + `SSBS` + `BTI` + `PAuth`** | **`CSV2` + `CSV3` + `SB` + `SSBS` + `BTI` + `PAuth`** | Matches selected `-cpu` | `0` steady-state indirect `BR`/`BLR` (`-C jump-tables=no`); `PSTATE.SSBS = 0` enabled at boot; `SB` / `DSB SY; ISB` + `CSDB` in `arch::spec_barrier()`. |
| **UEFI Entry Exception Level** | **`EL1h`** (KVM guest) | **`EL1h`** (KVM/Titanium guest) | **`EL1h`** (HVF guest) | **`EL1h`** (default) or **`EL2h`** (`virtualization=on`) | `CurrentEL` inspected post-EBS: clean one-way `EL2 -> EL1` drop if `EL2`, then uniform **`EL1t` (`SP_EL0`)** steady state + **`EL1h` (`SP_EL1`)** fault stack. |
| **Interrupt Controller & Timer** | **GICv3 + ITS**, Generic Timer (`CNTFRQ_EL0`) | **GICv3 + ITS**, Generic Timer (`CNTFRQ_EL0`) | **GICv3**, Generic Timer (`24 MHz`) | **GICv3 + ITS** (`gic-version=3,its=on`), Generic Timer (`62.5 MHz`) | System-register `ICC_*_EL1` + ITS MSI-X LPIs (`8192+`) + Virtual Timer PPI (`INTID 27`) + `SGI 0` cross-core scrub. |
| **Network & Boot Storage** | **`GVNIC` (`GQI_QPL`)** only; `pd-standard`/`pd-balanced`/`pd-ssd` (NVMe) | **`GVNIC` (`DQO_RDA`)** only; **`hyperdisk-balanced`** only | `virtio-net-pci`; NVMe / `virtio-blk` | `virtio-net-pci` (Phase A) + synthetic `gve` (Phase A4) | Boot disk read solely by UEFI firmware to load `BOOTAA64.EFI`; static `enum NicDevice { Virtio, Gvnic }` (`0` indirect calls). |

---

## 2. UEFI Boot, Exception Levels (`EL2 -> EL1t/EL1h`), Verified 4-Level `VMSA` Page Tables & Armv8 Memory Model

### 2.1 `BOOTAA64.EFI` Handoff, `EL2 -> EL1` Normalization, and Banked `SP_EL0` / `SP_EL1` Fault Isolation

#### PE32+ `0xAA64` Packaging & UEFI Secure Boot Authenticode
- **ESP Path & Machine Type:** `xtask` compiles `crates/kernel` for `aarch64-unknown-uefi` with `-C jump-tables=no` (`+reserve-x18` is enabled by default on `aarch64-unknown-uefi` per UEFI 2.10 §2.3.6.4), emitting a PE32+ image (`OptionalHeader.Magic = 0x020b`, `COFF.Machine = 0xAA64`) staged at `EFI/BOOT/BOOTAA64.EFI` (`8.3` FAT16 directory name `b"BOOTAA64EFI"` in [`xtask/src/disk.rs`](../xtask/src/disk.rs)).
- **Authenticode Reuse:** PE32+ Authenticode (`OID_SPC_PE_IMAGE_DATA` + SHA-256 + RSA-2048 PKCS#7 signature in `WIN_CERTIFICATE`, implemented in [`xtask/src/authenticode.rs`](../xtask/src/authenticode.rs)) hashes PE headers and sections identically across `0x8664` and `0xAA64`. Shielded GCE `t2a` and `c4a` VMs enroll the exact same `build/uws-secure-boot-db.der` X.509 `db` anchor.

#### Pre-`ExitBootServices` Discovery (`efi_main`)
Before calling `ExitBootServices(image, map_key)`, `efi_main(image: X0, st: X1)` runs single-threaded under firmware's 1:1 identity map:
1. Parses ACPI tables from `EFI_ACPI_20_TABLE_GUID`:
   - **`SPCR`**: PL011 / SBSA Generic UART physical base (`u64`, defaulting to `0x0900_0000` on QEMU `virt` if absent) so early boot diagnostics work before and after `ExitBootServices`.
   - **`MADT` (`"APIC"`)**: `GICD`, `GICR`, `GITS` physical bases and up to `64` enabled `GICC` vCPU descriptors (`mpidr_aff: u64`, matching BSP via `mrs x0, MPIDR_EL1 & 0x0000_00FF_00FF_FFFF`).
   - **`GTDT`**: Virtual EL1 Timer GSIV (`INTID 27`, level-sensitive active-low) and flags.
   - **`MCFG`**: PCIe ECAM configuration space physical base and bus range.
   - **`FADT` (`"FACP"`)**: `ARM_BOOT_ARCH` flags (`PSCI_COMPLIANT = bit 0`, `PSCI_USE_HVC = bit 1`).
2. Reads wall-clock epoch once via `st.runtime_services.get_time(&mut efi_time)` (converting via Verus-verified `uws_tls::x509::civil_to_unix_secs` and snapshotting `(boot_unix_secs, boot_cntvct = CNTVCT_EL0, cntfrq = CNTFRQ_EL0)`), and optionally locates an `EFI_RNG_PROTOCOL` (`3152bca5-eade-433d-862e-c01cdc291f44`) handle to draw a 64-byte pre-EBS hardware seed (`PRE_EBS_RNG_SEED`, scrubbed into `LIVE_DRBG` at boot).
3. Allocates `boot_seed_pa` (`BootSeedPage`) and `core0_ctrl_pa` (`Core0CtrlPage`) via `AllocatePages(AllocateAnyPages, EfiLoaderData, 1)`, then exits boot services.

#### Clean One-Way `EL2 -> EL1` Drop (`CurrentEL` Normalization)
Per UEFI 2.10 §2.3.6.1, firmware may enter `BOOTAA64.EFI` at either **`EL2`** (bare-metal / QEMU `virt` with `virtualization=on`) or **`EL1`** (GCE KVM on `t2a`/`c4a`, Apple HVF, QEMU `virt` default). Rather than maintaining dual `_EL2`/`_EL1` VHE (`E2H = 1`) code paths, `uws` normalizes to **`EL1`** immediately after `ExitBootServices`:

```text
mrs  x9, CurrentEL
lsr  x9, x9, #2
cmp  x9, #2
b.ne 1f                          // If CurrentEL == 1, already at EL1 (reject 0 or 3)

// --- Running at EL2: configure clean pass-through to AArch64 EL1 ---
mrs  x10, MIDR_EL1
msr  VPIDR_EL2, x10
mrs  x10, MPIDR_EL1
msr  VMPIDR_EL2, x10
mov  x10, #(1 << 31)             // HCR_EL2.RW = 1 (EL1 is AArch64; E2H=0, TGE=0, IMO/FMO/AMO=0)
msr  HCR_EL2, x10
mrs  x10, CNTHCTL_EL2
orr  x10, x10, #0x3              // EL1PCTEN | EL1PCEN: allow EL1 physical timer/counter reads
msr  CNTHCTL_EL2, x10
msr  CNTVOFF_EL2, xzr            // Zero virtual counter offset
mov  x10, #0x33ff                // Architectural RES1 bits in non-E2H CPTR_EL2, TFP=0 (no SIMD trap)
msr  CPTR_EL2, x10
msr  HSTR_EL2, xzr
msr  VTTBR_EL2, xzr
// Enable GICv3 system registers for EL1 when EL2 SRE is implemented:
mrs  x10, ICC_SRE_EL2
orr  x10, x10, #0x9              // Enable (bit 3) | SRE (bit 0)
msr  ICC_SRE_EL2, x10
// Clean & invalidate live kernel image caches if EL2 MMU was active before dropping to MMU-off EL1:
mov  x10, #0x30d00800            // Safe RES1 baseline SCTLR_EL1 (MMU M=0, C=0, I=0, EE=0)
msr  SCTLR_EL1, x10
adr  x10, 1f
msr  ELR_EL2, x10
mov  x10, #0x3c5                 // SPSR_EL2: D=1, A=1, I=1, F=1 (all masked) | M[3:0]=0b0101 (EL1h)
msr  SPSR_EL2, x10
isb
eret
1:
```

#### Why Normal Kernel Code Runs in `EL1t` (`SP_EL0`) with `SP_EL1` as the Dedicated 16 KiB Fault Stack
On `x86_64`, `TSS.IST1` (`DF_STACK`, 16 KiB) automatically switches `RSP` on `#DF`, `#PF`, and `#NMI` so a stack overflow hitting `KERNEL_STACK`'s unmapped bottom guard page never double-faults trying to push an exception frame onto the guard page. **AArch64 has no TSS or IST**: if steady-state code ran in `EL1h` (`PSTATE.SPSel = 1`, using `SP_EL1`), any synchronous Data Abort caused by `SP_EL1` overflowing into `KERNEL_STACK`'s bottom guard page would enter `VBAR_EL1 + 0x200` **still using the overflowed `SP_EL1`**, immediately triggering a recursive fault loop on the handler prologue's first `stp`!

Armv8-A provides an architectural zero-overhead replacement via banked `SP_EL0` / `SP_EL1`:
- Whenever **any** exception is taken *to* `EL1` (regardless of whether `PSTATE.SPSel` was `0` or `1`), **hardware automatically forces `PSTATE.SPSel = 1` (`SP_EL1`)** before fetching the first vector instruction, and dispatches to distinct vector offsets depending on the interrupted stack-pointer selection!
- Therefore, `uws` configures:
  1. **`SP_EL1 = fault_stack_top`** (`GuardedFaultStack`: 4 KiB unmapped `fault_guard` + **16 KiB** usable `RW- | PXN | UXN` stack, replacing x86 `IST1` `DF_STACK`).
  2. **`SPSel = 0` (`EL1t`)** with **`SP` (`SP_EL0`) = `kernel_stack_top`** (`GuardedKernelStack`: 4 KiB unmapped `k_guard` + **512 KiB** usable `RW- | PXN | UXN` stack + 4 KiB unmapped `k_top_guard`; AAPCS64 needs **no** 4 KiB `home_page` because AAPCS64 has zero caller shadow space!).
  3. All post-boot steady-state code (`run_network`, `serve_loop`, `frontend_serve_loop`, `pod_vault_worker_loop`) executes at **`EL1t` (`CurrentEL == EL1, SPSel == 0, DAIF == 0b1111`)**.
  4. Any synchronous fault, SError, or unexpected exception from `EL1t` lands in **`VBAR_EL1 + 0x000..+0x180` ("Current EL with `SP_EL0`")**, where hardware has **already switched `SP` to the clean 16 KiB `SP_EL1` (`FAULT_STACK`)** with zero bytes written to `SP_EL0`! Meanwhile, any recursive fault *inside* the exception handler (`SPSel == 1`) lands in **`VBAR_EL1 + 0x200..+0x380` ("Current EL with `SP_ELx`")**, which bypasses stack pushes and immediately invokes `PSCI_SYSTEM_RESET` (`0x8400_0009`).

#### 2 KiB-Aligned 16-Entry `VBAR_EL1` Exception Vector Table (`align(2048)`)

| `VBAR_EL1` Offset | Source Group | Exception Type | Action & M2 Verification Status |
|---|---|---|---|
| `+0x000` | Current EL with `SP_EL0` (`EL1t` steady state) | Synchronous (`ESR_EL1`, `ELR_EL1`, `FAR_EL1`) | Hardware switches to `SP_EL1` (`16 KiB` `FAULT_STACK`); saves volatile GPRs; calls **M2-certified `uws_cpu_exception_handler(kind=0, esr, elr, far)`** → `scrub_live_secrets()` → `SGI 0` peer scrub → `PSCI_SYSTEM_RESET`. |
| `+0x080` | Current EL with `SP_EL0` (`EL1t`) | IRQ / vIRQ | Unreachable in steady state because `PSTATE.I == 1` globally (§3.2); defense-in-depth checks `ICC_IAR1_EL1 == 0` (`SGI 0` fatal scrub) or routes to fatal scrub & reset. |
| `+0x100` | Current EL with `SP_EL0` (`EL1t`) | FIQ / vFIQ | Defense-in-depth fatal scrub on `SP_EL1` → `PSCI_SYSTEM_RESET`. |
| `+0x180` | Current EL with `SP_EL0` (`EL1t`) | SError / vSError | Hardware switches to `SP_EL1`; calls M2-certified `uws_cpu_exception_handler(kind=3, esr, elr, far)` → `scrub_live_secrets()` → `PSCI_SYSTEM_RESET`. |
| `+0x200..+0x380` | Current EL with `SP_ELx` (`EL1h` inside handler) | Sync / IRQ / FIQ / SError | **Non-reentrant double-fault fast-stop:** zero stack pushes; masks `DAIFSet = #0xf`, issues `HVC #0` / `SMC #0` `PSCI_SYSTEM_RESET` (`X0 = 0x8400_0009`), loops on `wfi`. |
| `+0x400..+0x780` | Lower EL (`EL0` AArch64 / AArch32) | Sync / IRQ / FIQ / SError (8 entries) | Unreachable (`EL0` never entered; all pages `AP[1] == 0` & `UXN == 1`); routes to non-reentrant `PSCI_SYSTEM_RESET`. |

---

### 2.2 Verified Armv8-A 4-Level `4 KiB` `TTBR0_EL1` VMSA Page Tables (`crates/mmu-aarch64`)

`crates/mmu-aarch64` (`#![no_std]`, `#![forbid(unsafe_code)]`, zero `assume`/`admit`/`external_body`) mirrors [`crates/mmu`](../crates/mmu) 1-to-1 for the Armv8-A Virtual Memory System Architecture (VMSA, 4 KiB granule, 48-bit VA).

#### Exact System Register Configuration (`MAIR_EL1`, `TCR_EL1`, `SCTLR_EL1`)

1. **`MAIR_EL1` (`0x0000_0000_0000_00FF`):**
   - `Attr0` (`bits [7:0] = 0xFF`): **Normal Memory, Outer & Inner Write-Back Non-transient Read/Write-Allocate** (`0b1111_1111`). Used for `.text`, `.rdata`, `.data`, `.bss`, stacks, `BootSeedPage`, `Core0CtrlPage`, Stage 2 `Buddy{Pub,Sec,Ct}Zone`, and cache-coherent PCIe DMA rings (Arm SBSA `_CCA == 1`).
   - `Attr1` (`bits [15:8] = 0x00`): **`Device-nGnRnE`** (non-Gathering, non-Reordering, no Early Write Acknowledgement). Used strictly for MMIO BARs (`MMIO_NOTIFY_BASE`, `MMIO_ISR_BASE`, `gVNIC` `BAR0`/`BAR2`, PCIe ECAM, GICv3 `GICD`/`GICR`/`GITS`, PL011 UART, PL031 RTC).
2. **`TCR_EL1`:**
   - `T0SZ` (`bits [5:0] = 16`): $64 - 16 = 48$-bit `TTBR0_EL1` address range `[0x0000_0000_0000_0000, 0x0000_FFFF_FFFF_FFFF]` (`L0[47:39]` → `L1[38:30]` → `L2[29:21]` → `L3[20:12]`, identical 9-bit `0..512` indices to x86_64 `PML4 → PDPT → PD → PT`).
   - `EPD0` (`bit 7 = 0`), `IRGN0` (`bits [9:8] = 0b01` WB-WA), `ORGN0` (`bits [11:10] = 0b01` WB-WA), `SH0` (`bits [13:12] = 0b11` Inner Shareable), `TG0` (`bits [15:14] = 0b00` **`4 KiB` granule**).
   - **`EPD1` (`bit 23 = 1`):** Completely disables `TTBR1_EL1` hardware table walks (`TTBR1_EL1 = 0`). Every upper-half address (`VA[63:48] != 0`) faults in hardware without walking a single table.
   - `IPS` (`bits [34:32]`): Copied from `ID_AA64MMFR0_EL1.PARange[3:0]`, clamped to `0b001..=0b101` (`36..=48` bits). Under non-`LPA2` 4 KiB VMSA (`TCR_EL1.DS = 0`), L3 physical output addresses occupy **`bits [47:12]`** (`PAGE_MASK = 0x0000_FFFF_FFFF_F000`), while **`bits [50:48]` are architectural `RES0`** (unlike x86_64's 52-bit `0x000F_FFFF_FFFF_F000`).
   - **`TBI0` (`bit 37 = 0`):** Top Byte Ignore disabled so non-zero `VA[63:48]` always triggers a Translation/Address-Size Fault.
   - **`HA` (`bit 39 = 0`) & `HD` (`bit 40 = 0`):** Hardware Access-Flag and Dirty-Bit management **disabled**. Unlike x86_64 (whose page walker writes `A=1`/`D=1` to RAM PTEs), the Armv8 MMU table walker **never writes to `PageTableArena` memory**!
3. **`SCTLR_EL1`:**
   - `M = 1` (MMU on), `A = 0` (unaligned Normal memory accesses allowed; Device-nGnRnE still enforces alignment in hardware), `C = 1` (D-cache on), `SA = 1` & `SA0 = 1` (hardware 16-byte `SP_EL1`/`SP_EL0` alignment check), `I = 1` (I-cache on), **`WXN = 1` (`bit 19`: hardware-enforced global Write-implies-Execute-Never!)**, `EE = 0` & `E0E = 0` (little-endian).

#### Exact Armv8-A 4 KiB VMSA Descriptor Bit Layouts

```text
L0 / L1 / L2 Table Descriptor (bits [1:0] == 0b11):
 63    62 61   60         59        58:51  50:48  47                              12  11:2  1  0
+---+--------+----------+----------+------+------+----------------------------------+------+--+--+
|NS |APTable | UXNTable | PXNTable | Ign  | RES0 |   Next-Level Table PA [47:12]    | Ign  | 1| 1|
| 0 |  0b01  |    1     |    0     |  0   |  0   |   (4 KiB aligned, < 2^max_pa)    |  0   |  |  |
+---+--------+----------+----------+------+------+----------------------------------+------+--+--+
INTER_TABLE_FLAGS = 0x3000_0000_0000_0003:
  - APTable = 0b01 (EL0 access hierarchically forbidden across entire subtree)
  - UXNTable = 1   (EL0 execution hierarchically forbidden across entire subtree)
  - PXNTable = 0   (deferred to L3 leaf PXN bit)

L3 4 KiB Page Descriptor (bits [1:0] == 0b11; note 0b01 is RESERVED/FAULT at L3!):
 63:55   54    53    52    51   50:48  47                        12  11   10  9:8   7:6  5  4:2   1:0
+------+-----+-----+-----+-----+------+----------------------------+----+----+----+-----+--+-----+---+
| Ign  | UXN | PXN |Contg| DBM | RES0 |    Output Frame PA [47:12] | nG | AF | SH | AP  |NS|Attr |1 1|
|  0   |  1  | 0/1 |  0  |  0  |  0   |                            | 1  | 1  |    |     |0 |Indx |   |
+------+-----+-----+-----+-----+------+----------------------------+----+----+----+-----+--+-----+---+
```

Exact 64-bit L3 leaf permission profiles proved in `uws-mmu-aarch64` (`lemma_fixed_vmsa_leaf_flags`):

| Profile | `UXN` (54) | `PXN` (53) | `nG` (11) | `AF` (10) | `SH[9:8]` | `AP[7:6]` | `AttrIndx[4:2]` | `Bits[1:0]` | Exact 64-Bit Flag Mask | Regions |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **Kernel Code (`EL1 R-X`)** | `1` | `0` | `1` | `1` | `0b11` (ISH) | `0b10` (EL1 RO) | `0b000` (Normal WB) | `0b11` | **`0x0040_0000_0000_0F83`** | `.text` only |
| **Kernel Read-Only (`EL1 R--`)** | `1` | `1` | `1` | `1` | `0b11` (ISH) | `0b10` (EL1 RO) | `0b000` (Normal WB) | `0b11` | **`0x0060_0000_0000_0F83`** | PE headers, `.rdata`, `BOOT_SEED`, `CORE0_CTRL_READ`, `BUDDY_RX_*`, locked `ARENA` |
| **Kernel Read-Write (`EL1 RW-`)** | `1` | `1` | `1` | `1` | `0b11` (ISH) | `0b00` (EL1 RW) | `0b000` (Normal WB) | `0b11` | **`0x0060_0000_0000_0F03`** | `.data`, `.bss`, `KERNEL_STACK`, `FAULT_STACK`, `CORE0_CTRL_WRITE`, `BUDDY_TX_*` |
| **Device MMIO RW (`EL1 RW- Dev`)** | `1` | `1` | `1` | `1` | `0b00` | `0b00` (EL1 RW) | `0b001` (nGnRnE) | `0b11` | **`0x0060_0000_0000_0C07`** | `MMIO_NOTIFY_BASE`, `MMIO_UART_BASE`, boot ECAM/GIC/BARs |
| **Device MMIO RO (`EL1 R-- Dev`)** | `1` | `1` | `1` | `1` | `0b00` | `0b10` (EL1 RO) | `0b001` (nGnRnE) | `0b11` | **`0x0060_0000_0000_0C87`** | `MMIO_ISR_BASE` |

#### Fixed Virtual Memory Map Parity (`L0[0] → L1[5] → L2[0, 256..259]`)
Because 48-bit 4 KiB VMSA uses the **exact same 9-bit `L0/L1/L2/L3` index split** as 4-level `x86_64`, every fixed VMA in [`crates/mmu/src/walk.rs`](../crates/mmu/src/walk.rs) and [`crates/ct-dag/src/pe.rs`](../crates/ct-dag/src/pe.rs) stays at the **exact same virtual address** (`MMIO_NOTIFY_BASE = 0x1_6000_0000`, `MMIO_ISR_BASE = 0x1_6000_2000`, `MMIO_UART_BASE = 0x1_6000_3000` replacing `MMIO_LAPIC_BASE` since GICv3 `ICC_*_EL1` uses system registers with zero MMIO!, `BOOT_SEED_BASE = 0x1_6000_4000`, `CORE0_CTRL_READ_BASE = 0x1_6000_5000`, `CORE0_CTRL_WRITE_BASE = 0x1_6000_6000`, `BOOT_SCRATCH_BASE = 0x1_6010_0000`, `BUDDY_TX_{PUB,SEC,CT}_VMA = 0x1_6020_0000` in `L2[257]`, `442`-page unmapped `BUDDY_GUARD_VMA`, `BUDDY_RX_{PUB,SEC,CT}_VMA = 0x1_6040_0000` in `L2[258]`, and `AP_ARENA_AUDIT_BASE = 0x1_6060_0000` in `L2[259]`).

#### Break-Before-Make (BBM) & TLB Invalidation Discipline
Armv8-A VMSA requires **Break-Before-Make** whenever modifying an active valid descriptor's output address, memory attributes, or block size (`BOOT_SCRATCH_BASE` remap/unmap), and requires Inner-Shareable TLB + barrier synchronization after permission tightening (`lock_vma_range_ro`):
- **Remapping `BOOT_SCRATCH_BASE`:** `pte = 0` → `dsb ishst` → `tlbi vae1is, (va >> 12)` → `dsb ish` → `isb` → write new valid L3 descriptor → `dsb ishst` → `isb`.
- **Initial `TTBR0_EL1` Activation & `lock_arena_ro_and_flush`:** `dsb ishst` → `msr mair_el1, ...` → `msr tcr_el1, ...` → `msr ttbr0_el1, l0_pa` → `isb` → `tlbi vmalle1is` → `dsb ish` → `isb` → enable `SCTLR_EL1.{M,C,I,SA,SA0,WXN}` → `isb` (followed by `ic ialluis; dsb ish; isb` once before AP release).

#### Mechanized Verus Theorems in `crates/mmu-aarch64`

```rust
/// Architectural 4-level 4 KiB-granule Armv8-A `TTBR0_EL1` walk (`T0SZ = 16, EPD1 = 1, TBI0 = 0, HA = 0, HD = 0`).
/// Models `VA < (1 << 48)`, `RES0` bits `[50:48]`, hierarchical `APTable[62:61]`, `UXNTable[60]`,
/// `PXNTable[59]`, L1 (1 GiB) & L2 (2 MiB) block descriptors (`bits[1:0] == 0b01`), L3 4 KiB page
/// descriptors (`bits[1:0] == 0b11`, rejecting `0b01` at L3!), `AF == 1` check (faults to `None` when
/// `AF == 0` under `TCR_EL1.HA == 0`), `SCTLR_EL1.WXN == 1`, and Armv8's rule that EL0-writable
/// implies EL1 `PXN`.
pub open spec fn spec_translate_4level_vmsa(
    l0: &PageTable,
    pool: &[PageTable; PT_POOL_PAGES],
    pool_base: u64,
    pool_used: int,
    wxn_enabled: bool,
    vaddr: u64,
) -> Option<VmsaTranslation>;
```

1. **Global `W^X` & `PXN`/`UXN` Enforcement (`lemma_wf_implies_global_wx`):** For every `va: u64`, `spec_translate_4level_vmsa_arena(arena, va)` never yields `writable && executable` (even with `wxn_enabled == false`, and doubly enforced in hardware by `SCTLR_EL1.WXN == 1`), always sets `uxn == true` (`!el0_executable`), and forces `pxn == true` on every writable or `Device-nGnRnE` page.
2. **EL1-Only, Non-Global, Non-Block, `AF`-Preset & `PARange` Bounds (`lemma_wf_implies_el1_only`):** Every translated page has `!el0_readable && !el0_writable && !el0_executable`, `!global` (`nG == 1`), `!is_block`, `af == true` (so zero Access Flag Faults can ever occur under `TCR_EL1.HA == 0`), `phys != 0`, and `phys < spec_phys_limit(arena.max_phys_bits)` (`max_phys_bits <= 48`, `RES0` bits `[50:48] == 0`).
3. **2 MiB Block Splitting Soundness (`lemma_split_2mb_block_preserves_translation`):** Splitting an L2 `0b01` 2 MiB block into an L2 `0b11` table descriptor (`INTER_TABLE_FLAGS`) + 512 L3 `0b11` 4 KiB page descriptors preserves every byte translation across `[base, base + 2 MiB)`.
4. **Stage 1 Same-VMA `TTBR0_EL1[c]` SMP Isolation (`theorem_smp_same_vma_ttbr0_isolation` & `verify_smp_arenas_isolated_exec`):** Proves `(I-1)` per-core `wf()` + `AF` preset, `(I-2)` global page-table self-immutability (no core maps any core's `l0_base` or `pool[0..128]` writable), `(I-3)` shared-RO immutability (`.text`, `.rdata`, PE headers, `BOOT_SEED_PAGE`), `(I-4)` single-writer exclusivity & `PXN` (`core0_ctrl_pa` + buddy slabs), and `(I-5)` cross-core private RAM non-interference (any physical frame mapped by `c1 < c2` is shared-RO, single-writer, or `Device-nGnRnE` + `PXN` MMIO).
5. **Stage 2 Buddy-Pod Isolation (`theorem_smp_buddy_pod_isolation` & `verify_buddy_pods_isolated_exec`):** Proves `L2[257]` (`BUDDY_TX_{PUB,SEC,CT}_VMA`, `70` pages `EL1 RW- | PXN | UXN`), `442`-page unmapped `BUDDY_GUARD_VMA`, and `L2[258]` (`BUDDY_RX_{PUB,SEC,CT}_VMA`, `70` pages `EL1 R-- | PXN | UXN` aliased solely to sibling `c ^ 1` or `standalone_rx_dummy_pa`), with zero cross-pod aliasing across all $2^{48}$ canonical VAs.
6. **Stage 2.5 Hardware-MMU Pod Key-Vault Isolation (`theorem_smp_pod_vault_isolation` & `verify_pod_vault_isolated_exec`):** Proves Frontend Core `2p` (`TTBR0_EL1[2p]`) unmaps `LIVE_TLS_CFG + 0x2000` (`LongTermKeyVault`) and maps zero VAs to any Vault Core's physical vault frame, while Vault Core `2p + 1` (`TTBR0_EL1[2p + 1]`) unmaps `MMIO_NOTIFY_BASE`, `MMIO_ISR_BASE`, `LIVE_NET`, `BUFFERS`, `{RX,TX}_QUEUE_MEM`, and `SG_TX_HDRS`.

---

### 2.3 Critical Memory-Model Transition: `x86-TSO` → Armv8 Weakly-Ordered Memory (`aarch64.cat`)

Under `x86-TSO`, hardware automatically preserves `Load → Load`, `Load → Store`, and `Store → Store` program order (`[R];po;[RW]` and `[W];po;[W]`), so Rust `Ordering::Acquire` and `Ordering::Release` compile to plain `mov`. Under **Armv8 Weakly-Ordered Memory** (formalized in Arm's official `aarch64.cat` axiomatic model, Arm ARM DDI 0487 §B2.3), plain `LDR` and `STR` to different addresses may reorder freely in all four combinations (`R→R`, `R→W`, `W→R`, `W→W`). Armv8 provides **one-way half-barriers**—**`LDAR` (`Load-Acquire`, `[A]`)** and **`STLR` (`Store-Release`, `[L]`)**—whose exact `Barrier-ordered-before` (`bob`) edges in `aarch64.cat` are:

$$\text{bob}_{\text{acq/rel}} = [A];\,\text{po};\,[M] \;\cup\; [M];\,\text{po};\,[L] \;\cup\; [L];\,\text{po};\,[A]$$

where $[M] = [R \cup W]$ is any memory access. **Notice what is NOT in $\text{bob}$:**
- $[L];\,\text{po};\,[W] \notin \text{bob}$: a plain store *after* `STLR` **can float BEFORE `STLR`**!
- $[R];\,\text{po};\,[A] \notin \text{bob}$: a plain load *before* `LDAR` **can float AFTER `LDAR`**!

Auditing all three shared-memory / DMA protocols in `uws` against `aarch64.cat` yields exact, `DSB`-free, `LDXR/STXR`-free designs:

#### 1. Stage 1 `Core0CtrlPage` Seqlock (`publish_core0_ctrl` & `poll_core0_ctrl_ap` in [`crates/kernel/src/serve.rs`](../crates/kernel/src/serve.rs#L1413-L1508))
- **Bug if naively recompiled from `x86-TSO`:**
  - In live `publish_core0_ctrl` (line 1423), Core 0 executes `page.seq.store(seq + 1, Ordering::Release)` (`STLR`) followed by `write_volatile` (`STR`) to `unix_secs`, `stek_epoch`, `ip`, `ipv6_addr`, and finally `page.seq.store(seq + 2, Ordering::Release)` (`STLR`). Because $[L]\,(\text{seq}+1);\,\text{po};\,[W]\,(\text{payload}) \notin \text{bob}$, Core 0's payload `STR`s can become visible to APs **before** `seq + 1` becomes odd!
  - In live `poll_core0_ctrl_ap` (line 1462), APs execute `s1 = page.seq.load(Acquire)` (`LDAR`), `read_volatile` (`LDR`) of payload fields, and `s2 = page.seq.load(Acquire)` (`LDAR`). Because $[R]\,(\text{payload});\,\text{po};\,[A]\,(s_2) \notin \text{bob}$, the second `LDAR(s2)` can execute **before** the payload `LDR`s finish, returning `s1 == s2` (even) on a torn snapshot!
- **Zero-`DSB`, Zero-`DMB`, Zero-`LDXR/STXR` Armv8 Seqlock Solution:**
  Pack `Core0CtrlPage`'s 64-byte broadcast payload (`unix_secs` through `ipv6_phase`) into eight aligned `AtomicU64` slots `words: [AtomicU64; 8]`:
  - **Core 0 Writer (`publish_core0_ctrl`):**
    1. `page.seq.store(seq + 1, Ordering::Relaxed)` (`STR`, `[W]`)
    2. For `k in 0..8`: `page.words[k].store(w[k], Ordering::Release)` (**`STLR`**, `[L]`)
    3. `page.seq.store(seq + 2, Ordering::Release)` (**`STLR`**, `[L]`)
    - *Proof in `aarch64.cat`:* Because every `words[k]` store is `[L]` and `[M]; po; [L]` $\subseteq \text{bob}$, `[W](seq + 1) ->bob [L](words[0]) ->bob ... ->bob [L](words[7]) ->bob [L](seq + 2)` forms a strict total `bob` chain with **zero `DMB` and zero `DSB`**!
  - **AP Reader (`poll_core0_ctrl_ap`):**
    1. `let s1 = page.seq.load(Ordering::Acquire)` (**`LDAR`**, `[A]`); if `(s1 & 1) != 0`, `arch::yield_cpu(); continue;`
    2. For `k in 0..8`: `w[k] = page.words[k].load(Ordering::Acquire)` (**`LDAR`**, `[A]`)
    3. `let s2 = page.seq.load(Ordering::Relaxed)` (`LDR`, `[R]`); accept iff `s1 == s2 && s1 != 0`.
    - *Proof in `aarch64.cat`:* Because `s1` is `[A]` and every `words[k]` load is `[A]`, `[A]; po; [M]` $\subseteq \text{bob}$ gives `[A](s1) ->bob [A](words[k])` **and** `[A](words[k]) ->bob [R](s2)` for every `k in 0..8`! Nine `LDAR`s + one `LDR`, zero fences, 100% wait-free!

#### 2. Stage 2 & Stage 2.5 `Buddy{Pub,Sec,Ct}Zone` SPSC Rings ([`crates/net/src/buddy.rs`](../crates/net/src/buddy.rs), [`crates/kernel/src/serve.rs`](../crates/kernel/src/serve.rs#L240-L750))
Every slot `s in 0..16` is a Single-Producer / Single-Consumer state machine coordinated by monotonic 64-bit sequence numbers `req_seq`, `done_seq`, and `free_seq` across Normal Inner-Shareable WB-WA pages (`MAIR Attr0 = 0xFF, SH = 0b11`):
- **Request Submit (Requester Core `c`):** Plain `STR`s into `BUDDY_TX_PUB.out_reqs[s]`, `hs_client_hello_wire[hs]`, and `BUDDY_TX_SEC.out_aead_keys[s]` (`[W]`), followed by `buddy_atomic_store_release(&req_seq)` → **`STLR`** (`[L]`). Satisfies `[W]; po; [L]` $\in \text{bob}$ unchanged!
- **Request Poll & Response Publish (Worker/Vault Core `c ^ 1`):** `buddy_atomic_load_acquire(&req_seq)` → **`LDAR`** (`[A]`), followed by plain `LDR`s from `BUDDY_RX_PUB` and `BUDDY_RX_SEC` (`[R]`) (`[A]; po; [R]` $\in \text{bob}$!); then plain `STR`s into `BUDDY_TX_CT.ct_slots[s]`, `BUDDY_TX_SEC.out_hs_secrets[hs]`, and `BUDDY_TX_PUB.out_resps[s]` (`[W]`), followed by `buddy_atomic_store_release(&done_seq)` → **`STLR`** (`[L]`) (`[W]; po; [L]` $\in \text{bob}$!).
- **Response Harvest & Slot Free (Requester Core `c`):** `buddy_atomic_load_acquire(&done_seq)` → **`LDAR`** (`[A]`), followed by reading `BUDDY_RX_PUB.out_resps[s]`, `BUDDY_RX_SEC.out_hs_secrets[hs]`, or `BUDDY_RX_CT.ct_slots[s]` (`[A]; po; [R]` $\in \text{bob}$!), and releasing the slot via `buddy_atomic_store_release(&free_seq)` → **`STLR`** (`[RW]; po; [L]` $\in \text{bob}$!).
- **Result:** All three Buddy SPSC transitions (`req_seq`, `done_seq`, `free_seq`) compile directly to **`LDAR` / `STLR` with zero `DSB`, zero `DMB`, and zero `LDXR`/`STXR` atomics!**

#### 3. PCIe NIC DMA Rings, `SG-2` Multi-Core Cumulativity & `Device-nGnRnE` MMIO Doorbells
Under Arm SBSA (`_CCA = 1`), the PCIe root complex participates in hardware cache coherency in the **Outer Shareable (`OSH`)** domain, so Normal WB-WA DMA buffers (`BUFFERS.{rx,tx}`, `{RX,TX}_QUEUE_MEM`, `SG_TX_HDRS`, `BUDDY_RX_CT`) require **zero `DC CIVAC` cache-line flushes**. However, Armv8 does **not** order Normal WB-WA stores before a `STRH`/`STR` to a **`Device-nGnRnE`** MMIO doorbell (`MMIO_NOTIFY_BASE` / `gVNIC` `BAR2`) without an explicit barrier:

```mermaid
sequenceDiagram
  participant W as "Buddy/Vault Core (c ^ 1)"
  participant F as "Frontend Core (c)"
  participant NIC as "PCIe NIC DMA (Virtio / gVNIC)"

  W->>W: "STR ciphertext to BUDDY_TX_CT (Normal WB-WA)"
  W->>F: "STLR done_seq to BUDDY_TX_PUB"
  F->>F: "LDAR done_seq from BUDDY_RX_PUB"
  F->>F: "STR L2/L3/L4 header to SG_TX_HDRS + TxDesc to TX_QUEUE_MEM"
  F->>F: "DMB OSHST + STRH avail.idx (or DQO tail)"
  F->>F: "DSB OSHST (or DMB OSH) -- A-cumulative Normal->Device fence!"
  F->>NIC: "STRH / STR doorbell to MMIO_NOTIFY_BASE (Device-nGnRnE)"
  NIC->>W: "Coherent PCIe DMA read of slab_phys[c^1]+0x6000 & SG_TX_HDRS"
```

- **TX Enqueue & Doorbell (`push_avail` + `notify_queue`):**
  1. Write descriptors (`VirtqDesc` / `gve` TX desc) and packet bytes to Normal WB-WA RAM.
  2. Execute `dmb oshst` (Linux `dma_wmb()`) before storing `avail.idx` (or use `STLRH` on `avail.idx`).
  3. If `VIRTIO_RING_F_EVENT_IDX` is active, execute `dmb osh` (`Store → Load` ordering so `avail.idx` is globally visible before reading `used.avail_event`, replacing x86's `fence(SeqCst)` + `lfence`!).
  4. Immediately before writing the `Device-nGnRnE` MMIO doorbell (`mmio_write_u16` / `mmio_write_u32` at `MMIO_NOTIFY_BASE`), execute **`dsb oshst`** (or **`dmb osh`**): by Armv8 Multi-Copy Atomicity and barrier A-cumulativity, **even in `SG-2` zero-copy striping where Core `c` never read `BUDDY_RX_CT` bytes itself**, Core `c ^ 1`'s `BUDDY_TX_CT` stores (`W1 ->po STLR(done_seq) ->rf LDAR(done_seq) ->po DMB OSH ->po STRH(doorbell)`) are guaranteed visible to the Outer-Shareable PCIe DMA engine before the doorbell write reaches the NIC!
- **RX / TX Completion Poll (`pop_used` / `gve` CQ):**
  Read `used.idx` (or `gve` `flags_seq` / `generation` bit) via **`LDARH` / `LDARB`** (or follow `read_volatile` with **`dmb oshld`**, Linux `dma_rmb()`), guaranteeing the CPU never speculatively reads `used.ring[i]` or `BUFFERS.rx` payload bytes before observing the NIC's completion index update.

---

## 3. Interrupts, Timers, PSCI SMP Bring-Up & Virtio-Net / `gVNIC` on GCE Arm

### 3.1 ACPI Discovery (`MADT`, `GTDT`, `MCFG`, `SPCR`, `FADT`), Clocks & Dual-Source Hardware Entropy

| Subsystem | Legacy `x86_64` Implementation | `aarch64-unknown-uefi` SBBR/SBSA Replacement |
|---|---|---|
| **Serial Console (`Serial`)** | `16550A` I/O port `0x3F8..=0x3FD` (`IN`/`OUT`) | **`SPCR`-discovered Arm PL011 / SBSA Generic UART** mapped at fixed `MMIO_UART_BASE = 0x1_6000_3000` (`Device-nGnRnE`): poll `UARTFR` (`+0x018`, `TXFF = bit 5 == 0`, bounded 100k `yield`s), write `u32` byte to `UARTDR` (`+0x000`). **Zero baud-rate divider registers touched** (SBSA Generic UART mandates pre-initialized console). |
| **PCI Config Space (`pci.rs`)** | Legacy I/O ports `0xCF8` / `0xCFC` | **`MCFG`-discovered PCIe ECAM MMIO** (mapped `Device-nGnRnE` during boot, **unmapped** from all `TTBR0_EL1[c]` before `ARENA` lock-down): `pa = ecam_base + ((bus as u64) << 20) + ((dev as u64) << 15) + ((func as u64) << 12) + (offset as u64)`. |
| **Interrupt Topology (`acpi.rs`)** | `MADT` Types `0` (LAPIC) & `9` (x2APIC) | **`MADT` Types `0x0B` (`GICC`: 64-bit `MPIDR`), `0x0C` (`GICD`), `0x0E` (`GICR` range), and `0x0F` (`GITS` MSI-X translator)**. Fails safe to `num_cores = 1` on corrupt checksum. |
| **Monotonic Timer & Periodic Wakeup** | `RDTSC` + 8254 PIT calibration of LAPIC timer | **Arm Generic Timer (`GTDT`, Virtual Timer PPI `INTID 27`):** `CNTFRQ_EL0` gives exact hardware Hz with **zero calibration**! `ISB; MRS X0, CNTVCT_EL0` replaces `RDTSC`; `MSR CNTV_TVAL_EL0, (cntfrq / 1000)` + `CNTV_CTL_EL0 = 1` arms exact 1 ms (or tickless deadline) wakeups. |
| **Wall-Clock UTC (`unix_time_secs`)** | `MC146818` CMOS RTC I/O ports `0x70`/`0x71` | Pre-EBS `RuntimeServices->GetTime()` snapshot `(boot_unix, boot_cntvct, cntfrq)` advancing monotonically via `boot_unix + (CNTVCT_EL0 - boot_cntvct) / cntfrq`, cross-checked against optional ACPI `ARMH0011` **PL031** `RTCDR` (`u32` Unix seconds) across VM suspend/resume (`2025..=2099` guard preserved). |
| **Hardware CSPRNG (`hardware_entropy_32`)** | `RDRAND` + `RDSEED` (`CPUID` gated, fail-closed) | **Dual-source fail-closed mixer:** (1) When `ID_AA64ISAR0_EL1.RNDR >= 1` (**Axion `c4a`**), draws 256 bits of `RNDR` (`S3_3_C2_C4_0`) + 256 bits of `RNDRRS` (`S3_3_C2_C4_1`, retrying while `PSTATE.Z == 1`) with stuck-word `0`/`!0`/4×-repeat CT checks; (2) When PCI **`virtio-rng` (`0x1AF4:0x1005` / `0x1044`)** is present (**Altra `t2a`**, **Axion `c4a`**, **QEMU `virt`**), drains 32 bytes from a dedicated 1-queue static `.bss` entropy ring (`RNG_QUEUE_MEM` + 64 B `RNG_DMA_BUF`) mixed with pre-EBS `EFI_RNG_PROTOCOL` seed + `CNTVCT_EL0` + MAC + counter through `SHA-256`. Fails closed (`scrub_live_secrets` + `PSCI_SYSTEM_RESET`) if neither `FEAT_RNG` nor healthy `virtio-rng` responds! |

### 3.2 GICv3 System-Register Interface, ITS MSI-X, and Synchronous `DAIF.I = 1` `WFI` Wakeup

#### Synchronous `WFI` Wakeup with `PSTATE.DAIF == 0b1111` Globally Masked!
On `x86_64`, `HLT` with `RFLAGS.IF == 0` never wakes on maskable interrupts, forcing `arch::idle_wait` to execute `sti; hlt; cli`, push a 40-byte hardware IRQ frame onto `RSP`, jump asynchronously to `uws_irq_eoi_isr`, execute `iretq`, and rely on `H-IRQ-1` for the 1-instruction `iretq → cli` shadow gap.

**Armv8-A eliminates this entire class of complexity in hardware** (Arm ARM DDI 0487 §D1.16.2 *"Wait For Interrupt wakeup events"*):
> When `PSTATE.I == 1` (`DAIF.I` masked), any physical Group 1 IRQ enabled at the GICv3 Redistributor/ITS whose priority is higher than `ICC_PMR_EL1` (`prio < 0xFF`, with `ICC_IGRPEN1_EL1.Enable == 1`) **is an architectural `WFI` wakeup event** that wakes the core and **falls through synchronously to `PC + 4` without taking an IRQ exception vector!**

Consequently, `arch::idle_wait()` on AArch64 keeps **`PSTATE.DAIF = 0b1111` (`D, A, I, F` 100% masked) at every instruction in the entire post-boot binary**:

```rust
/// Sleep until Virtual Timer PPI (INTID 27), NIC MSI-X LPI (INTID >= 8192), or Fatal SGI 0
/// becomes pending at the GICv3 CPU interface, then acknowledge & EOI synchronously with
/// `PSTATE.DAIF == 0b1111` kept masked throughout!
#[inline(never)]
pub fn idle_wait() {
    // SAFETY: `PSTATE.I == 1` remains masked; `dsb sy; wfi` wakes synchronously on pending Group 1 IRQs.
    unsafe { core::arch::asm!("dsb sy", "wfi", "isb", options(nomem, nostack, preserves_flags)) };
    for _ in 0..8 {
        let intid: u64;
        unsafe { core::arch::asm!("mrs {0}, icc_iar1_el1", out(reg) intid, options(nomem, nostack, preserves_flags)) };
        let id = (intid & 0x00ff_ffff) as u32;
        if id >= 1020 && id < 8192 {
            break; // 1023 = no more pending interrupts
        }
        if id == SGI_FATAL_SCRUB_INTID {
            // Peer core panicked/faulted and broadcast SGI 0 via ICC_SGI1R_EL1!
            crate::scrub_live_secrets();
            halt_forever();
        }
        if id == TIMER_VIRT_PPI_INTID {
            // Rearm 1 ms (1000 Hz) Generic Virtual Timer deadline (`CNTV_TVAL_EL0`).
            rearm_virtual_timer_1ms();
        }
        unsafe {
            core::arch::asm!(
                "msr icc_eoir1_el1, {0}",
                "isb",
                in(reg) intid,
                options(nomem, nostack, preserves_flags)
            );
        }
    }
}
```

And at the top of every `serve_loop` / `pod_vault_worker_loop` poll iteration (outside `WFI`), a 2-instruction non-destructive check of `ICC_HPPIR1_EL1` (`mrs x9, icc_hppir1_el1; cbz x9, peer_fatal_scrub_entry`, where `INTID == 0` is `SGI 0`!) guarantees busy cores also observe a peer core's `msr icc_sgi1r_el1, #(1 << 40)` (`IRM = 1` All-Excluding-Self, `INTID = 0`) fatal scrub broadcast within `< 1 µs`—with **zero steady-state GIC MMIO pages mapped**!

#### Boot-Only GICv3 Distributor, Redistributor & ITS MSI-X Programming
During single-threaded Core 0 boot (before `unmap_boot_mmio_ranges()` unmaps `GICD`, `GICR`, and `GITS` from steady-state `TTBR0_EL1`):
1. **`GICD`:** Enable Affinity Routing (`GICD_CTLR.ARE_NS = 1`) and Non-secure Group 1 (`EnableGrp1NS = 1`).
2. **Per-Core `GICR`:** Clear `GICR_WAKER.ProcessorSleep`, poll `ChildrenAsleep == 0`; assign `SGI 0` (`prio = 0x10`) and `PPI 27` (`prio = 0x80`) to Non-secure Group 1 (`GICR_IGROUPR0 |= (1 << 27) | 1`, `GICR_ISENABLER0 = (1 << 27) | 1`); configure static `.bss` LPI Property Table (`GICR_PROPBASER`, 4 KiB covering LPIs `8192..8320`) and 64 KiB-aligned LPI Pending Table (`GICR_PENDBASER`), setting `GICR_CTLR.EnableLPIs = 1`.
3. **`GITS` (for PCIe MSI-X `Cap 0x11` on `VirtioNet` / `gVNIC` / `virtio-rng`):** Allocate boot-only `.bss` Device/Collection/Command Queue/ITT tables; submit `MAPD(PCI_RID, itt_pa)` → `MAPC(ICID = c, rdbase[c])` → `MAPTI(PCI_RID, EventID = vec_idx, pINTID = 8192 + vec_idx, ICID = c)` → `INV` → `SYNC`; program each PCI MSI-X table entry with `msg_addr = gits_phys_base + 0x10040` (`GITS_TRANSLATER`) and `msg_data = vec_idx`! (When `GITS` is absent on minimal QEMU configs without `its=on`, falls back cleanly to GICv2m `MADT Type 0x0D` or `CNTV_TVAL_EL0` 1000 Hz poll wakeup.)

---

### 3.3 PSCI (`HVC #0` / `SMC #0` `CPU_ON` `0xC400_0003`) Direct 64-Bit SMP Bring-Up

On `x86_64`, [`crates/kernel/src/smp.rs`](../crates/kernel/src/smp.rs#L323-L447) has to carve a `< 1 MiB` `[0x8000, 0x9F000]` physical frame, hand-assemble 16-bit Real Mode → 32-bit Protected Mode → 64-bit Long Mode machine code + a temporary GDT, calibrate a 10 ms PIT delay between `INIT` and twice-`SIPI`, execute an indirect `call rax`, and then unmap and zero the `< 1 MiB` trampoline.

On Arm64, **PSCI 1.0+ (`DEN0022`, `PSCI_0_2_FN64_CPU_ON = 0xC400_0003`)** eliminates every single one of those artifacts:

1. Core 0 populates a cache-flushed (`dc cvac; dsb ish`), read-only per-AP mailbox `ApBootMailbox { mair: u64, tcr: u64, ttbr0_pa: u64, sctlr: u64, vbar_va: u64, fault_sp_top: u64, kernel_sp_top: u64, core_id: u64 }` in `.bss` (`AP_MAILBOXES[c]`), clones hydrated `.data`/`.bss` into AP `c`'s private physical frames via `BOOT_SCRATCH_BASE`, and builds AP `c`'s `PageTableArena` via Verus-verified `uws_mmu_aarch64::build_ap_page_tables`.
2. Core 0 invokes PSCI `CPU_ON` (`HVC #0` when `FADT.PSCI_USE_HVC == 1`, else `SMC #0`):
   - `X0 = 0xC400_0003` (`PSCI_CPU_ON_SMC64`)
   - `X1 = mpidr_aff[c]` (exact `Aff3:Aff2:Aff1:Aff0` from `MADT` `GICC`)
   - `X2 = uws_psci_ap_entry as u64` (**direct 64-bit physical address in `.text`—any 64-bit PA is valid, zero `< 1 MiB` frame!**)
   - `X3 = &AP_MAILBOXES[c] as *const _ as u64` (`context_id`, delivered directly in **`X0`** to the waking AP!)
3. Firmware/KVM boots AP `c` **directly in 64-bit AArch64 (`MMU off, DAIF = 0b1111, X0 = context_id`)** at `uws_psci_ap_entry`, which activates `TTBR0_EL1[c]`, `SP_EL1`, and `SP_EL0` in 20 instructions and branches via a **direct PC-relative `b ap_rust_init` (`0` indirect branches even in boot assembly!)**:

```text
.global uws_psci_ap_entry
uws_psci_ap_entry:
    // X0 = physical address of ApBootMailbox[c] (identity-mapped in TTBR0_EL1[c] too!)
    mrs  x9, CurrentEL
    lsr  x9, x9, #2
    cmp  x9, #2
    b.ne 1f
    // Drop EL2 -> EL1h preserving X0
    mov  x10, #(1 << 31)
    msr  HCR_EL2, x10
    mov  x10, #0x33ff
    msr  CPTR_EL2, x10
    mrs  x10, ICC_SRE_EL2
    orr  x10, x10, #0x9
    msr  ICC_SRE_EL2, x10
    adr  x10, 1f
    msr  ELR_EL2, x10
    mov  x10, #0x3c5
    msr  SPSR_EL2, x10
    isb
    eret
1:
    ldp  x9,  x10, [x0, #0]          // x9 = mair, x10 = tcr
    ldp  x11, x12, [x0, #16]         // x11 = ttbr0_pa, x12 = sctlr
    ldp  x13, x14, [x0, #32]         // x13 = vbar_va, x14 = fault_sp_top
    ldp  x15, x0,  [x0, #48]         // x15 = kernel_sp_top, x0 = core_id
    msr  mair_el1, x9
    msr  tcr_el1, x10
    msr  ttbr0_el1, x11
    isb
    tlbi vmalle1
    dsb  nsh
    isb
    msr  vbar_el1, x13
    msr  sctlr_el1, x12              // Enables MMU, D/I-caches, WXN=1, SA/SA0=1!
    isb
    msr  spsel, #1
    mov  sp, x14                     // SP_EL1 = 16 KiB private FAULT_STACK
    msr  spsel, #0
    mov  sp, x15                     // SP_EL0 = 512 KiB private KERNEL_STACK
    mov  x29, xzr
    mov  x30, xzr
    b    ap_rust_init                // Direct branch -- ZERO indirect BLR/BR!
```

4. Just like `x86_64`, AP `c` configures its local GICv3 `ICC_*_EL1` + Virtual Timer + `DIT`/`SSBS` + `CPU_SIMD_CAPS`, runs `verify_aead_simd_silent`, writes `ap_boot_ack = 1` via `STLR` to its isolated `CORE0_CTRL_WRITE_BASE`, and spins with `LDAR` on `CORE0_CTRL_READ_BASE.smp_enter_serve_loop` while Core 0 unmaps boot MMIO/scratch, locks `ARENA` `R-- | PXN | UXN`, runs Verus-verified `verify_buddy_pods_isolated_exec` (or `verify_pod_vault_isolated_exec`), and publishes `smp_enter_serve_loop = 1`.

---

### 3.4 GCE Arm Virtual Networking: Phase A (`VirtioNet` ECAM) & Phase B (Zero-Heap Verus-Verified `gVNIC`)

> [!WARNING]
> **Real-World GCP Arm Constraint Verified:**
> Google Compute Engine **does NOT support `VIRTIO_NET` on ANY Arm machine series**—neither **`t2a-standard-*` (Ampere Altra)** nor **`c4a-standard-*` (Google Axion)**! Attempting to create a `t2a` or `c4a` VM with `nic_type = "VIRTIO_NET"` or importing an `ARM64` custom image without `guest_os_features = ["UEFI_COMPATIBLE", "GVNIC"]` fails deployment immediately. Conversely, local QEMU `virt` (`qemu-system-aarch64`), Apple Virtualization.framework, and standard Linux KVM/Arm expose **`virtio-net-pci` (`0x1AF4:0x1041`)**.

`uws` therefore decouples ISA/MMU/verifier bring-up from GCE NIC bring-up via a clean static two-variant enum `enum NicDevice { Virtio(VirtioNet), Gvnic(GvnicNet) }` (**zero `dyn Trait` vtables, zero indirect branches!**):

#### Phase A (`A1.3`–`A3.4`): Modern Virtio 1.0 PCIe (`VirtioNet`) on QEMU `virt` & Local KVM/HVF
- Reuses 100% of Verus-verified [`crates/net/src/virtio.rs`](../crates/net/src/virtio.rs) (`1,594` LoC) and 98% of [`crates/kernel/src/virtio_net.rs`](../crates/kernel/src/virtio_net.rs) (`2,711` LoC).
- Replaces x86 `0xCF8`/`0xCFC` PCI discovery with `MCFG` PCIe ECAM MMIO (assigning 64-bit MMIO BARs from the ACPI `PCI0` `_CRS` window if UEFI left BARs unassigned, though `AAVMF_CODE.fd` pre-assigns all PCIe BARs before `efi_main`), removes legacy x86 I/O BAR0 (`is_modern == true` invariant on `aarch64`), replaces `mov qword ptr` in `read_volatile_u64_unaligned` with `ldr {out}, [{ptr}]`, and enforces the §2.3 `DMB OSHST` / `DSB OSHST` / `LDARH` DMA barriers.

#### Phase B (`A4.1`–`A4.5`): Minimal Zero-Heap Verus-Verified `gVNIC` (`0x1AE0:0x0042`) for GCE `t2a` & `c4a`
Google Virtual Ethernet (`gve`, PCI Vendor `0x1AE0`, Device `0x0042`) exposes three PCI MMIO BARs:
- **`BAR0` (`GveRegs`, 4 KiB MMIO, Big-Endian `be32`, boot-only):** `device_status` (`+0x00`), `driver_status` (`+0x04`), `max_tx_queues` (`+0x08`), `max_rx_queues` (`+0x0C`), `adminq_pfn` (`+0x10`) / extended `adminq_base_address` (`+0x28`), `adminq_doorbell` (`+0x14`), `adminq_event_counter` (`+0x18`), `driver_version` (`+0x1F`).
- **`BAR1` (MSI-X Table & PBA, boot-only):** Programmed against GICv3 ITS (`GITS_TRANSLATER`) identically to `VirtioNet`.
- **`BAR2` (Doorbell & IRQ Counter BAR, steady-state):** Mapped `EL1 RW- | Device-nGnRnE | PXN | UXN` at the **exact same fixed 8 KiB VMA `MMIO_NOTIFY_BASE` (`0x1_6000_0000..0x1_6000_2000`)** used by `VirtioNet` (page 0 = RX queue doorbell, page 1 = TX queue doorbell, validated within `[0, 4092]` by Verus!).

Because **Tau `t2a` negotiates `GQI_QPL`** (`queue_format = 0x1`, Big-Endian descriptors over pre-registered Queue Page Lists) while **Axion `c4a` Titanium negotiates `DQO_RDA`** (`queue_format = 0x3` / `0x4`, Little-Endian split Submission/Completion queues with raw guest-physical DMA addresses), `uws` implements and Verus-verifies **both** datapaths in `crates/net/src/gvnic.rs` (`#![no_std]`, `#![forbid(unsafe_code)]`, `0` heap, reusing the **exact same `.bss` `BUFFERS.{rx,tx}`, `RX_QUEUE_MEM`, `TX_QUEUE_MEM`, and `SG_TX_HDRS` static arenas**!):

| Layer | Boot-Only Admin Queue (`ADMIN_QUEUE_MEM`, 4 KiB `.bss`, `be32`) | `GQI_QPL` Datapath (GCE `t2a` Ampere Altra — Big-Endian) | `DQO_RDA` Datapath (GCE `c4a` Google Axion — Little-Endian) |
|---|---|---|---|
| **Boot Setup (`H-BOOT-1`)** | Issues 64-byte `gve_adminq_command` opcodes: `DESCRIBE_DEVICE (0x01)` → `CONFIGURE_DEVICE_RESOURCES (0x02)` → (`GQI_QPL` only: `REGISTER_PAGE_LIST (0x03)` pinning `BUFFERS.rx` [`128` pages] and `BUFFERS.tx` [`512` pages]) → `CREATE_TX_QUEUE (0x05)` & `CREATE_RX_QUEUE (0x06)` per online core (`0..online_cores`). Unmaps `BAR0` & `BAR1` before `serve_loop`! | Pre-registers `tx_qpl_id` (`BUFFERS.tx`) and `rx_qpl_id` (`BUFFERS.rx`). `SG-2` buddy records copy released ciphertext via fast 128-bit/64-bit staging into `BUFFERS.tx` QPL pages (or register `slab_phys[c^1] + 0x6000` as a read-only TX QPL!). | Raw DMA mode (`RDA`): requires **zero** QPL registration! Supports native zero-copy 2-descriptor **`SG-2`** chaining directly from `SG_TX_HDRS` (`d0`) + `slab_phys[c ^ 1] + 0x6000` (`d1`), identical to Virtio `SG-2`! |
| **TX Submission & Offloads** | Validated once before `DRIVER_OK`: ring sizes power-of-2 (`256`), `db_idx * 4 <= BAR2_len - 4`, `cnt_idx * 4 <= cnt_array_len - 4`. | 16 B `GveTxPktDesc` (`type_flags`: `GVE_TXD_STD = 0x00` or `GVE_TXD_TSO = 0x10`, `csum_offset`, `l4_off`, `desc_cnt`, `len: be16`, `seg_len: be16`, `seg_addr: be64` QPL byte offset) + 16 B `GveTxMtdDesc`/`GveTxSegDesc` (`mss: be16`); `DSB OSHST`; `STR be32(tx_tail)` to `MMIO_NOTIFY_BASE + 0x1000 + tx_db_off`. | 16 B `GveTxPktDescDqo` (`buf_addr: le64` guest PA, `dtype = 0x0c`, `compl_tag: le16`, `paylen`, checksum/TSO descriptor `dtype = 0x05`) in `TX_QUEUE_MEM` SQ; `DSB OSHST`; `STR le32(tx_tail)` to `MMIO_NOTIFY_BASE + 0x1000 + tx_db_off`. |
| **TX Completion (`is_dma = true`)** | — | Reads `be32` cumulative `pkt_done` counter from DMA counter page (`LDAR` / `DMB OSHLD`), reclaiming in-order ring slots. | Polls 8 B `GveTxComplDescDqo` in `TX_QUEUE_MEM` CQ (`generation` bit flip + `compl_tag` validated `< NUM_TX_BUFFERS + SG2_SLOT_COUNT` by Verus `classify_gvnic_tx_compl`). |
| **RX Posting & Poll (`is_dma = true`)** | — | 64 B `GveRxDescGqi` (`flags_seq` 3-bit `seq_no` `1..=7` wraparound checker + `len: be16`, 2-byte IP alignment pad at `BUFFERS.rx[i][2..len]`); `DSB OSHST`; `STR be32(rx_posted)` to `MMIO_NOTIFY_BASE + rx_db_off`. | Posts 16 B `GveRxBufDescDqo` (`buf_addr: le64`, `buf_id: le16`); polls 32 B `GveRxComplDescDqo` (`generation` bit, `packet_len: le16 <= 2048`, `buf_id < 256`), `DMB OSHLD` before reading `BUFFERS.rx[buf_id]`. |

---

## 4. Post-Link AArch64 Machine-Code Verification (`crates/arm64-ct`: M1, M2, M3) & Formal `sail-arm` Advantage

### 4.1 Why AArch64 Post-Link Binary Verification Is Cleaner and Smaller Than `x86_64`

| Verification Dimension | `crates/x86-ct` (`BOOTX64.EFI` on `x86_64`) | `crates/arm64-ct` (`BOOTAA64.EFI` on `aarch64`) | Structural Simplification |
|---|---|---|---|
| **Instruction Fetch & Alignment** | Variable-length `1..=15` bytes (`REX`, `0x66`, `0xF2`/`0xF3`, `VEX2`/`VEX3`, `0F`/`0F38`/`0F3A`, `ModRM`, `SIB`, `disp8/32`, `imm8/16/32/64`). Must explicitly rule out mid-instruction jump gadgets (e.g., jumping into an immediate containing `ff e0` `jmp rax`). | **Fixed 4-byte (`u32` LE) 4-byte-aligned words (`(pc & 3) == 0`).** `spec_decode_aarch64(word: u32, pc: u64) -> Option<A64Inst>` is a pure total bitfield match on a single `u32`! | **Mid-instruction gadgets cannot exist in hardware** (`PC[1:0] != 0` raises an immediate Instruction Alignment Fault, and M2 enforces `(pc & 3) == 0`). Decoder shrinks from `3,533` LoC to ~`1,400` LoC. |
| **GPR Sub-Registers & Zeroing** | `AL`/`AH`/`AX`/`EAX`/`RAX` aliasing (`8`-bit/`16`-bit writes merge into low bytes without clearing upper bytes; `!has_rex` routes reg `4..7` to `AH..BH`!). | **Only `Wn` (32-bit) and `Xn` (64-bit).** Writing `Wn` **always zero-extends** bits `[63:32]` (`XZR`/`WZR` hardwired zero vs. `SP`/`WSP` selected cleanly by opcode class). | Eliminates high-byte `AH..BH` aliasing and partial-word taint merging in GPRs! |
| **Condition Flags & Undefined Bits** | 7 flags (`CF, PF, AF, ZF, SF, OF, DF`); almost every ALU/shift instruction mutates flags (`INC` leaves `CF` untouched!), with Intel-SDM-UNDEFINED `AF`/`OF`/`PF`/`CF` requiring universally quantified `ExtStepInput.undef_flags`. | **4 flags (`N, Z, C, V` in `NZCV`)**; instructions **never touch `NZCV` unless the `S` suffix is present** (`ADDS`, `SUBS`, `ANDS`, `CMP`, `TST`, `CCMP`, `ADCS`, `SBCS`), and `NZCV` updates have **zero undefined flag bits** across all scalar ALU/shift/multiply ops! | Dramatically shrinks symbolic flag-DAG size and eliminates `undef_flags` nondeterminism on scalar arithmetic. |
| **Memory & String Operations** | Arbitrary ALU-with-memory operands (`add [mem], reg`, `rmw`) + implicit stack `push`/`pop`/`call`/`ret`/`iretq` + variable-trip microcode loops `REP MOVS`/`REP STOS` (`term_rep.rs` = `6,789` LoC!). | **Pure Load/Store RISC architecture:** only explicit `LDR*`/`STR*`, paired `LDP`/`STP` (signed-offset, pre-index, post-index), and `LDAR*`/`STLR*` touch memory. **Zero microcode string loops** (LLVM emits explicit `LDP`/`STP` or `LDR`/`STR` basic-block loops handled by standard block certificates!). | Deletes the entire `6,789`-LoC `term_rep.rs` + `secrecy_rep_strided.rs` machinery; `BL` writes `X30 = PC + 4` with zero memory access! |
| **Calling Convention & Vector Residue** | UEFI uses **MS x64 (`win64`)** (`RCX, RDX, R8, R9`, 32-byte `StackCallerHome`, `XMM6..XMM15[127:0]` callee-saved, `YMM` upper-128b `vzeroupper` split state), differing from host Linux/macOS `sysv64`. | **Universal AAPCS64** across UEFI, Linux, and macOS (`X0..X7` args, `X8` `sret`, `X18` reserved untouched, `X19..X30` callee-saved, **0 B caller shadow space**, low 64 bits `D8..D15` callee-saved, `V0..V7, V16..V31` + `V8..V15[127:64]` zeroed at `RET`, `CPACR_EL1.ZEN = 0` trapping SVE). | Identical ABI on UEFI + macOS + Linux; writing `D8` (`ldr d8` / `fmov d8, xN`) architecturally zeroes `V8[127:64]`, with no `vzeroupper` transition state. |
| **Control Flow & Interrupt Model** | Indirect `JMP`/`CALL` banned; `STI; HLT; CLI` pushes 40-byte IRQ frame onto `RSP` and jumps asynchronously to `uws_irq_eoi_isr` → `IRETQ`. | **All `BR Xn` and `BLR Xn` banned fail-closed** (`-C jump-tables=no`; `RET X30` verified against entry `LR` `ret_node`; `BTI`/`NOP`/`SB`/`CSDB`/`YIELD` `HINT`s modeled cleanly); **`PSTATE.DAIF == 0b1111` globally invariant** across synchronous `WFI` wakeup (§3.2)! | Steady-state `serve_loop` has **zero asynchronous interrupt control-flow edges** and **zero interrupt-frame stack perturbations** on `SP_EL0`! |

---

### 4.2 Authoritative Arm ASL / `sail-arm` (`isla`) Formal Oracle & 4-Tier ISA Validation Pyramid

On `x86_64`, neither Intel nor AMD publishes a machine-readable formal ISA specification, so `uws-x86-ct` validates its ISA semantics empirically against `iced-x86`, QEMU TCG, manual SDM unit tests, and native Linux `x86_64` user-space harnesses.

**On AArch64, Arm Ltd. officially publishes a machine-readable formal specification of the entire instruction set in Arm Architecture Specification Language (ASL)**, mechanically compiled into the Cambridge/Arm **`sail-arm` (`sail-aarch64`)** formal model and **`isla` (`isla-lib` / `isla-axiomatic`)** SMT symbolic execution engine. `uws` leverages this to make `crates/arm64-ct`'s ISA TCB the most thoroughly cross-checked component in the workspace:

```mermaid
flowchart LR
  ASL["Official Arm ASL XML & sail-arm (aarch64.ir)"] -->|"isla SMT-LIB2 bitvector export"| Z3["Tier 1: Z3/Bitwuzla Bit-Exact Equivalence (UNSAT on Verus != Sail-Arm)"]
  VERUS["crates/arm64-ct: Verus spec_decode_aarch64 & eval_aarch64_inst_spec"] --> Z3
  VERUS --> DIS["Tier 2: Linked BOOTAA64.EFI + 25k Fuzz Disassembly Check (yaxpeax-arm / llvm-objdump)"]
  VERUS --> SIL["Tier 3: Native Silicon Differential Runner (macOS Apple Silicon MAP_JIT + Linux AArch64)"]
  VERUS --> QEMU["Tier 4: qemu-system-aarch64 EL1 System/MMU/GICv3/Exception Vector Runner"]
```

1. **Tier 1 — Formal SMT Equivalence Against Official `sail-arm` (`isla`) (`scripts/verify-sail-arm-equiv.py` + CI Gate):**
   - For every scalar and 128-bit NEON / Crypto Extension / `FEAT_SHA3` opcode family modeled in `crates/arm64-ct/src/isa/{decoder,semantics,simd}.rs`, an automated SMT-LIB2 translation harness compares `uws-arm64-ct`'s bit-vector semantics against `isla`'s symbolic footprint exported from `sail-arm` (`aarch64.ir`) over **universally quantified 64-bit / 128-bit register inputs, immediate bitfields, and initial `NZCV` flags** (`QF_BV`).
   - Specifically catches every notorious Armv8 corner case automatically: `UBFM`/`SBFM` when `imms < immr` vs. `imms >= immr`, logical immediate `DecodeBitMasks(immN, imms, immr)` bit-pattern generation (rejecting reserved all-ones `imms` encodings!), `SP` vs. `XZR` for register `31` across `ADD (imm)` vs. `ADDS (imm)` (where `ADDS XZR, SP, #imm` / `CMP SP, #imm` reads `SP` as `Rn` while discarding output to `XZR` as `Rd`!), `LDP Xn, Xn, [addr]` / writeback overlap `CONSTRAINED UNPREDICTABLE` rejection (fail-closed `None` in `spec_decode_aarch64` whenever `Rt == Rt2` on loads or `Rn == Rt || Rn == Rt2` with `wback`!), `AESE` pre-XOR order, and `PMULL`/`PMULL2` polynomial bit order.
2. **Tier 2 — Exhaustive Linked-Binary & Structured Bitfield Decoder Check (`xtask/src/model_checks.rs`):**
   - Cross-checks `decode_aarch64` against `yaxpeax-arm` (pure-Rust Armv8/v9 disassembler) across **100% of `.text` `u32` words in `BOOTAA64.EFI`** plus `25,000+` structured bitmask/SIMD/Crypto/system-register fuzz cases (`0` discrepancies).
3. **Tier 3 — Native Apple Silicon (`macOS ARM64`) & Linux AArch64 Hardware Differential Runner:**
   - Runs natively in < 1 second during `cargo xtask verify` on **both macOS Apple Silicon (`mmap(..., MAP_JIT)` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`) and Linux AArch64 (`PROT_EXEC` + `__builtin___clear_cache`)** across `8,000+` scalar + NEON + `AESE`/`AESMC` + `PMULL`/`PMULL2` + `EOR3`/`RAX1`/`XAR`/`BCAX` + `SQDMULH`/`UMULL`/`UMLAL` vectors, verifying all volatile/callee-saved GPRs, `NZCV`, `V0..V31`, and scratch memory byte-for-byte against Verus-verified `eval_aarch64_inst_exec`!
4. **Tier 4 — `qemu-system-aarch64` Privileged `EL1` System Vector Harness:**
   - Exercises privileged `EL1` transitions (`EL2 → EL1t`, `SPSel` switching `SP_EL0 → SP_EL1` on guard-page Data Abort, `CPACR_EL1.ZEN = 0` SVE `#Undef` trap, `Device-nGnRnE` unaligned fault, `WFI` wakeup with `PSTATE.I == 1`, `ICC_IAR1_EL1`/`ICC_EOIR1_EL1`, `RNDR`/`RNDRRS` on `-cpu max`).

---

### 4.3 Factoring the Symbolic Abstract Domain, Frozen M1–M3 Theorems & `H-DOIT-ARM` Hardware Contract

#### Crate Factoring Strategy (`crates/x86-ct` vs. `crates/arm64-ct` & Shared Symbolic Domain)
Inspecting [`crates/x86-ct/src/symbolic/domain/`](../crates/x86-ct/src/symbolic/domain) (`14,852` LoC across `dag.rs`, `regions.rs`, `invariants.rs`, `proof_rules_basic.rs`, `proof_rules_adv.rs`, `proof_lemmas.rs`):
- `PubEnv`, `MemRegionSpec`, `RegionKind`, `RegionDefault` (`StridedPubPrefix`, `StridedSecretRanges`), `RegionValInv` (`WordRange`, `PtrInRegion`), `PubMemRange`, `PubRangeOp`, and all 64-bit `ProofStep` arithmetic/order/disjointness lemmas are **completely ISA-independent**.
- Only two small enums inside `dag.rs` reference x86 specifics: `FlagId` (`Cf, Pf, Af, Zf, Sf, Of` vs. AArch64 `N, Z, C, V`) and `AbsByte::CallerXmm(u8)` (`160 B` for `XMM6..XMM15[127:0]` vs. `64 B` `CallerSimdD(u8)` for `D8..D15`).
- **Two-Step Zero-Regression Factoring Plan:**
  1. During **Phase A2 (`A2.1`–`A2.5`)**, build **`crates/arm64-ct`** (`8` balanced Verus CI shards: `core`, `domain`, `step_alu_mem`, `step_branch_sys`, `call`, `block`, `bundle_theorems`, `simd`) without modifying a single line of `crates/x86-ct`, guaranteeing `verus-x86-ct`'s 10 shards and `BOOTX64.EFI` M1/M2/M3 stay **100% green and frozen** throughout bring-up.
  2. Once both `BOOTX64.EFI` and `BOOTAA64.EFI` pass M1/M2/M3 in CI, optionally extract the pure 64-bit region/interval/DAG proof kernel (`regions.rs`, `invariants.rs`, `proof_rules_{basic,adv}.rs`) into `#![no_std]` Verus crate `crates/ct-sym-core` imported by both `uws-x86-ct` and `uws-arm64-ct`.

#### Concrete AArch64 State, Leakage Observation (`A64SpecObs`), and Frozen M1–M3 Theorems
`crates/arm64-ct/src/isa/model.rs` defines the concrete AArch64 sequential machine and leakage model matching [`docs/design.md` §6](design.md#6-binary-machine-code-verification-model--frozen-milestone-theorems-m1m3) 1-to-1:

```rust
/// System-register read/write leakage observation (`MRS`/`MSR` on `CNTVCT_EL0`, `CNTFRQ_EL0`,
/// `CNTV_TVAL_EL0`, `ICC_IAR1_EL1`, `ICC_EOIR1_EL1`, `ICC_HPPIR1_EL1`, `ICC_SGI1R_EL1`).
/// Hardware RNG reads (`RNDR`/`RNDRRS`) consume private `s.rng_tape` and expose ONLY the 1-bit
/// `rng_ok` (`PSTATE.Z == 0`) outcome via `ExtStepInput`, identical to x86 `RDRAND`/`RDSEED`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SysRegObs {
    Read { sysreg_id: u16 },
    Write { sysreg_id: u16, val: u64 },
}

/// Side-channel and external-sink observation emitted by one concrete `aarch64` step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct A64SpecObs {
    pub pc: u64,
    pub next_pc: u64,
    /// Up to two 8-byte memory accesses per instruction (`LDP` / `STP` emit both pairs!).
    pub mem_read: Option<(u64, u8)>,
    pub mem_write: Option<(u64, u8)>,
    /// Exposed for variable shifts (`LSLV`, `LSRV`, `ASRV`, `RORV`) so M1/M3 remain constant-time
    /// even on pre-`FEAT_DIT` silicon (`t2a` Ampere Altra)!
    pub dyn_shift: Option<u8>,
    /// Exposed for variable-latency `UDIV` / `SDIV` (excluded even from Arm `FEAT_DIT`!).
    pub var_time_div: Option<(u64, u64)>,
    pub sys_reg: Option<SysRegObs>,
    /// `(sink_byte_mask_u16, lo_u64, hi_u64)` whenever a store (`STR*`, `STP`, `STLR*`) writes >= 1 byte
    /// inside `s.mem_sink` (`BUFFERS.tx`, `TX_QUEUE_MEM`, `MMIO_NOTIFY`, `MMIO_UART`, `CORE0_CTRL_WRITE`,
    /// `BUDDY_TX_PUB`, `BUDDY_TX_CT`, `SG_TX_HDRS`); `None` otherwise.
    pub sink_write: Option<(u16, u64, u64)>,
}

/// Concrete `aarch64` architectural state (`X0..X30` = `248 B`, `SP` = `SP_EL0`, `V0..V31` = `512 B`
/// in SIMD leaves, `NZCV`, `daif_masked: bool`, `dit_enabled: bool`, `pc`, permission/sink/DMA maps,
/// byte memory `mem`, and private `rng_tape`).
pub struct A64ConcreteState {
    pub regs: Seq<u8>,          // 31 * 8 = 248 bytes (X0..X30)
    pub sp: u64,                // Active stack pointer (SP_EL0 in EL1t; 16-byte alignment checked on mem ops!)
    pub simd_regs: Seq<u8>,     // 32 * 16 = 512 bytes (V0..V31; required all-zero outside uses_simd leaves)
    pub nzcv: A64Flags,         // { n: bool, z: bool, c: bool, v: bool }
    pub daif_masked: bool,      // Must remain true across all steady-state instructions
    pub dit_enabled: bool,      // Preserved across all steady-state instructions
    pub pc: u64,
    pub mem_readable: Map<u64, bool>,
    pub mem_writable: Map<u64, bool>,
    pub mem_device: Map<u64, bool>, // Device-nGnRnE pages enforce natural alignment on LDR/STR!
    pub mem_sink: Map<u64, bool>,
    pub mem_dma: Map<u64, bool>,
    pub mem: Map<u64, u8>,
    pub rng_tape: Map<nat, u64>,
    pub rng_pos: nat,
}
```

> [!NOTE]
> **Hardware Alignment Modeling (`SCTLR_EL1.SA0 = 1` & `Device-nGnRnE`):**
> `eval_aarch64_inst_spec` fails closed to `None` (fault!) whenever: (1) any `SP`-base memory access executes while `(s.sp & 0xf) != 0` (`SCTLR_EL1.SA0 == 1`), (2) any memory access touches a byte with `s.mem_device[a] == true` at an unaligned address `(addr & (width - 1)) != 0` or via `LDP`/`STP` (matching Armv8 `Device-nGnRnE` alignment faults!), or (3) `(s.pc & 3) != 0`. Thus **M2 (`lemma_m2_steady_state_safety_and_cfi`) proves zero alignment faults on both `SP` and `Device-nGnRnE` MMIO** in addition to bounds safety!

The three frozen top-level Verus theorems in `crates/arm64-ct/src/symbolic/theorems/{leaf_ct,safety_cfi,secrecy}.rs` preserve identical security guarantees to `uws-x86-ct`:
1. **Theorem M1 (`lemma_m1_cert_noninterference_all_public_inputs`):** Across all **92+ all-public-inputs inductive binary certificates** (plus **99+ concrete single-trace harnesses** and machine-checked `Const(0)` postconditions on key/vault zeroizers $\le 2048\text{ B}$), any two initial states `s1, s2` agreeing on public inputs produce `tr1.obs == tr2.obs`, `tr1.final_state.pc == tr2.final_state.pc`, preserved AAPCS64 `X18..X30` + `D8..D15` + 16-byte-aligned `SP`, and zeroed `V0..V7, V16..V31, V8..V15[127:64]`.
2. **Theorem M2 (`lemma_m2_steady_state_safety_and_cfi`):** Rooted at `run_network` (and dual roots `frontend_serve_loop` + `pod_vault_worker_loop` under `--pod-vault`), plus `scrub_live_secrets()`, `uws_cpu_exception_handler` (on 16 KiB `SP_EL1` `FAULT_STACK`), `panic_claim_and_scrub`, `post_ebs_stage_handoff`, and entry trampolines: proves zero memory/alignment faults, 4-byte-aligned certified basic-block CFI with **0 indirect `BR`/`BLR`**, `daif_masked == true` invariant everywhere, acyclic call graph, and `SP` (`SP_EL0`) strictly inside `[stack_top - 512 KiB, stack_top]` with `(s.sp & 0xf) == 0` at every `SP` dereference.
3. **Theorem M3 (`lemma_m3_steady_state_secrecy_modulo_releases`):** Rooted at `serve_loop` (and dual `--pod-vault` roots) under `H-BOOT-1` + `H-HANDOFF-1`: proves `tr1.released == tr2.released ==> tr1.obs == tr2.obs && tr1.final_state.pc == tr2.final_state.pc` across the exact same **20 static secret fields (`2,159,504 B`)**, **8 sinks** (replacing `COM1` `PortIoObs` with `MMIO_UART_BASE` in `s.mem_sink`), and **27 `RP-1..RP-8` release sites** (`max_len: 16384` cap on `RP-2s`).

#### Armv8/Armv9 Instruction Timing & Speculation Contract (`H-DOIT-ARM`)
- **Vendor-Documented Guarantee (`FEAT_DIT`, Arm ARM DDI 0487 §D1.7.4 — Active on GCE `c4a` Google Axion & Apple Silicon M1–M4):**
  When `ID_AA64PFR0_EL1.DIT[51:48] >= 0b0001`, boot sets `msr dit, #1` (`PSTATE.DIT = 1`, verified via readback) and canonical `FPCR = 0x0000_0000` (`FZ = 0, DN = 0`, all FP exception traps masked). Arm architecturally guarantees data-operand-independent timing across all GPR arithmetic/logical/shift/multiply/`CSEL` instructions, fixed-address loads/stores, NEON integer/permute/shift/multiply (`MUL`, `SQDMULH`, `UMULL`, `UMLAL`), `AESE`/`AESMC`, `PMULL`/`PMULL2`, and `EOR3`/`RAX1`/`XAR`/`BCAX` (**explicitly excluding `UDIV`/`SDIV`**, which `A64SpecObs` exposes in `var_time_div` so secret operands fail closed!). Even though `FEAT_DIT` covers GPR variable shifts, `A64SpecObs` **still exposes `dyn_shift`** so secret shift counts are rejected on all Arm targets.
- **`[UNVERIFIED ASSUMPTION H-DOIT-ARM-1: Armv8.2-A Processors Without FEAT_DIT (GCE t2a Ampere Altra Neoverse-N1)]`:**
  When `ID_AA64PFR0_EL1.DIT == 0` (or if a hypervisor traps/clears `PSTATE.DIT`), data-operand-independent latency of non-branch, public-address, non-`UDIV`/`SDIV`, public-shift-count scalar ALU, `CSEL`, `MUL`/`UMULH`, NEON, and `AESE`/`PMULL` instructions on Neoverse-N1 is explicitly recorded as an unverified hardware assumption (mirroring `H-DOIT-1` / `H-DOIT-2` in [`docs/hardware-contract.md` §2.3](hardware-contract.md#23-explicitly-marked-unverified-timing-assumptions)).
- **Speculation Hardening (`a-baseline` on Arm64):**
  `0` steady-state indirect `BR`/`BLR` (`-C jump-tables=no`) + hardware `FEAT_CSV2`/`CSV3` (present on both Altra and Axion) + `PSTATE.SSBS = 0` (`msr ssbs, #0` enabling Speculative Store Bypass Safe mitigation when `ID_AA64PFR1_EL1.SSBS >= 1`) + `arch::spec_barrier()` emitting `sb` (`0xD503_30FF` when `ID_AA64ISAR1_EL1.SB >= 1`, present on both Altra and Axion; `dsb sy; isb` fallback otherwise).

---

## 5. Tier-3 AArch64 Crypto Kernels & `crates/asm-equiv-arm64` Verus Proofs (`14` Kernels)

All Tier-3 kernels live in `crates/tls/src/simd_aead_arm64.rs` and `crates/tls/src/simd_hs_arm64.rs` under `#[cfg(target_arch = "aarch64")] core::arch::global_asm!`, using standard **AAPCS64** (`X0..X7` arguments, `X18` untouched, `X19..X30` and low 64 bits `D8..D15` preserved, **all** `V0..V7[127:0]`, `V16..V31[127:0]`, and `V8..V15[127:64]` scrubbed to `0` via `eor vN.16b, vN.16b, vN.16b` before `ret`). Boot capability bitmasks in `TLS_SIMD_CAPS` are:
- `SIMD_CAP_PROBED = 1 << 0`
- `SIMD_CAP_UMULH = 1 << 1` (always `1` on AArch64; enables gating against `caps = 0` pure-Rust Verus scalar math in `verify_aead_simd_silent`!)
- `SIMD_CAP_NEON = 1 << 2` (`ID_AA64PFR0_EL1.AdvSIMD == 0` && `FPCR == 0` && `CPACR_EL1.ZEN == 0`)
- `SIMD_CAP_AES_PMULL = 1 << 3` (`SIMD_CAP_NEON` && `ID_AA64ISAR0_EL1.AES == 0b0010`)
- `SIMD_CAP_SHA3 = 1 << 4` (`SIMD_CAP_NEON` && `ID_AA64ISAR0_EL1.SHA3 >= 0b0001` — active on Axion `c4a` & Apple M1–M4)

### 5.1 Complete 14-Kernel Inventory, Instruction Schedules & `crates/asm-equiv-arm64` Shards

| # | AArch64 Symbol (`BOOTAA64.EFI`) | `x86_64` Counterpart | Required Cap | `uses_simd` | Core Instruction Schedule & Register Architecture | `asm-equiv-arm64` Shard & `uws-tls` Spec |
|---:|---|---|---|:---:|---|---|
| 1 | `uws_aes128_expand_key_ce` | `uws_aes128_expand_key_aesni` | `AES_PMULL` | `true` | `V0 = 0`; `AESE V1.16B, V0.16B` computes `ShiftRows(SubBytes(rk))` in 1 constant-time instruction (0 S-box tables!) + `DUP V1.4S, V1.S[3]` / `REV32` / `EXT` + `EOR` prefix cascade across 10 `RCON` constants → `176 B` `rk[0..10]`. `0 B` stack frame. | `aead` (`spec_aes128_expand_key`) |
| 2 | `uws_aes128_ctr_xor_ce` | `uws_aes128_ctr_xor_aesni` | `AES_PMULL` | `true` | **All 11 round keys `rk[0..10]` held in `V16..V26`** (0 reloads!). 8-block (`128 B/iter`) loop on `V0..V7`: `REV32` + `EXT` BE counter; rounds `0..=8`: fused `AESE Vb.16B, V{16+r}.16B; AESMC Vb.16B, Vb.16B`; round `9`: `AESE Vb.16B, V25.16B`; final whitening: `EOR Vb.16B, Vb.16B, V26.16B`! | `aead` (`spec_aes128_ctr_stream_byte`) |
| 3 | `uws_ghash_update_padded_pmull` | `uws_ghash_update_padded_pclmul` | `AES_PMULL` | `true` | Precomputes reflected `H^1..H^8` (Gueron/Kounavis shift) in `V8..V15` + Karatsuba `H_lo ^ H_hi` in `V16..V23`; 8-block (`128 B/iter`) unreduced Karatsuba accumulation via `PMULL` (`64×64→128` low lane) + `PMULL2` (`64×64→128` high lane) + `EXT`/`EOR`, with **one** `0xC200_0000_0000_0000` `PMULL` modular reduction per 128 B! | `aead` (`spec_ghash_update_padded`) |
| 4 | **`uws_aes128_ctr_ghash_stitched_ce`** | `uws_aes128_ctr_ghash_stitched_aesni` (4×) | `AES_PMULL` | `true` | **8-block (`128 B/iter`) 100% spill-free single-pass stitched AES-128-CTR + GHASH** across all 32 `V0..V31` registers (exact register map in §5.2 below!). Dual-issues `AESE`/`AESMC` rounds on blocks `N..N+7` against `PMULL`/`PMULL2` GHASH on ciphertexts `N-8..N-1`. | `aead` (`spec_aes128_ctr_stream_byte` + `spec_ghash_update_padded`) |
| 5 | `uws_chacha20_xor_neon` | `uws_chacha20_xor_avx2` | `NEON` | `true` | 4-way parallel (`256 B/iter`) 32-bit lane-transposed ChaCha20: `V0..V15` hold 16 state rows × 4 blocks; `ADD V.4S`, `EOR V.4S`, **`REV16 V.16B`** (`rotl32(16)` in 1 inst!), **`SHL V_t.4S, #12` + `SRI V_t.4S, V.4S, #20`** (`rotl32(12)` in 2 insts, 0 extra `OR`!), **`SHL #7` + `SRI #25`** (`rotl32(7)`), and `TRN1`/`TRN2` (`4S` + `2D`) 4×4 matrix transpose. | `aead` (`spec_chacha20_stream_byte`) |
| 6 | `uws_poly1305_blocks_umulh` | `uws_poly1305_blocks_fast_x86` | `UMULH` | **`false`** | Scalar radix-$2^{64}$ 3-limb `(h0, h1, h2)` loop in GPRs (`X9..X17`): 5 × (`MUL` + `UMULH`) + `ADDS`/`ADCS` carry chains per 16 B block (`s1 = r1 + (r1 >> 2)`). Touches zero vector registers (`0 B` SIMD save/scrub overhead on short TLS handshake/alert records!). | `core` (`spec_poly1305_blocks`) |
| 7 | `uws_poly1305_blocks_neon` | `uws_poly1305_blocks_avx2` | `NEON` | `true` | **Zero-secret-spill** 4-way (`64 B/iter`) radix-$2^{26}$ vectorized Poly1305: `V0..V4` hold 5-limb accumulator `H0..H4` (`uint64x2_t` pairs); `V16..V30` hold `R^1..R^4` and `5*R^1..5*R^4` **100% in registers**; **`UMULL` + `UMLAL` (`64 += 32×32` fused multiply-accumulate!)** computes 25 limb cross-products with **0 secret stack spills**. | `core` (`spec_poly1305_eval5` / `spec_poly1305_blocks`) |
| 8 | `uws_x25519_fe_mul_umulh` | `uws_x25519_fe_mul_bmi2_adx` | `UMULH` | **`false`** | Direct 5-limb radix-$2^{51}$ schoolbook multiply in GPRs (`X0..X17, X19..X24`): precomputes `19 * b[1..4]` in 4 GPRs; 25 (`MUL` + `UMULH`) pairs + `ADDS`/`ADC` into five 128-bit accumulators `(t0..t4)`, branchless `LSR #51` + `AND #(2^51-1)` carry fold. **Zero stack scratch!** | `core` (`spec_fe_val` mod $2^{255}-19$) |
| 9 | `uws_x25519_fe_sq_umulh` | `uws_x25519_fe_sq_bmi2_adx` | `UMULH` | **`false`** | Exploits `2 * a_i * a_j` symmetry (`add x_2ai, x_ai, x_ai` fits in 52 bits without overflow!): **only 15 (`MUL` + `UMULH`) pairs** (vs. 25 in `fe_mul`) + branchless 51-bit carry fold in GPRs. **Zero stack scratch!** | `core` (`spec_fe_val` mod $2^{255}-19$) |
| 10 | `uws_u384_mont_mul_umulh` | `uws_u384_mont_mul_bmi2_adx` | `UMULH` | **`false`** | 6-limb (`384`-bit) CIOS Montgomery multiply for NIST P-384 across 24 GPRs (`X0..X17, X19..X28`): keeps **all 6 limbs of `b`**, **all 6 limbs of `m`**, `m0_inv`, and **all 7 running accumulator words `t[0..6]`** simultaneously in registers (zero inner-loop `[rsi + off]` reloads!), finishing with constant-time `SUBS`/`SBCS` + 6× `CSEL`! | `core` (`spec_u384x64_val` Montgomery product) |
| 11 | `uws_mlkem_ntt_neon` | `uws_mlkem_ntt_avx2` | `NEON` | `true` | 7-layer FIPS 203 Cooley-Tukey NTT ($q = 3329$): loads half/full `256 × i16` polynomial into `V0..V15` (`16 × 8H = 128` coeffs at a time; **0 intermediate RAM spills** across layers 1–7!), using exact 3-instruction signed Montgomery reduction (`MUL` + `SQDMULH`/`SMULL`+`SHRN`) + Barrett `SQDMULH` (`v = 20159`). | `hs_neon` (`spec_ntt`) |
| 12 | `uws_mlkem_invntt_neon` | `uws_mlkem_invntt_avx2` | `NEON` | `true` | 7-layer Gentleman-Sande InvNTT ($q = 3329$): `TRN1`/`TRN2`/`UZP1`/`UZP2` in-register butterfly transposes for layers 7→5, vector butterflies for layers 4→1, and fused final `f = 1441` Montgomery scaling + Barrett canonicalization. | `hs_neon` (`spec_inv_ntt`) |
| 13 | `uws_mlkem_basemul_acc_neon` | `uws_mlkem_basemul_acc_avx2` | `NEON` | `true` | Degree-2 twisted negacyclic base multiplication & accumulation (`a0*b0 + a1*b1*zeta`, `a0*b1 + a1*b0`) over 64 degree-2 pairs × `k = 3` (`ML-KEM-768`) using `SMULL`/`SMLAL` 32-bit accumulation before single Montgomery reduction per lane! | `hs_neon` (`spec_multiply_ntts` + `spec_poly_add`) |
| 14 | `uws_keccak_f1600_x2_sha3` *(+ `uws_keccak_f1600_x2_neon` fallback for Altra)* | `uws_keccak_f1600_x4_avx2` | `SHA3` *(or `NEON`)* | `true` | **2-way parallel `Keccak-f[1600]` (`V0..V24` = all 25 2×64b lanes, `V25..V31` = 7 scratch regs, 0 stack spills!):** On Axion/Apple (`FEAT_SHA3`): **`EOR3`** (5-input $\theta$ column parity in 2 insts!), **`RAX1`** ($\theta$ `D[x] = C[x-1] ^ ROL(C[x+1], 1)` in 1 inst!), **`XAR`** ($\rho + \pi$ `ROL(A ^ D, r)` in 1 inst!), **`BCAX`** ($\chi$ `A ^ (~B & C)` in 1 inst!). On Altra (`NEON`): `EOR`, `SHL`+`SRI`, `BIC`+`EOR` over the exact same `V0..V24` layout! | `hs_neon` (`spec_keccak_f1600` × 2 lanes) |

### 5.2 Exact Register Allocation of Spill-Free 8-Block Stitched `uws_aes128_ctr_ghash_stitched_ce`

On `x86_64` (`VEX.128`), having only 16 `XMM` registers limited S3.3 `uws_aes128_ctr_ghash_stitched_aesni` to 4 blocks (`64 B/iter`) while reloading round keys from `[rsp]`/`[rcx]`. On AArch64, **32 architectural 128-bit registers (`V0..V31`)** allow an **8-block (`128 B/iter`) single-pass stitched loop with 100% of AES round keys and GHASH powers permanently resident in registers and 0 bytes of secret stack scratch**:

```text
AAPCS64 Entry:
  X0 = rk_ptr (*const [u8; 176])      X4 = in_ptr  (*const u8)
  X1 = nonce_ptr (*const [u8; 12])    X5 = out_ptr (*mut u8)
  W2 = start_ctr (u32)                X6 = bulk_len (usize, multiple of 128; 64 B tail loop)
  X3 = h_ptr (*const [u8; 16])        X7 = y_state_ptr (*mut [u8; 16])

Stack Frame: ONLY 64 bytes (saving/restoring low 64-bit callee-saved D8..D15: 4 x `stp d8, d9, [sp, ...]`)!
             ZERO secret bytes ever touch the stack!

Complete V0..V31 Register Map (32 / 32 registers, zero spills):
  V0  .. V7  ( 8 regs): 8 in-flight AES-128-CTR state blocks (Blocks 0..7)
  V8  .. V15 ( 8 regs): Precomputed reflected GHASH powers H^8, H^7, H^6, H^5, H^4, H^3, H^2, H^1
  V16 .. V26 (11 regs): All 11 AES-128 round keys rk[0] .. rk[10] (loaded ONCE before the loop!)
  V27        ( 1 reg ): Running reflected GHASH digest Y (loaded once, stored once at exit)
  V28 .. V30 ( 3 regs): Unreduced 256-bit Karatsuba accumulators (Acc_lo, Acc_mid, Acc_hi)
  V31        ( 1 reg ): Scratch for previous-iteration reflected ciphertext load / 0xC2 reduction poly
```

**Stitched Software-Pipelined Schedule (128 B per iteration):**
- During AES rounds `0..=7` (`AESE V{0..7}.16B, V{16+r}.16B; AESMC V{0..7}.16B, V{0..7}.16B`), interleave one previous-iteration ciphertext block `C_k` (`k in 0..8`) per round: load + byte-reflect `C_k` (`REV64 V31.16B, V31.16B; EXT V31.16B, V31.16B, V31.16B, #8`; `EOR V31, V31, V27` for `k == 0`), accumulate `PMULL` (`lo`) into `V28`, `PMULL2` (`hi`) into `V30`, and folded `(C_lo ^ C_hi) * (H_lo ^ H_hi)` into `V29`!
- During AES rounds `8..=9` + `EOR rk[10]`, fold `V29 ^= V28 ^ V30` and perform the single 256→128-bit `0xC200_0000_0000_0000` `PMULL` reduction into `V27` (`Y`), then `LD1` 8 plaintext blocks, `EOR` with `V0..V7`, and `ST1` 8 ciphertext blocks to `[X5]`, incrementing `W2 += 8`!
- At epilogue: write `REV64+EXT(V27)` back to `[X7]`, restore `D8..D15` (`ldp d8, d9, ...` — which **architecturally zeroes `V8..V15[127:64]`**!), scrub `V0..V7` and `V16..V31` (`eor vN.16b, vN.16b, vN.16b`), overwrite the 64 B `D8..D15` save area only if needed (it held only caller `CallerSimdD` bytes, never secrets!), `add sp, sp, #64`, `ret`.
- Post-link `verify_proved_asm_kernels_match_efi` asserts all 14 symbols in `BOOTAA64.EFI` match `crates/asm-equiv-arm64/src/kernel_bytes.rs` byte-for-byte with **0 `.reloc` fixups**.

---

## 6. Resumable Phased Execution Roadmap (`A1.1`..`A4.5`)

Every checkpoint below lands cleanly on `main` with **all existing `x86_64` Verus, M1/M2/M3, fuzz, and QEMU gates staying 100% green**. Independent checkpoints within a phase have strictly disjoint file ownership so a multi-agent swarm can execute them in parallel.

```mermaid
flowchart LR
  subgraph P1["Phase A1: Bootable BOOTAA64.EFI, VMSA MMU & PSCI SMP"]
    A11["A1.1: crates/mmu-aarch64 Verus VMSA + SMP/Buddy/Vault"] --> A13["A1.3: VirtioNet ECAM + LDAR/STLR + QEMU virt Boot"]
    A12["A1.2: kernel arch/aarch64 EL2->EL1t, VBAR, ACPI, GICv3, RNG"] --> A13
    A13 --> A14["A1.4: PSCI CPU_ON SMP + Buddy/Pod-Vault + 9-Scenario E2E"]
    A14 --> A15["A1.5: ubuntu-24.04-arm & macos-15 CI Matrix"]
  end

  subgraph P2["Phase A2: Post-Link arm64-ct (M1, M2, M3) & Sail-Arm"]
    A21["A2.1: crates/arm64-ct Verus AArch64 ISA & Concrete CT"] --> A22["A2.2: Sail-Arm (isla) SMT + Apple Silicon MAP_JIT Runner"]
    A21 --> A23["A2.3: arm64-ct Symbolic Checkers + ct-explorer ADRP Cache"]
    A22 --> A24["A2.4: M1 verify-ct (92+ Certs + 99+ Harnesses)"]
    A23 --> A24
    A24 --> A25["A2.5: M2 verify-safety & M3 verify-secrecy (+ --pod-vault)"]
  end

  subgraph P3["Phase A3: Tier-3 Crypto & asm-equiv-arm64 (14/14)"]
    A31["A3.1: Scalar UMULH P-384, X25519 & Poly1305 + Proofs"] --> A33["A3.3: 8-Block Stitched AES-128-GCM + Proof"]
    A32["A3.2: CE/NEON AES, GHASH, ChaCha20, 4-Way Poly1305 + Proofs"] --> A33
    A33 --> A34["A3.4: NEON ML-KEM NTT & SHA3/NEON Keccak + EFI Byte Gate"]
  end

  subgraph P4["Phase A4: Verified gVNIC & GCE t2a/c4a Production"]
    A41["A4.1: crates/net/src/gvnic.rs Verus GQI_QPL + DQO_RDA"] --> A42["A4.2: kernel gvnic.rs + Static NicDevice Enum"]
    A42 --> A43["A4.3: Full M2 & M3 Binary Proofs on GvnicNet"]
    A43 --> A44["A4.4: OpenTofu ARM64 (t2a pd-standard / c4a hyperdisk)"]
    A44 --> A45["A4.5: GCE t2a & c4a Burn-In, Benchmarks & Docs Sync"]
  end

  A15 --> A24
  A25 --> A31
  A25 --> A32
  A34 --> A43
```

### 6.1 Detailed Checkpoint Ledger (`A1.1`..`A4.5`)

| ID | Depends On | Files Owned (Strict Disjointness) | Deliverable | Primary Verification Command(s) |
|---|---|---|---|---|
| **`A1.1`** | — | `crates/mmu-aarch64/**`, `Cargo.toml`, `.github/workflows/ci.yml` (`verus-crates`) | Verus-verified `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume` Armv8-A 4-level `4 KiB` `TTBR0_EL1` VMSA builder (`spec_translate_4level_vmsa`, `PE32+` `0xAA64` parser, `W^X` `PXN`/`UXN`, `AF` pre-set, Stage 1 `theorem_smp_same_vma_ttbr0_isolation`, Stage 2 `theorem_smp_buddy_pod_isolation`, Stage 2.5 `theorem_smp_pod_vault_isolation`) + unit tests. | `(cd crates/mmu-aarch64 && ../../.tools/verus/cargo-verus verus verify)` && `cargo test -p uws-mmu-aarch64` |
| **`A1.2`** | — | `crates/kernel/src/{arch,acpi,pci,serial,uefi,virtio_rng}/**` | Modularize `crates/kernel` into `arch/{x86_64,aarch64}`; implement `EL2 → EL1t` (`SP_EL0` 512 KiB) / `EL1h` (`SP_EL1` 16 KiB `FAULT_STACK`) handoff, 2 KiB `VBAR_EL1`, ACPI `SPCR`/`PL011`, `GTDT` Generic Timer (`CNTFRQ_EL0`/`CNTV_TVAL_EL0`), `MCFG` PCIe ECAM, `MADT` (`GICC`/`GICD`/`GICR`/`GITS`), `FEAT_DIT`/`SSBS`/`SB`, `GetTime` + `PL031` clock, and `RNDR`/`RNDRRS` + `virtio-rng-pci` + `EFI_RNG_PROTOCOL` fail-closed entropy. | `cargo xtask kernel --release` (x86_64 regression check) && `cargo check -p uws-kernel --target aarch64-unknown-uefi` |
| **`A1.3`** | `A1.1`, `A1.2` | `crates/kernel/src/{main.rs,mmu.rs,serve.rs,virtio_net.rs}`, `xtask/src/{main.rs,build.rs,disk.rs,qemu.rs}` | Wire `uws-mmu-aarch64`, 8-quadword `STLR`/`LDAR` `Core0CtrlPage` seqlock, `VirtioNet` over PCIe ECAM with `DMB OSHST` / `DSB OSHST` / `LDARH` barriers, synchronous `DAIF.I = 1` `WFI` + `ICC_IAR1_EL1`/`ICC_EOIR1_EL1` wakeup, and `xtask --arch aarch64` (`BOOTAA64.EFI` Authenticode signing + `qemu-system-aarch64 -M virt,gic-version=3,its=on` boot self-test on `-cpu neoverse-n1` and `-cpu max`). | `cargo xtask qemu --arch aarch64 --release --test` && `cargo xtask qemu --arch aarch64 --release --test --scalar-cpu` |
| **`A1.4`** | `A1.3` | `crates/kernel/src/smp/**`, `xtask/src/qemu.rs`, `scripts/test-e2e*` | PSCI `CPU_ON` (`0xC400_0003`) direct 64-bit SMP bring-up (`0` indirect branches in `uws_psci_ap_entry`), `ICC_SGI1R_EL1` (`SGI 0`) cross-core fault scrub, Stage 2 Buddy Pods & Stage 2.5 `--features pod-vault` on `aarch64-unknown-uefi`, and all 9 E2E QEMU scenarios (`UWSTLS02` Secret Manager sync, IPv4+IPv6, `--smp=2`, `--smp=2 --pod-vault`). | `cargo xtask qemu --arch aarch64 --release --test --smp=2` && `cargo xtask qemu --arch aarch64 --release --test --smp=2 --pod-vault` && `cargo xtask test-e2e --arch aarch64` |
| **`A1.5`** | `A1.4` | `.github/workflows/ci.yml` | Add native `ubuntu-24.04-arm` (`qemu-system-arm` + `qemu-efi-aarch64` `/usr/share/AAVMF/AAVMF_CODE.fd`) and `macos-15` (Apple Silicon HVF/TCG) CI jobs running tests, fuzzing, and `BOOTAA64.EFI` QEMU `virt` E2E. | `cargo xtask ci --arch aarch64 --skip-verus --skip-m2 --skip-m3` |
| **`A2.1`** | — *(parallel with `A1.*`)* | `crates/arm64-ct/src/{lib.rs,isa/**,concrete/**}` | Verus-verified fixed-4-byte `spec_decode_aarch64`, `eval_aarch64_inst_spec` / `eval_aarch64_inst_exec` (scalar + 128-bit NEON/CE/SHA3 + alignment/`SA0`/`Device-nGnRnE` checks), `A64SpecObs`, AAPCS64 `X18..X30` + `D8..D15` + zero-residue SIMD spec, and leaf concrete trace CT verifier. | `(cd crates/arm64-ct && ../../.tools/verus/cargo-verus verus focus -- --verify-module isa::decoder --verify-module isa::semantics --verify-module isa::simd --verify-module concrete::verifier)` |
| **`A2.2`** | `A2.1`, `A1.3` | `scripts/verify-sail-arm-equiv.py`, `xtask/src/model_checks.rs`, `crates/arm64-ct/tests/**` | Official Arm ASL / `sail-arm` (`isla`) Z3/Bitwuzla bit-exact opcode equivalence check + `yaxpeax-arm` full `BOOTAA64.EFI` `.text` & `25,000`-case decoder fuzz gate + **native Apple Silicon (`MAP_JIT`) & Linux AArch64 (`PROT_EXEC`) silicon differential runner (`8,000+` vectors)** + QEMU `virt` EL1 system vectors. | `python3 scripts/verify-sail-arm-equiv.py` && `cargo test --release -p xtask -- arm64_silicon_differential` |
| **`A2.3`** | `A2.1` | `crates/arm64-ct/src/symbolic/**`, `crates/ct-dag/src/pe.rs`, `crates/ct-explorer/**`, `.github/workflows/ci.yml` (`verus-arm64-ct`) | Verus-proved AArch64 symbolic abstract interpreter & frozen certificate checkers (`check_m1_cert_bundle`, `check_m2_bundle`, `check_m3_bundle` across 8 `verus-arm64-ct` CI shards) + `ct-dag` `0xAA64` loader + `ct-explorer` AAPCS64 binder & `ADRP`+offset `cert-cache` normalizer. | `cargo test -p uws-ct-dag -p uws-ct-explorer` && Verus 8-shard `verus-arm64-ct` focus checks |
| **`A2.4`** | `A1.5`, `A2.2`, `A2.3` | `crates/ct-contracts/src/leaf_ct.rs`, `crates/ct-contracts/tests/leaf_ct.rs`, `xtask/src/ct_concrete.rs` | Milestone **M1 (`verify-ct --arch aarch64`)** on signed `BOOTAA64.EFI`: all 92+ inductive binary CT certificates + 99+ concrete harnesses + key/vault zeroizer `Const(0)` postconditions + `RAW_ORIGIN_VERIFY_TOKEN` `SecretRo` + `.reloc` non-overlap gate. | `cargo xtask verify-ct --arch aarch64` |
| **`A2.5`** | `A2.4` | `crates/ct-contracts/src/{boundaries/**,steady_state.rs,secrecy_policy.rs,fault_handoff.rs}`, `xtask/src/verify.rs` | Milestones **M2 (`verify-safety --arch aarch64`)** & **M3 (`verify-secrecy --arch aarch64`)** on `BOOTAA64.EFI`: whole-image safety, `0` indirect `BR`/`BLR`, `DAIF == 0b1111`, 512 KiB `SP_EL0` & 16 KiB `SP_EL1` bounds, `scrub_live_secrets()` (`5.35 MiB` zeroization), and whole-image `serve_loop` secrecy modulo `RP-1..RP-8` (default SMP + dual-root `--pod-vault`), plus fail-closed negative tests. | `cargo xtask verify-safety --arch aarch64` && `cargo xtask verify-secrecy --arch aarch64` && `cargo xtask verify-safety --arch aarch64 --pod-vault` && `cargo xtask verify-secrecy --arch aarch64 --pod-vault` |
| **`A3.1`** | `A2.5` | `crates/tls/src/simd_hs_arm64.rs` (scalar), `crates/asm-equiv-arm64/src/{lib.rs,p384*,x25519*,poly1305_umulh*}` | Scalar `MUL`/`UMULH` kernels (`uws_u384_mont_mul_umulh`, `uws_x25519_fe_{mul,sq}_umulh`, `uws_poly1305_blocks_umulh`) + `crates/asm-equiv-arm64` `core` shard Verus proofs + M1 binary CT certs. | `(cd crates/asm-equiv-arm64 && ../../.tools/verus/cargo-verus verus focus -- --verify-module p384_mont --verify-module x25519_mul --verify-module x25519_sq --verify-module poly1305)` |
| **`A3.2`** | `A2.5` | `crates/tls/src/simd_aead_arm64.rs`, `crates/asm-equiv-arm64/src/{aes_expand*,aes_ctr*,ghash*,chacha20*,poly1305_neon*}` | Crypto Extension / NEON AEAD kernels (`uws_aes128_expand_key_ce`, `uws_aes128_ctr_xor_ce`, `uws_ghash_update_padded_pmull`, `uws_chacha20_xor_neon`, zero-spill 4-way `uws_poly1305_blocks_neon`) + `aead`/`core` shard Verus proofs + M1 CT certs. | `(cd crates/asm-equiv-arm64 && ../../.tools/verus/cargo-verus verus focus -- --verify-module aes_expand --verify-module aes_ctr --verify-module ghash --verify-module chacha20 --verify-module poly1305_neon)` |
| **`A3.3`** | `A3.1`, `A3.2` | `crates/tls/src/simd_aead_arm64.rs`, `crates/asm-equiv-arm64/src/aes_gcm_stitched*`, `crates/kernel/src/self_test.rs` | Spill-free **8-block (`128 B/iter`) stitched `uws_aes128_ctr_ghash_stitched_ce`** across all 32 `V0..V31` registers + Verus functional-equivalence proof + M1 inductive CT cert + boot `verify_aead_simd_silent` (`135 B` / `279 B` vs. `caps = 0`). | `cargo xtask verify-ct --arch aarch64` && `cargo xtask qemu --arch aarch64 --release --test --smp=2` |
| **`A3.4`** | `A3.3` | `crates/tls/src/simd_hs_arm64.rs`, `crates/asm-equiv-arm64/src/{mlkem_*,keccak_*,kernel_bytes.rs}`, `xtask/src/model_checks.rs` | NEON ML-KEM-768 (`uws_mlkem_{ntt,invntt,basemul_acc}_neon`) + `FEAT_SHA3` & NEON 2-way `Keccak-f[1600]` (`uws_keccak_f1600_x2_{sha3,neon}`) + `hs_neon` shard Verus proofs + post-link `verify_proved_asm_kernels_match_efi` byte-for-byte + `0`-reloc check on `BOOTAA64.EFI`. | `cargo xtask verify --arch aarch64` && `cargo run --release -p xtask -- bench` |
| **`A4.1`** | `A1.5` *(parallel with `A2`/`A3`)* | `crates/net/src/{gvnic.rs,lib.rs,tests/gvnic.rs}`, `xtask/src/fuzz.rs` | Verus-verified `#![no_std]`, `#![forbid(unsafe_code)]` `gVNIC` specification & ring builders (`adminq` `be32`, `GQI_QPL` `be16`/`be32`/`be64` + 3-bit `seq_no` + QPL bounds for `t2a`, `DQO_RDA` `le64` split SQ/CQ + `generation` bit + `SG-2` scatter-gather for `c4a`, `CSUM`/`TSO4`/`TSO6` + SW GSO fallback) + unit & fuzz targets. | `(cd crates/net && ../../.tools/verus/cargo-verus verus focus -- --verify-module gvnic)` && `cargo test -p uws-net` |
| **`A4.2`** | `A4.1`, `A1.4` | `crates/kernel/src/{gvnic.rs,virtio_net.rs,serve.rs,main.rs}` | Zero-heap `GvnicNet` kernel driver (`0x1AE0:0x0042` ECAM probe, boot `adminq` handshake, `BAR2` fixed-VMA `MMIO_NOTIFY_BASE` doorbell mapping, GICv3 ITS per-core MSI-X, static `enum NicDevice { Virtio(VirtioNet), Gvnic(GvnicNet) }` with `0` indirect branches) + synthetic `gve` device loopback harness. | `cargo xtask qemu --arch aarch64 --release --test --smp=2` && `cargo test -p uws-net -- gvnic` |
| **`A4.3`** | `A4.2`, `A3.4` | `crates/ct-contracts/src/**` | Full whole-image **M1 + M2 + M3** binary proofs (`verify-ct`, `verify-safety`, `verify-secrecy`, default SMP + dual-root `--pod-vault`) certifying `NicDevice::{Virtio, Gvnic}` and `SG-2` buddy striping on `BOOTAA64.EFI`. | `cargo xtask ci --arch aarch64` (full Verus + Sail-Arm + Silicon + M1 + M2 + M3 + E2E) |
| **`A4.4`** | `A4.3` | `infra/{variables.tf,origin.tf}`, `scripts/deploy.sh` | OpenTofu multi-arch support: `var.arch` (`"x86_64"` default `e2-micro` Always Free; `"arm64"` `t2a-standard-1/2` or `c4a-standard-1/2`), setting `architecture = "ARM64"`, `guest_os_features = ["UEFI_COMPATIBLE", "GVNIC"]`, `nic_type = "GVNIC"`, and automatic `boot_disk.initialize_params.type` (`"pd-standard"` on `t2a` vs. `"hyperdisk-balanced"` on `c4a`), keeping `uws-budget-guard`, `uws-cert-renewer`, and `uws-watchdog` unchanged. | `infra/tofu.sh validate` && Python Cloud Function unit tests |
| **`A4.5`** | `A4.4` | `AGENTS.md`, `docs/{design,hardware-contract,operations,arm64-design}.md`, `SECURITY.md` | Live Shielded Secure Boot GCE `t2a-standard-1` (Ampere Altra `GQI_QPL`) and `c4a-standard-2 --pod-vault` (Google Axion `DQO_RDA` + `FEAT_DIT` + `FEAT_SHA3` + `FEAT_RNG`) burn-in, AEAD/handshake Gbps & req/s benchmarks, and final documentation sync. | `cargo xtask ci` (both `x86_64` and `aarch64` full pre-push gates) |
