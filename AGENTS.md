# `uws` Agent Guide

`uws` is a `#![no_std]`, zero-heap Rust UEFI unikernel (`x86_64-unknown-uefi`) that serves a static website baked into `.rdata` over TLS 1.3 (`X25519MLKEM768` + ECDSA P-384) on a single Shielded GCE `e2-micro` VM (`us-central1-a`), paired with Verus source-level proofs and post-link `BOOTX64.EFI` `x86_64` machine-code proofs.

Read these alongside the source when changing verification, security, or infrastructure behavior:
- [`docs/design.md`](docs/design.md) — system topology, GCE cost/DoS threat model (direct `:443` vs. optional front-end proxy/CDN), and frozen Verus theorem statements for **M1**, **M2**, and **M3**.
- [`docs/hardware-contract.md`](docs/hardware-contract.md) — sequential `x86_64` `SpecObs` leakage model, `H-BOOT-1` / `H-IRQ-1` assumptions, Intel DOITM vs. unverified `H-DOIT-1..3` CPU timing assumptions, and out-of-scope transient/microarchitectural channels.
- [`docs/operations.md`](docs/operations.md) — GCP bootstrap, encrypted OpenTofu state, off-server ACME v2 DNS-01 certificate renewal, watchdog monitoring, and rollback.
- [`SECURITY.md`](SECURITY.md) — vulnerability reporting and verification scope boundaries.

---

## 1. Crate Roles & Trust Boundaries (Proven vs. TCB)

### Tier 1: Verus-Verified `#![no_std]` Crates
Six of the seven verified crates enforce `#![no_std]`, `#![forbid(unsafe_code)]`, **zero** `assume`/`admit`, and zero external runtime dependencies (`crates/tls` enforces `#![deny(unsafe_code)]`, allowing `unsafe` strictly for the 13 volatile zeroizers inside `crates/tls/src/primitives.rs`):
- `crates/content-format` — binary `UWSC` content-table format with sound & complete parser/lookup equivalence specs (`Content::parse`, `find`).
- `crates/http` — HTTP/1.1 keep-alive request parser (`16,384` B `MAX_HEADER_BYTES`), visible US-ASCII target & `..` rejection, constant-time 64-byte `X-Origin-Verify` authentication and proved full in-place header redaction (`authenticate_and_redact_origin_verify_ct`), `br`/`gzip`/`304` negotiation, and `CachedResponse` zero-replan streaming (`wf()` + panic/overflow/OOB freedom).
- `crates/mmu` — 4-level `x86_64` `W^X` page-table builder & hardware walk model (`spec_translate_4level`, `PT_POOL_PAGES = 128`), pre-setting `PTE_ACCESSED` (`0x20`) and writable `PTE_DIRTY` (`0x40`) with an `A`/`D`-invariant `wf()`, proving global `W^X`, supervisor-only non-huge non-null `MAXPHYADDR`-bounded translations, unmapped `0x0` + 3 stack guard pages, exact PE section/stack/notify-page permissions, MMIO disjointness from `MMIO_NOTIFY_BASE`, arena non-aliasing, 2 MiB `PTE_PS` splitting soundness, and PE32+ header/section parsing (`pe.rs`: `is_pe32_plus_header_page`, `parse_pe32_plus_headers`).
- `crates/net` — Ethernet/ARP/IPv4/ICMP/IPv6/ICMPv6 (Echo, NDP RS/RA/NS/NA with DAD Override-only, unicast NUD, and `/96` or `/128` prefix matching via compile-time `UWS_IPV6_PREFIX_LEN`)/UDP/DNS/DHCPv4 (RFC 2131 Option 51 lease parsing + T1/T2 `DHCPREQUEST` renewal in `serve_loop`)/DHCPv6 (RFC 8415 IA_NA Solicit/Advertise/Request/Reply + T1/T2 renewal)/TCP (IPv4 & IPv6) parsers & builders, unrolled RFC 1071/UDP/TCP/IPv6 upper-layer checksums, stateless SHA-256 SYN cookies (`compute_syn_cookie` & `compute_syn_cookie_v6`), RFC 5961 checks, Go-Back-N `tx_max_sent` (`SND.MAX`), 128-slot `.bss` dual-stack `TlsTcpConn` keep-alive & resumption pool (storing `(peer_is_ipv6, local_ip6, peer_ip6)` with `cycle_age_ticks` non-resetting request/response deadline, `MAX_HANDSHAKE_SLOTS_PER_IP = 16` incomplete-handshake cap, and per-`/32` IPv4 / per-`/64` IPv6 fair-share eviction above `32` slots under full-pool contention), 6-hour dual-key STEK rotation, `validate_and_install_p384_sm_bundle` (`[d]G == SPKI`, leaf SAN/KU/EKU/validity, staging-CA denylist), 4-slot `ClientTcpAssembler`, and Virtio descriptor/ring/PCI-cap proofs (`virtio.rs`: `build_rx_desc_plan`, `build_tx_desc_plan`, `compute_virtio_queue_offsets`, `virtio_{desc_byte,avail_ring,used_ring}_offsets`, `validate_virtio_pci_mmio_cap`) (`wf()` + panic/overflow/OOB freedom; RFC 793/5961/4861/8415 protocol behavior and pool eviction policies are verified by unit/fuzz tests rather than mechanized protocol-completeness theorems).
- `crates/tls` — functional mathematical equivalence specs for SHA-256/384, HMAC, HKDF, Keccak-f[1600], FIPS 203 ML-KEM-768, hybrid `X25519MLKEM768`, RFC 7301 ALPN `http/1.1` negotiation (echoing `"http/1.1"` when offered, omitting when absent, rejecting non-`http/1.1` ALPN lists), ChaCha20-Poly1305 (including RFC 8439 §2.5/§2.8 `spec_rfc8439_poly1305_mac` over $\mathbb{Z}/(2^{130}-5)\mathbb{Z} + \bmod 2^{128}$), 16-lane bitsliced AES-128-GCM, first-principles P-256/P-384/X25519/RSA curve/primality/signature proofs, soundness-verified RFC 5280 X.509v3 chain validation (`GTS Root R1`/`R4`, `ISRG Root X1`/`X2`; outbound-only `allow_p256 = true` for `*.googleapis.com` endpoints supporting Google `WE1`/`WE2` under P-384 `GTS Root R4` alongside RSA `WR2` under `GTS Root R1`, while non-Google outbound endpoints keep P-256 disabled and inbound `:443` served by `uws` remains strictly `X25519MLKEM768` + ECDSA P-384), server-side functional `ensures` on `tls13_record_nonce` (including sequence-number nonce uniqueness), `encrypt_tls13_record`, `decrypt_tls13_record_ct`, `seal_resumption_ticket`, `open_resumption_ticket`, and `server_hs.rs` `CertificateVerify`/`Finished`, `LongTermKeyVault` (encapsulation + zeroization specs), and volatile zeroizers.
- `crates/gcp-codecs` — constant-time HTTP/chunked/JSON/Base64 codecs, `UWSTLS02` P-384 Secret Manager bundle codec, staging-CA rejection guard (`cert_entries_contain_staging_ca` with functional `ensures`, alongside install-time `uws_net::cert_entries_contain_staging_ca_net`), and GCE Metadata / Guest Attributes / Secret Manager request builders.
- `crates/x86-ct` — concrete `x86_64` ISA semantics (`isa/`), leaf concrete trace verifier (`concrete/verifier.rs`), and unified single-pass symbolic abstract interpreter + Verus-proved certificate checkers (`symbolic/`, with frozen theorem corollaries in `symbolic/theorems/{leaf_ct,safety_cfi,secrecy}.rs`) for **M1** (`check_m1_cert_bundle`), **M2** (`check_m2_bundle`), and **M3** (`check_m3_bundle`).

### Tier 2: Post-Link Binary Verification Pipeline (`BOOTX64.EFI`)
`xtask` compiles `crates/kernel` for `x86_64-unknown-uefi` under `a-baseline` (`-C jump-tables=no`, `core::fmt`-free `Serial`), signs `BOOTX64.EFI` with PE32+ Authenticode for UEFI Secure Boot, and feeds the linked image + `build/uws-kernel.map` through three unverified host synthesizers whose output `CertBundle`s are checked fail-closed by verified `uws-x86-ct`:
- `crates/ct-dag` — PE32+ section/`.reloc`/LLD `.map`/PDB parser and symbolic DAG utilities.
- `crates/ct-explorer` — parallel symbolic abstract interpreter, unified `OwnedCertifiedFunc` emitter (`cert_emit.rs` + `secrecy_{releases,pub_ranges,calls,rep_strided}.rs`), and disk cache in `cert-cache/`.
- `crates/ct-contracts` — `@ct_contract` compositional L0/L1/L2 boundary contracts (`boundaries/`), leaf CT specs (`leaf_ct.rs`), steady-state layout & bottom-up stack budgets (`steady_state.rs`), M3-B secret/sink/`RP-1..RP-8` policy (`secrecy_policy.rs`), and the `boot_phase` -> `serve_loop` writable-globals handoff audit.

What each binary milestone proves on the shipped `BOOTX64.EFI`:
1. **M1 (`verify-ct`)**: All-public-inputs sequential non-interference across **88 inductive binary certificates** (plus **97 concrete single-trace harnesses**) covering leaf crypto, ticket/record/key-schedule, `verify_origin_token_64_ct`, `UWSTLS02` CT codecs, and zeroizers (fixed-size key/vault zeroizers `<= 2048 B` carry machine-checked binary zeroed-memory postconditions; the 3 large ML-KEM scratch zeroizers `MlKemScratch`/`PkeScratch`/`SamplerScratch` `> 2048 B` carry Verus source-level zeroization proofs + M1 binary CT proofs), plus `.rdata` `RAW_ORIGIN_VERIFY_TOKEN` `SecretRo` isolation and cross-block `.reloc` non-overlap checks.
2. **M2 (`verify-safety`, alias `verify-m2`)**: Post-boot memory safety, CFI (every branch/call target starts a verified basic block in the certified function graph, with **0 indirect `JMP`/`CALL`**), `IF == 0` outside `sti; hlt; cli`, call-graph acyclicity, and 512 KiB stack bound (`~353.5 KiB` headroom, counting hardware interrupt frames at `hlt` and `uws_irq_eoi_isr`) rooted at `run_network` (`boot_phase` + `serve_loop`) under `H-BOOT-1`. `verify-safety` additionally machine-code verifies: `scrub_live_secrets()` (CT + `5,342,528 B` zeroed-memory postcondition across `LIVE_NET.isn_secret`, `LIVE_NET.tls`, and `LIVE_TLS_CFG`, covering `15/15` writable `BufferRw` `M3_SECRET_FIELDS` = `2,142,992 B`; `RAW_ORIGIN_VERIFY_TOKEN` is `.rdata` `SecretRo` `64 B`), `uws_cpu_exception_handler` (16 KiB `IST1` `DF_STACK`, `216 / 16,384 B`, `0` indirect branches), `panic_claim_and_scrub` (`IF=false` & `IF=true`, `48 B`, `0` indirect branches), `post_ebs_stage_handoff` (`112 B`, `0` indirect branches), and the `global_asm!` trampoline `uws_post_ebs_enter_run_network` -> `run_network` handoff (linked `check_m2_bundle` + `IF=true & DF=true` entry check).
3. **M3 (`verify-secrecy`, alias `verify-m3`)**: Whole-image steady-state secret non-interference rooted at `serve_loop` modulo explicit cryptographic release points `RP-1..RP-8` (including machine-checked `max_len: 16384` cap on `RP-2s`'s `ReleaseWhat::MemSlice`), relying on M2 for CFI & stack bounds and bridged from `boot_phase`'s `RP-9`/`RP-10` Secret Manager load via `H-HANDOFF-1` (`boot_phase` is M2-verified and M1-verified at leaf CT codecs; it scrubs inbound `:443` TLS slots and rotates STEK before entering `serve_loop`, with `verify_boot_to_serve_handoff` auditing every touched global and `check_boot_to_serve_layout_compatibility` proving layout handoff under `spec_post_boot_handoff_pair`, not whole-function M3-checked).

### Unverified Trusted Computing Base (TCB)
- **Pre-`run_network` kernel boot & hardware shim (`crates/kernel/src/{uefi,mmu,arch,pci,virtio_net}.rs`)**: `efi_main` -> `exit_boot_services` -> `kernel_post_ebs` (UEFI handoff, `CR4.LA57 == 0` check, `CR4.PGE` clear, `CR0`/`CR3`/`CR4`/`EFER`/`CPUID`/`invlpg` activation, default UEFI `IA32_PAT`/MTRR `PWT | PCD` = `UC` MMIO semantics, & `snapshot_header_page` volatile byte copy feeding Verus-verified `uws-mmu::pe`; GDT/TSS/IDT setup; `DOIT`/`SPEC_CTRL` MSRs; `MC146818` CMOS RTC with `2025..=2099` + `<= 3600s` jump clamping and 3-read quorum recovery across VM suspend/resume; `RDRAND` stuck-word `0`/`!0`/4x-repeat checks + `RDSEED`; Virtio PCI init with descriptor/ring/PCI-cap arithmetic discharged in `uws-net::virtio`, narrowing `H-VIRTIO-DESC` to `static mut` raw base pointers and a trusted GCE Shielded VM hypervisor/device). Trusted under narrowed `H-BOOT-1`; fault/panic scrubbing (`uws_cpu_exception_handler`, `panic_claim_and_scrub`, `scrub_live_secrets` — stack/DMA buffers remain only in trusted host RAM across VM reset) and the post-EBS handoff (`post_ebs_stage_handoff`, `uws_post_ebs_enter_run_network` -> `run_network`) are post-link machine-code verified.
- **Verifier model, PE parser, policy tables & relocation assumptions**: `crates/x86-ct` concrete ISA/decoder specification (validated against `12,122` `objdump` + `4,600` QEMU TCG vectors — pure ISA opcodes against Verus `eval_inst_spec`, 10 system/atomic/I/O opcodes against host reference semantics — not formal Intel/AMD silicon models), `crates/ct-dag` PE32+ parser, `crates/ct-contracts` layout/secret/sink/`RP-1..RP-8` policy tables, and UEFI load-base relocation invariance (verified at link-time `ImageBase = 0x140000000` with cross-block `.reloc` non-overlap gate + `< 1 GiB` rebased M2/M3 tests).
- **21 small `#[verifier::external_body]` wrappers** — 19 consolidated in `crates/tls/src/primitives.rs` (6 `black_box` barriers + 13 volatile zeroizers after deduplicating `observe_zeroized_u32_8`/`observe_zeroized_u256`) and 2 in `crates/http/src/auth.rs` (constant-time barriers). `crates/x86-ct`, `crates/mmu`, `crates/net`, `crates/gcp-codecs`, and `crates/content-format` have **0** `external_body` items.
- **Host build tools & off-server Cloud Functions**: `crates/site-build`, `crates/content-gen`, `xtask` build/image/signing code, `rustc`/LLVM (for functional codegen; safety/CFI/secrecy are checked post-link), Verus/Z3, and the unit-tested Python 3.13 Gen 2 Cloud Functions in `infra/functions/{budget-guard,renewer,watchdog}`.

---

## 2. Non-Obvious Invariants & Pitfalls

1. **Zero indirect branches & zero SIMD in steady-state code**:
   - M2 and M3 fail closed on **any** indirect `JMP`/`CALL` or SIMD/FP instruction reachable from `run_network`.
   - Never introduce `dyn Trait`, function pointers, closures passed dynamically, `core::fmt` (`write!`, `format_args!`, formatting `panic!` macros — use `Serial` raw byte/integer helpers), or large dense `match` tables without `-C jump-tables=no`.
   - Compiler-inserted speculation hardening (`-x86-speculative-load-hardening` / conditional-edge `lfence`) was experimentally evaluated and intentionally left out of scope (`c-slh-mask` fails LLVM codegen on `x86_64-unknown-uefi` with `Unable to unfold load!`; `b-slh-lfence` adds overhead outside sequential `SpecObs`); `uws` retains `-C jump-tables=no` (0 steady-state indirect branches) + `IA32_SPEC_CTRL` MSRs.
2. **Keep `crates/ct-contracts` synchronized with struct sizes and static globals**:
   - There is no heap (`alloc`); all persistent state lives in fixed `.bss`/`.rdata` statics (`LIVE_NET`, `LIVE_TLS_CFG`, `BUFFERS`, `RX_QUEUE_MEM`, `TX_QUEUE_MEM`, etc.) validated against `build/uws-kernel.map` by `SteadyStatePlacement::from_kernel_map`.
   - Adding, resizing, or reordering fields in secret-bearing or contract-tracked structs (e.g., `TrafficKeys`, `TlsTcpConn`, `NetState`, `TlsServerConfig`) or adding new writable globals touched by `boot_phase` / `serve_loop` requires matching updates in `crates/ct-contracts` (`@ct_contract` preconditions/invariants, `M3_SECRET_FIELDS`, boot-to-serve handoff audit, and M1 harness sizes in `crates/ct-contracts/src/leaf_ct.rs`). Prefer `core::mem::size_of::<T>()` over literal byte counts.
3. **M3 release points (`RP-1..RP-8`) are resolved on compiled machine code**:
   - Steady-state `serve_loop` cannot leak any secret-tainted byte to PCs, memory addresses, port I/O (`COM1`), or Virtio TX sinks (`BUFFERS.tx`, `TX_QUEUE_MEM`, `MMIO_NOTIFY`) outside `RP-1..RP-8`.
   - Refactoring or changing inlining attributes on functions surrounding declassification sites in `crates/{tls,http,net}` can shift release-point resolution in `secrecy_policy.rs`. Run `cargo xtask verify-secrecy --policy-only` (alias `verify-m3 --policy-only`) right after kernel edits to validate secret/sink/release tables and `.reloc` safety in a few seconds.
4. **Verus SMT `rlimit` scoping & `crates/x86-ct` CI shard enforcement**:
   - Scope `reveal(...)` calls inside `assert(...) by { reveal(...); }` blocks instead of function bodies; top-level reveals in large crypto/codec proofs can pass on macOS ARM64 while hitting Z3 `rlimit` timeouts on Linux x86_64 CI.
   - `.github/workflows/ci.yml` (`verus-x86-ct`) enforces that `crates/x86-ct/src/lib.rs` and all `mod.rs` files have **no** `verus!` block and that every `.rs` file containing `verus!` under `crates/x86-ct/src/` (excluding `tests/`) is covered exactly once across the 9-shard `--verify-module` matrix (`core`, `domain`, `step_core_alu`, `step_bit_dispatch`, `step_precise_release`, `term_rep`, `call`, `block`, `bundle_term_theorems`). Update `.github/workflows/ci.yml` whenever `verus!` modules in `crates/x86-ct/src/` change.
5. **Run full-PE `uws-ct-contracts` tests with `--release` (after `BOOTX64.EFI` is built)**:
   - `crates/ct-contracts/tests/` contains the relocated full-PE contract, negative, secrecy explorer, policy, and leaf CT synthesis tests (requiring `target/x86_64-unknown-uefi/release/uws-kernel.efi`, `build/uws-kernel.map`, release optimization, and large worker stacks). Run `cargo test --release -p uws-ct-contracts --all-features` after `cargo xtask kernel --release` (or `cargo xtask ci`, which runs it automatically after `verify_inner`). Pure DAG/explorer tests in `uws-ct-dag` and `uws-ct-explorer` need no built kernel image.
6. **Environment isolation (`UWS_ENV_FILE`) & secret separation**:
   - All verification, fuzzing, and QEMU tests run without `.uws.env` or cloud credentials. Pass `UWS_ENV_FILE=/dev/null` if a local `.uws.env` is present and you want hermetic defaults.
   - Never log, echo, or commit secret payloads (`UWS_ORIGIN_VERIFY_TOKEN`, `UWS_STATE_PASSPHRASE`, `db.key.pem`).
   - Because `uws-budget-guard` unlinks billing on `UWS_GCP_PROJECT` at `1.5x` monthly budget, store operator secrets (`UWS_SB_KEY_SECRET`, `UWS_ORIGIN_VERIFY_TOKEN_SECRET`) and the OpenTofu state bucket (`UWS_TOFU_STATE_BUCKET`) in a separate `UWS_SECRETS_PROJECT` without auto-unlink, and keep `UWS_STATE_PASSPHRASE` outside GCP.

---

## 3. Fast Iteration & Verification Commands

```sh
# Install pinned Verus toolchain into .tools/verus
scripts/install-verus.sh

# Fast targeted Verus check on one module inside a crate
(cd crates/tls && ../../.tools/verus/cargo-verus verus focus -- --num-threads 8 --verify-module p384)

# Fast binary gates during kernel / contract edits
cargo xtask verify-ct                                    # M1: 88 inductive certs + 97 concrete harnesses
cargo xtask verify-secrecy --policy-only                 # M3-B: secret/sink/RP-1..RP-8 tables, boot handoff & .reloc (~2s after build)
cargo xtask verify-safety --skip-verus --only=ServerPoll # M2: single compositional boundary module
cargo xtask verify-secrecy --only=ServerPoll             # M3: single compositional boundary module (or --only=run_network)

# Full whole-image binary verification
cargo xtask verify-safety --skip-verus                       # M2 (alias verify-m2): full post-boot safety, 0 indirect branches & 512 KiB stack bound
cargo xtask verify-secrecy                                   # M3 (alias verify-m3): full serve_loop whole-image secrecy modulo RP-1..RP-8
cargo xtask verify                                       # All Verus crates + objdump/QEMU ISA model checks + M1 + M2 + M3

# Unit tests, fuzzing, QEMU & Cloud Function tests
cargo test --workspace --exclude uws-kernel --exclude uws-ct-contracts --exclude xtask --all-features
cargo test --release -p uws-ct-contracts -p xtask --all-features
python3 -m unittest discover -s infra/functions/budget-guard
python3 -m unittest discover -s infra/functions/renewer
python3 -m unittest discover -s infra/functions/watchdog
cargo run --release -p xtask -- fuzz                     # 1.65M+ hostile inputs across 8 protocol targets
cargo xtask qemu --release --test                        # UEFI boot + self-test in QEMU (Modern Virtio; add --legacy-virtio for Legacy I/O)
cargo xtask test-e2e                                     # 7-scenario QEMU E2E boot Secret Manager UWSTLS02 + dual-stack IPv6 suite

# Complete pre-push CI gate (run locally to conserve GitHub Actions minutes)
cargo xtask ci
```
