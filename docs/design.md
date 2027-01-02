# `uws` Architecture & Design

**Goals:** cheap, hard limits on cost, safe to open source, and as little ongoing maintenance as possible.
**Architecture:** A single free-tier Shielded GCE `e2-micro` VM (`us-central1-a`) running a formally verified Rust unikernel (`x86_64-unknown-uefi`, `#![no_std]`), with static content baked into `.rdata`, TLS 1.3 (`X25519MLKEM768` + ECDSA P-384) certificates issued off-server by Let's Encrypt via ACME v2 DNS-01 and persisted in GCP Secret Manager (`UWSTLS02`), optionally fronted by any reverse proxy or edge CDN via VPC firewall CIDR allowlisting (`https_source_cidrs`) and constant-time `X-Origin-Verify` origin authentication.

---

## 1. Cost Bounds & Defense-in-Depth

| Component | Hard cap? | How `uws` bounds it |
|---|---|---|
| **GCE Origin (`uws-origin`)** | Single free-tier `e2-micro` in `us-central1-a` with 10 GB `pd-standard` boot disk. | Dedicated dual-stack VPC (`uws-net`) opening only TCP `:443` (`0.0.0.0/0` and `::/0` for direct serving, or restricted via `https_source_cidrs` to reverse-proxy/CDN edge CIDRs; supports `enable_public_ipv4 = false` for `$0/mo` external-IP IPv6-only origins). Static `.bss`/`.rdata` allocation means the unikernel cannot amplify memory or disk usage. |
| **Budget Guard (`uws-budget-guard`)** | Automated soft + hard cap via Cloud Billing Budget Pub/Sub notifications (subject to GCP billing-pipeline reporting lag). | At `1.0x` monthly budget (`guard_stop_ratio`), disables all `uws-*` ingress firewall rules and stops instances labeled `uws-guard=stop`. At `1.5x` (`guard_unlink_ratio`), unlinks the billing account from the serving project (`roles/billing.projectManager`). Operator secrets and OpenTofu state can reside in a separate `UWS_SECRETS_PROJECT` unaffected by billing unlink. |
| **Optional Edge Proxy / CDN** | Upstream bandwidth cap (when configured in front of `uws-origin`). | Locking `https_source_cidrs` strictly to proxy/CDN edge IPs and enforcing 64-byte constant-time `X-Origin-Verify` prevents direct internet bandwidth extraction against `uws-origin` while absorbing repeat traffic from edge cache. |

Free-tier footprint: 1 `e2-micro` in `us-central1`, 10 GB `pd-standard` (≤ 30 GB Always Free limit), 1 GiB/month North America egress included in Always Free (additional egress billed at GCE `PREMIUM` tier rates unless shielded by an edge cache), Secret Manager (≤ 6 active versions and ≤ 10k accesses/month free), and 1 delegated Cloud DNS zone for `_acme-challenge.<domain>`.

### 1.1 Deployment Threat Model: Direct GCE Exposure vs. Optional Edge Proxy / CDN

`uws` is designed so that **memory safety, control-flow integrity, and cryptographic key/token secrecy hold directly on the unikernel binary without requiring a proxy or CDN in front of the VM**, whereas **connection-pool availability under slow-drip DoS, viral traffic spikes, and synchronous egress bandwidth caps** benefit from an optional front-end reverse proxy or edge CDN:

| Threat / Dimension | Direct `:443` GCE Exposure (`0.0.0.0/0`) | Behind Optional Edge Proxy / CDN (`https_source_cidrs` + `X-Origin-Verify`) |
|---|---|---|
| **Remote code execution / memory corruption** | **Mitigated in unikernel:** `#![no_std]`, `#![forbid(unsafe_code)]` in verified crates (`#![deny(unsafe_code)]` in `crates/tls`, scoped to volatile zeroizers in `primitives.rs`), zero heap, `W^X` + guard pages, UEFI Secure Boot, Verus source proofs + post-link M2 binary memory/CFI/stack proof (`0` steady-state indirect branches, `~355 KiB` stack headroom) over universally quantified untrusted `ExtStepInput` bytes. | **Identical guarantee.** |
| **Cryptographic key & secret leakage** | **Mitigated in unikernel:** Post-link M1 + M3 binary non-interference proofs across `serve_loop` (`RP-1..RP-8`) for the P-384 leaf key, STEKs, SYN-cookie key, and session keys (`UWS_ORIGIN_VERIFY_TOKEN` is omitted when serving browsers directly). | **Identical M1/M3 binary secrecy guarantee,** plus GCE firewall restricts `:443` to proxy/CDN edge CIDRs and requires 64-byte constant-time `X-Origin-Verify` before serving content. |
| **Cloud / IAM lateral movement** | **Zero steady-state cloud credentials:** `serve_loop` has no reachable TLS client, DNS, or Secret Manager code; `uws-origin` SA holds only read-only `roles/secretmanager.secretAccessor` on `uws-tls`. | **Identical guarantee.** |
| **SYN floods (L4)** | **Mitigated on origin** by stateless SHA-256 SYN cookies (`compute_syn_cookie` / `verify_syn_cookie` for IPv4 and `compute_syn_cookie_v6` / `verify_syn_cookie_v6` for IPv6, zero slot allocation on `SYN`) before allocating any of the 128 `TlsTcpConn` slots. | Absorbed at edge proxy/CDN + stateless SHA-256 SYN cookies on origin. |
| **Slowloris / connection-pool exhaustion (L4/L7 DoS)** | **Mitigated by deadlines & fair-share eviction:** `TlsTcpConn::handle_segment` (`crates/net/src/tls_conn.rs`) tracks both progress-gated `idle_ticks` and a non-resetting `cycle_age_ticks` request/response deadline (closing stalled drips even when 1-byte records or ACKs arrive). Under full-pool contention, `MAX_HANDSHAKE_SLOTS_PER_IP = 64` caps incomplete handshakes per `/32` IPv4 or `/64` IPv6 prefix, and fair-share eviction reclaims slots from any single `/32` IPv4 or `/64` IPv6 prefix holding `> 32` slots. Pool exhaustion is availability-only (zero safety or secrecy impact). | **Mitigated by edge proxy + IP allowlist:** untrusted clients cannot open direct TCP connections to `uws-origin`, and the proxy forwards complete requests over warm connections (while fair-share eviction still bounds any single source `/32` or `/64` under full-pool contention). |
| **Traffic spikes & cold-handshake CPU** | **Bounded by single shared `e2-micro` vCPU:** cold handshakes run software `X25519MLKEM768` + P-384 ECDSA signing in pure Rust (repeat loads use HTTP/1.1 keep-alive and stateless `psk_dhe_ke` tickets). Large viral spikes can CPU-throttle cold handshakes. | **Absorbed by edge cache;** origin sees only cache misses over keep-alive / resumed TLS 1.3 sessions. |
| **Bandwidth / cloud egress bill** | **Asynchronous billing cap only:** `uws-budget-guard` disables `uws-*` ingress firewall rules and stops the VM at `1.0x` budget (and unlinks billing at `1.5x`), **but** GCP Cloud Billing Pub/Sub alerts lag real-time egress by minutes to hours, during which line-rate downloads on GCE `PREMIUM` network tier can accrue egress charges. | **Hard-capped at edge** when GCE firewall blocks non-proxy IPs and the edge CDN enforces a bandwidth or spend limit. |
| **Protocol & network reachability** | Dual-stack IPv4 + IPv6 (`uws-net` implements ARP/IPv4/ICMP/IPv6/ICMPv6/NDP/DHCPv4/DHCPv6/UDP/TCP, supporting link-local `fe80::`, DHCPv6 `/128`, and GCE's delegated `/96` prefix via `UWS_IPV6_PREFIX_LEN`; boot/control-plane client remains internal IPv4-only over Private Google Access), HTTP/1.1 keep-alive from `us-central1`, TCP `:443` only (`:80` closed). | Dual-stack IPv4 + IPv6, HTTP/2 + HTTP/3, Anycast PoPs, and edge `http://` → `https://` redirect when provided by the front-end proxy/CDN. |
| **Hardware & microarchitectural side channels** | Sequential `x86_64` leakage model (`SpecObs`); see [`docs/hardware-contract.md`](hardware-contract.md) for Intel DOITM vs. explicit virtualized/AMD vCPU timing assumptions (`H-DOIT-1..3`), transient/Spectre exclusions, and `H-BOOT-1` / `H-IRQ-1`. Direct internet clients can measure network RTT directly against `uws-origin`. | **Identical hardware contract** ([`docs/hardware-contract.md`](hardware-contract.md)), with direct client connections terminated at the proxy hop. |

---

## 2. System Topology

```mermaid
flowchart LR
  R["Readers (or Optional Edge Proxy / CDN)"] -->|"TLS 1.3 (TCP 443)"| VM["e2-micro unikernel (uws-origin)"]
  VM -->|"HTTP 169.254.169.254"| MD["GCE Metadata Server"]
  VM -->|"TLS 1.3 read UWSTLS02 at boot"| SM["Secret Manager (uws-tls)"]
  REN["uws-cert-renewer (Cloud Run, daily)"] -->|"TLS 1.3 ACME v2 DNS-01"| LE["Let's Encrypt"]
  REN -->|"TXT records"| DNS["Cloud DNS (_acme-challenge.<domain>)"]
  REN -->|"write UWSTLS02"| SM
  REN -->|"reset + verify guest attrs"| VM
  LE -->|"DNS-01 lookup"| DNS
  WD["uws-watchdog (Cloud Run, every 15m)"] -->|"reads uws/* guest attributes + optional HTTPS probe, resets VM if wedged"| VM
```

- **Off-server ACME v2 DNS-01 (`uws-cert-renewer`):** Port 80 is closed on the internet firewall (`uws-allow-https-*` opens only TCP 443). Certificate issuance and renewal run off-server in `uws-cert-renewer` (`infra/renewer.tf`), which persists its ACME account key in `uws-acme-account`, uses ACME ARI (or `< 1/3` lifetime fallback), polls authoritative nameservers for DNS-01 TXT propagation, validates 6 pre-upload invariants, writes `UWSTLS02` (with zeroed account-key slot) to `uws-tls`, resets `uws-origin`, and logs an `ERROR` alert on activation timeout (leaving the new version enabled so `versions/latest` stays readable).
- **Zero-ingress timestamped watchdog (`uws-watchdog`) + reboot-on-panic:** Every 120 seconds of UTC wall-clock time (`MC146818` CMOS RTC), the unikernel `PUT`s the current decimal Unix timestamp to GCE Guest Attribute `uws/heartbeat` (`169.254.169.254:80`), along with `uws/git_rev` (build Git SHA) and `uws/tls_not_after` (certificate expiry Unix timestamp) for external monitoring. Every 15 minutes, `uws-watchdog` enforces `uws/status == "booted"` (detecting `uws/status=booting` reboot loops even when `UWS_WATCHDOG_PROBE_HOSTNAME` is unset), reads `uws/heartbeat`, `uws/git_rev`, and `uws/tls_not_after` via the Compute Engine API, optionally performs a cache-bypassing HTTPS probe (`UWS_WATCHDOG_PROBE_HOSTNAME`), checks TLS certificate expiry, logs `uws/git_rev`, and resets `uws-origin` if it is `RUNNING` (past the 180s initial-boot grace window) and `uws/status != "booted"` or `uws/heartbeat` is missing, non-integer, or older than 600 seconds (while never starting a stopped VM or overriding `uws-budget-guard`). On any CPU exception or Rust `panic!`, under a re-entrancy guard in `crates/kernel/src/arch.rs`, `uws_cpu_exception_handler` (M2-certified on the 16 KiB `IST1` `DF_STACK`) and `panic_claim_and_scrub` (verified under both `IF=false` and `IF=true`) invoke `scrub_live_secrets` (post-link CT + zeroed-memory proof over `5,358,672 B` across `.bss` `isn_secret`, `LIVE_NET.tls`, `LIVE_TLS_CFG`, and `BUDDY_TX_SEC`, covering `18/19` writable `BufferRw` `M3_SECRET_FIELDS` = `2,151,248 B`; `BUDDY_RX_SEC` is read-only `StackArgRo` `8,192 B` and `RAW_ORIGIN_VERIFY_TOKEN` is `.rdata` `SecretRo` `64 B`) before hardware reset (`0xcf9` / `0x64` / masked `cli; hlt`); stack and DMA buffers remain only in trusted host RAM across VM reset.

---

## 3. Unikernel Architecture

Single core, single event loop, zero heap allocation (`#![no_std]`), zero external runtime dependencies in verified crates. All tables and packet buffers have fixed sizes chosen at compile time.

```mermaid
flowchart TB
  subgraph TCB["Trusted hardware shim (audited, not proved)"]
    boot["UEFI entry / W^X MMU / GDT+TSS+IDT / CMOS RTC / virtio-net / RDRAND+RDSEED / PIT"]
  end
  boot --> eth["uws-net: Ethernet / ARP / IPv4 / ICMP / IPv6 / ICMPv6+NDP / UDP / DNS / DHCPv4+DHCPv6 / TCP (v4+v6 SYN cookies + 128-slot pool)"]
  eth --> tls["uws-tls: TLS 1.3 server & client (X25519MLKEM768, psk_dhe_ke) + ASN.1 DER X.509v3 + P-256/P-384/ML-KEM/Keccak"]
  tls --> http["uws-http: HTTP/1.1 16 KiB keep-alive parser, X-Origin-Verify, CachedResponse zero-replan streamer"]
  tls --> acme["uws-gcp-codecs: constant-time HTTP/chunked/JSON/Base64 + UWSTLS02 Secret Manager codecs"]
  content[("uws-content-format: .rodata content table")] --> http
  ct["uws-x86-ct: post-link PE32+ x86_64 M1/M2/M3 safety, CFI & secrecy verifier"] -.->|"verifies linked BOOTX64.EFI"| tls
```

### 3.1 GCE Platform Integration

| Concern | Choice |
|---|---|
| Boot | PE32+ Authenticode-signed `x86_64-unknown-uefi` application (`enable_secure_boot = true`) on a 1 GiB GPT + FAT16 EFI System Partition (`EFI/BOOT/BOOTX64.EFI`), packaged as an `oldgnu` `disk.raw` tarball (`uws-gce-image.tar.gz`). |
| CPU & MMU | Single- or multi-vCPU SMP (`CR3[c]` same-VMA per-core isolation proved by `uws-mmu::smp::theorem_smp_same_vma_cr3_isolation`, **Stage 2 Buddy-Pod** isolation proved by `theorem_smp_buddy_pod_isolation` across `PD[257]`/`PD[258]`, and optional **`--features pod-vault` (`S2.5`)** hardware-MMU key-vault privilege separation proved by `theorem_smp_pod_vault_isolation` / `verify_pod_vault_isolated_exec` where Frontend Core `2p` unmaps `LIVE_TLS_CFG + 0x2000` (`LongTermKeyVault`) and Vault Core `2p + 1` unmaps NIC MMIO + `LIVE_NET` + DMA rings, all verified at runtime before locking `ARENA` `R-- | NX`), kernel-owned `W^X` page tables (`NXE=1`, `WP=1`, `SMEP=1`, `SMAP=1`, guard pages, low `< 1 MiB` SIPI trampoline unmapped & zeroed), `DOIT` + `SPEC_CTRL` MSRs when enumerated, Priority-Class-3 LAPIC (`1000 Hz` periodic timer + MSI-X EOI with 8259 PIC fallback), and `#NMI` `IST1` cross-core fault scrub (`lapic_send_nmi_all_excl_self_and_wait`, role-dispatched via `POD_VAULT_SCRUB_ROLE` under `--features pod-vault`). |
| Clock | Hardware `MC146818` CMOS RTC (`0x70`/`0x71`, UIP-free double-read, BCD/binary + 12h/24h UTC conversion via `civil_to_unix_secs`, rejecting years outside `2025..=2099`) with monotonic floor, `<= 3600s` forward-jump clamping, and 3-read quorum recovery after `> 3600s` clock steps such as VM suspend/resume (`arch::unix_time_secs()`). |
| NIC | `virtio-net` PCI transport (Modern Virtio 1.0 MMIO or Legacy I/O) with `LFENCE` + `read_volatile` DMA ring isolation, `CSUM`/`HOST_TSO4`/`HOST_TSO6` offload with verified SW GSO fallback, `VIRTIO_NET_F_MQ` + `VIRTIO_NET_F_CTRL_VQ` multi-queue per-core RX/TX pairs with PCI MSI-X vectors, `256`-slot RX / `128 x 16 KiB` zero-copy async TX rings + `SG-2` descriptors `128..160` (`16 x 128 B` header staging + direct DMA from `BUDDY_RX_CT_VMA` for pipelined `2×` buddy record striping), `P == 1` idle-AP buddy helper loop, symmetric idle-buddy `REQ_KIND_TLS13_HS` offload (`<= 2048 B` ClientHello, 2 pure-secret `BuddyHsSecrets` slots), cached `x25519_basepoint` on key rotation (`RP-4`), `VIRTIO_RING_F_EVENT_IDX`, RFC 7323 TCP Window Scaling (`WScale`), 26+6 SYN cookies, deterministic 6-hour epoch STEK (`HKDF-Expand-Label(stek_master_seed, "uws stek v1", be64(epoch), 32)` for lockless cross-core TLS 1.3 resumption), division-free RFC 5681 `cwnd`, and `260,160 B` record-aligned scaled send window, supporting GCE's `/32` DHCP lease and off-link gateway routing. |
| Entropy | Mandatory hardware `RDRAND` (fail-closed with stuck-word `0`/`!0`/4x-repeat checks) + `RDSEED` mixed through SHA-256 into ephemeral X25519, ML-KEM-768 encapsulation, ECDSA P-384, stateless TLS 1.3 `psk_dhe_ke` ticket keys, stateless SYN-cookie keys, TCP ISNs, and outbound DNS TXIDs/ports. |
| Storage | Boot disk is used solely by UEFI firmware to load `BOOTX64.EFI`. The unikernel has no block driver and no writable filesystem; persistent TLS state lives in GCP Secret Manager (`UWSTLS02` P-384 binary bundle). |

### 3.2 Certificate Lifecycle (`UWSTLS02`, Off-Server Renewer)

Certificate issuance and renewal run off-server in the `uws-cert-renewer` Cloud Function (`infra/renewer.tf`, `infra/functions/renewer/`), which runs daily via Cloud Scheduler, performs ACME v2 DNS-01 against Cloud DNS (`var.acme_dns_zone`), writes a `UWSTLS02` (P-384) binary bundle as a new version of `google_secret_manager_secret.tls`, and resets `uws-origin` if `RUNNING`.

At boot (`boot_phase` -> `gcp_boot_sync`, covered by M1 + M2):
1. Acquire DHCPv4 lease and gateway ARP, then write `uws/status = "booting"` and `uws/git_rev` (without a heartbeat yet) to `169.254.169.254:80`.
2. Retry up to 4 times with exponential backoff (`2s, 4s, 8s`): fetch an OAuth2 access token from `169.254.169.254:80`, resolve `secretmanager.googleapis.com` via `169.254.169.254:53`, and fetch `projects/<project>/secrets/uws-tls/versions/latest:access` over outbound TLS 1.3.
3. Parse the `UWSTLS02` bundle in constant time (`parse_tls_secret_bundle_v2`), reject staging CA chains on production builds, install the P-384 leaf key and certificate chain into `LIVE_TLS_CFG` (`validate_and_install_p384_sm_bundle`), transition to `uws/status = "booted"` + initial `uws/heartbeat` and `uws/tls_not_after`, run post-`boot_phase` SMP AP bring-up (`smp::bring_up_aps`: clone hydrated `.data`/`.bss`/stacks/DMA into per-core `CR3[c]` via `uws_mmu::build_ap_page_tables`, wake APs via 16→32→64-bit SIPI trampoline, unmap/zero trampoline, lock `ARENA` `R-- | NX`, and verify `(I-1)..(I-5)` across all cores via Verus-verified `verify_smp_arenas_isolated_exec`), and enter `serve_loop` on Core 0 (`uws_enter_serve_loop`) and every AP (`uws_ap_enter_serve_loop`). On persistent failure, scrub `.bss` secrets, broadcast `#NMI` (`IST1`) cross-core scrub, and reset via `arch::fatal_reboot_or_halt()`.

Full bootstrap, deployment, renewal, and rollback steps are in [`docs/operations.md`](operations.md).

---

## 4. Verification Summary (10,000+ Verus Proofs, Zero `assume`s)

| Crate | Verified Items | Key Proven Guarantees |
|---|---:|---|
| `uws-content-format` | 29 | Sound & complete binary content table parser (`Content::parse`), panic/overflow-free accessors, and exact key lookup (`find`). |
| `uws-http` | 163 | Totality, bounds safety, and RFC 9112 §3.2 visible US-ASCII (`0x21..=0x7e`) path enforcement of HTTP/1.1 request parsing up to `16,384` B (`MAX_HEADER_BYTES`, including `Host`, `Connection` keep-alive/close, and `X-Origin-Verify`), **full in-place redaction proof** overwriting every `X-Origin-Verify` header value (`authenticate_and_redact_origin_verify_ct`, paired with `RP-2s`'s machine-checked `ReleaseWhat::MemSlice { ..., max_len: 16384 }` cap and machine-code CT proved in `uws-x86-ct`) & 64-byte token verification, path traversal rejection (`..`), `Accept-Encoding` (`br`/`gzip`/`identity`) and `If-None-Match` (`304`) negotiation, and single-shot pre-rendered `CachedResponse` zero-replan streaming (`plan_cached_response_from_ranges_preauth_into` / `copy_range`). |
| `uws-mmu` | 300+ | 4-level `x86_64` `W^X` page-table builder & hardware walk model (`spec_translate_4level`, `PT_POOL_PAGES = 128`), pre-setting `PTE_ACCESSED` (`0x20`) and writable `PTE_DIRTY` (`0x40`) with an `A`/`D`-invariant `wf()` so hardware page-table walks never break post-`CR3` invariants, proving global `W^X`, supervisor-only non-huge non-null `MAXPHYADDR`-bounded translations, unmapped `0x0` + 3 stack guard pages, exact PE section/stack/notify-page permissions, MMIO disjointness from `MMIO_NOTIFY_BASE`, arena non-aliasing, 2 MiB `PTE_PS` splitting soundness, PE32+ header/section parsing (`pe.rs`: `is_pe32_plus_header_page`, `parse_pe32_plus_headers`), **Stage 1 SMP same-VMA `CR3[c]` isolation (`smp.rs`: `build_ap_page_tables`, `lock_vma_range_ro`, `unmap_vma_range`, `verify_smp_arenas_isolated_exec`, and `theorem_smp_same_vma_cr3_isolation` proving `(I-1)..(I-5)` across all cores)**, **Stage 2 Buddy-Pod fixed-VMA slab isolation (`PD[257]`/`PD[258]`, `BUDDY_{TX,RX}_{PUB,SEC,CT}_VMA` at `0x1_6020_0000`/`0x1_6040_0000`, `1,768 KiB` unmapped `BUDDY_GUARD_VMA` gap, `map_buddy_slabs_checked`, `verify_buddy_pods_isolated_exec`, and `theorem_smp_buddy_pod_isolation`)**, and **Stage 2.5 `--features pod-vault` asymmetric `CR3[2p]`/`CR3[2p + 1]` isolation (`verify_pod_vault_isolated_exec` and `theorem_smp_pod_vault_isolation`)**. |
| `uws-net` | 580+ | Bit-vector round-trips for big-endian integers; overflow-free unrolled RFC 1071, UDP, TCP, and IPv6 upper-layer checksums; Ethernet, ARP, IPv4, ICMP, IPv6 (RFC 8200 fixed 40-byte header with wire-valid unicast filtering), ICMPv6 (Echo Request/Reply, NDP RS/RA/NS/NA with DAD Override-only, unicast NUD, and `/96` or `/128` prefix ownership via `UWS_IPV6_PREFIX_LEN`), UDP, DNS, DHCPv4 (including RFC 2131 Option 51 lease parsing and T1/T2 `DHCPREQUEST` renewal in `serve_loop`), DHCPv6 (RFC 8415 IA_NA Solicit/Advertise/Request/Reply + T1/T2 renewal), and dual-stack TCP parsers/builders; `wf()` + panic/overflow/OOB freedom for stateless SHA-256 SYN cookies (IPv4 & IPv6), RFC 5961 `RST`/`SYN` checks, RFC 5681 3-duplicate-ACK fast retransmit, RFC 793 §3.3 overlapping TCP segment prefix trimming, Go-Back-N `tx_max_sent` (`SND.MAX`) tracking, SHA-256 PRF ISNs, full RFC 8446 `16,648` B `TLS_RX_CAP` / `16,640` B application-data record decryption capacity (with immediate `TCP_RST` on `> 16,640` B record headers), `1420 B` IPv4 / `1220 B` IPv6 MSS with peer MSS clamping and up to `16,384 B` outbound TLS 1.3 record framing (segmented across MSS), `O(1)` `active_tx_slot` streaming, 128-slot `.bss` dual-stack HTTP/1.1 keep-alive & TLS 1.3 resumption `TlsTcpConn` + `NetState` invariant preservation with compact `ConnMeta` table, `u64` lo/hi bitmasks, and fair round-robin TX quantum (`cycle_age_ticks` non-resetting deadline, `MAX_HANDSHAKE_SLOTS_PER_IP = 64` incomplete-handshake cap, and per-`/32` IPv4 / per-`/64` IPv6 fair-share eviction above `32` slots under full-pool contention; RFC 793/5961/4861/8415 protocol behavior and timeout/eviction policies are validated by unit/fuzz tests rather than mechanized protocol-completeness theorems), `ClientTcpAssembler::ingest` out-of-order reassembly bounds and prefix preservation, `validate_and_install_p384_sm_bundle` (`[d]G == SPKI`, leaf SAN/KU/EKU/validity, staging-CA denylist), dual-key 6-hour STEK rotation, **Stage 2 Buddy-Pod & S2.5 `--features pod-vault` zones & helpers** (`buddy.rs`: `Buddy{Pub,Sec,Ct}Zone`, `buddy_seal_app_record{,_raw}`, `buddy_process_tls13_client_hello`, `buddy_verify_client_finished_and_seal_nst` for `REQ_KIND_SEAL_NST = 3`, `TlsServerConfig::set_x25519_priv_and_cache_pub` keeping `0x3000 B` `TlsServerConfig` with `cached_x25519_pub` in public pages `[0x0000..0x2000)`, `TlsTcpConn::{ingest_deferred_ch_segment, install_buddy_hs_result, install_buddy_hs_result_no_vault, install_buddy_nst_result, handle_segment_parts_no_vault}`, `NetState::handle_frame_https_no_vault`), and Virtio RX/TX descriptor, `SG-2` scatter-gather descriptors `128..160` (`build_tx_desc_plan_sg2`, `lemma_sg2_disjoint_from_inline_and_peers`), queue-offset, PCI MMIO capability, and `CSUM`/`HOST_TSO4`/`HOST_TSO6` offload proofs (`virtio.rs`). |
| `uws-tls` | 3,136 | Functional specs for 64-round FIPS 180-4 SHA-256, 80-round SHA-384, RFC 2104 HMAC-SHA256 & HMAC-SHA384, RFC 5869 HKDF-SHA256, RFC 8446 §7.1 `hkdf_expand_label` & `derive_secret`, FIPS 202 `Keccak-f[1600]` sponge/XOF (`SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256`), FIPS 203 ML-KEM-768 (`keygen_into`, `encaps_into`, `decaps_into`, modulus/hash checks, exact zero-branch Barrett reduction, fail-closed `SampleNTT` cap, implicit rejection), hybrid `X25519MLKEM768` (`0x11EC`) inbound + outbound key exchange, RFC 7301 ALPN `http/1.1` negotiation (echoing `"http/1.1"` when offered, omitting when absent, rejecting non-`http/1.1` ALPN lists), server-preferred ChaCha20-Poly1305 (including RFC 8439 §2.5/§2.8 `spec_rfc8439_poly1305_mac` over $\mathbb{Z}/(2^{130}-5)\mathbb{Z} + \bmod 2^{128}$), and 16-lane bitsliced Canright $\text{GF}(((2^2)^2)^2)$ AES-128-GCM; zero-`assume` curve-arithmetic, primality, abelian group-law, and signature/key-agreement proofs for NIST P-256 (ECDSA verify), 5-limb radix-$2^{51}$ RFC 7748 X25519, and NIST P-384 (Pocklington primality, 64-bit Montgomery Jacobian/mixed curve arithmetic & comb base-point scalar multiplication, deterministic HMAC-SHA384 ECDSA P-384 keygen & constant-time DER signing `p384_ecdsa_sign_raw`/`p384_ecdsa_sign_der`, and 384-step Shamir verification); CIOS Montgomery RSA-2048..4096 PKCS#1 v1.5 & PSS verification; soundness-verified RFC 5280 X.509v3 DER parsing & `1..=6`-cert chain policy (`GTS Root R1`/`R4`, `ISRG Root X1`/`X2`; outbound-only `allow_p256 = true` for `*.googleapis.com` endpoints supporting Google `WE1`/`WE2` under P-384 `GTS Root R4` alongside RSA `WR2` under `GTS Root R1`, while non-Google outbound endpoints keep P-256 disabled and inbound `:443` served by `uws` remains strictly `X25519MLKEM768` + ECDSA P-384); functional Verus `ensures` on server-side `tls13_record_nonce` (including sequence-number nonce uniqueness), `encrypt_tls13_record`, `decrypt_tls13_record_ct`, `seal_resumption_ticket`, `open_resumption_ticket`, and `server_hs.rs` `CertificateVerify`/`Finished`; `LongTermKeyVault` (encapsulation + zeroization specs) & `SessionKeyVault`; and DCE-resistant volatile zeroization. |
| `uws-gcp-codecs` | 175 | Constant-time HTTP/1.1 (incl. chunked) deframing (`http_deframe_ct`, `http_copy_body_from_desc`), constant-time JSON string field extraction with shift compaction (`json_extract_string_field_ct`), constant-time strict Base64 decoding (`base64_decode_strict_ct`), `UWSTLS02` (P-384) binary Secret Manager bundle codec & constant-time header validator (`encode_tls_secret_bundle_v2`, `parse_tls_secret_bundle_v2`, `validate_tls_secret_bundle_hdr_v2_ct`, `sm_bundle_v2_public_ranges`), decimal formatters, GCE Metadata / Guest Attributes / GCP Secret Manager request builders, and `cert_entries_contain_staging_ca` staging-certificate guard (with functional `ensures`, alongside install-time `uws_net::cert_entries_contain_staging_ca_net`). |
| `uws-x86-ct` | 2,200+ | Concrete `x86_64` ISA semantics (including nondeterministic Intel-SDM-UNDEFINED flag & `SHLD`/`SHRD` `W16` `cnt > 16` modeling via `ExtStepInput`, `!has_66` on `endbr64`/`pause`, and Verus-verified `eval_inst_ext_exec`; cross-checked against QEMU TCG across `4,600` scalar/system/atomic vectors + `5` ring-0 IDT checks + `2,143` SIMD/BMI2/ADX/AES-NI/PCLMULQDQ vectors covering full `R8..R15`/`YMM0..YMM15`/`ptr_off` + `18` unaligned `VMOVDQA` `#GP(0)` traps, `66` formal SDM/Sail ISA corner-case unit tests, plus a native `x86-64` Linux silicon differential runner — not formal Intel/AMD silicon models; SIMD dispatch gated at boot on `CPUID(0x0D, 0)` + pinned `XCR0 = 0x7`), PE32+ `.text` decoder (cross-checked against `iced-x86` across `101,854` linked instructions + `12,912` structured VEX2/VEX3/`0F38`/`0F3A`/`PXOR`/prefix fuzz cases with `0` discrepancies), region/interrupt/DMA memory model, general inductive loop-widening certificate verifier, machine-checked Milestone M1 all-public-inputs constant-time non-interference proofs (`lemma_m1_cert_noninterference_all_public_inputs`) across **92 all-public-inputs inductive binary certificates** (plus **99 concrete single-trace harnesses**) in `BOOTX64.EFI` (`cargo xtask verify-ct`; fixed-size key/vault zeroizers `<= 2048 B` carry machine-checked binary zeroed-memory postconditions, while the 3 large ML-KEM scratch zeroizers `MlKemScratch`/`PkeScratch`/`SamplerScratch` `> 2048 B` carry Verus source-level zeroization proofs + M1 binary CT proofs), Milestone M2 steady-state memory safety, CFI (every branch/call target starts a verified basic block in the certified function graph, 0 indirect `JMP`/`CALL`), `IF == 0` outside `sti; hlt; cli`, call-graph acyclicity, and 512 KiB stack-bound verifier (`check_m2_bundle` / `lemma_m2_steady_state_safety_and_cfi`, `cargo xtask verify-m2`; 542 unique functions / 6,243 certified instances, 128,042 blocks, 1,045,206 insts, `~355.0 KiB` stack headroom; plus `scrub_live_secrets` CT + `5,358,672 B` zeroization covering `18/19` writable `M3_SECRET_FIELDS` = `2,151,248 B`, `uws_cpu_exception_handler` on 16 KiB `IST1` `DF_STACK`, `panic_claim_and_scrub`, `post_ebs_stage_handoff`, and the `uws_post_ebs_enter_run_network` -> `run_network`, `uws_enter_serve_loop` -> `serve_loop`, and `uws_ap_enter_serve_loop` -> `serve_loop` linked handoffs), and Milestone M3 whole-image steady-state secrecy verifier rooted at `serve_loop` (`check_m3_bundle` / `lemma_m3_steady_state_secrecy_modulo_releases`, `cargo xtask verify-secrecy` (alias `verify-m3`); 391 unique functions / 4,506 certified instances, 122,191 blocks, 987,608 insts, 27 release sites across `RP-1..RP-8` with `max_len: 16384` cap on `RP-2s`, 20 static secret fields totaling 2,159,504 B, 8 sinks, 0 indirect branches, relying on M2 for CFI & stack bounds). |
| `uws-asm-equiv` | 3,600+ (`26` `verus!` modules, 3 CI shards) | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume` machine-code functional-equivalence proofs over `uws-x86-ct`'s `spec_decode_x86_64` + `eval_inst_ext_spec` / `eval_simd_inst_spec` proving all **14/14** Tier-3 `global_asm!` crypto kernels (`uws_x25519_fe_{sq,mul}_bmi2_adx`, `uws_u384_mont_mul_bmi2_adx`, `uws_poly1305_blocks_{fast_x86,avx2}`, `uws_aes128_{expand_key,ctr_xor,ctr_ghash_stitched}_aesni`, `uws_ghash_update_padded_pclmul`, `uws_chacha20_xor_avx2`, `uws_mlkem_{ntt,invntt,basemul_acc}_avx2`, `uws_keccak_f1600_x4_avx2`) against `uws-tls`'s mathematical specifications (including win64 ABI, `XMM6..XMM15[127:0]` preservation, `vzeroupper` zero-residue, stack-scratch zeroization, and byte-exact memory framing), paired with post-link `BOOTX64.EFI` byte-for-byte + zero-relocation checking (`verify_proved_asm_kernels_match_efi`). |

---

## 5. Least-Privilege IAM (`uws-origin` & `uws-cert-renewer`)

| Principal | Resource | Role |
|---|---|---|
| `uws-origin` | Secret `uws-tls` | `roles/secretmanager.secretAccessor` (read-only) |
| `uws-origin` | Own VM instance | `compute.instances.setGuestAttributes` (implicit via metadata server) |
| `uws-cert-renewer` | Secret `uws-acme-account` | `roles/secretmanager.secretAccessor`, `roles/secretmanager.secretVersionAdder` |
| `uws-cert-renewer` | Secret `uws-tls` | `roles/secretmanager.secretAccessor`, `roles/secretmanager.secretVersionAdder` |
| `uws-cert-renewer` | Cloud DNS zone (`var.acme_dns_zone`) | `roles/dns.admin` (zone-scoped) |
| `uws-cert-renewer` | Instance `uws-origin` | Custom role (`compute.instances.get`, `getGuestAttributes`, `reset` — instance-scoped) |

`uws-origin` has **zero project-wide IAM roles**; `uws-cert-renewer` holds only `roles/eventarc.eventReceiver` at project scope for Pub/Sub Eventarc delivery, with all secret, Cloud DNS, and Compute permissions strictly resource-scoped.

---

## 6. Binary Machine-Code Verification Model & Frozen Milestone Theorems (M1–M3)

All binary-level machine-code proofs in [`crates/x86-ct`](../crates/x86-ct) operate directly on the linked PE32+ image (`BOOTX64.EFI` / `uws-kernel.efi` built under `a-baseline`: `-C jump-tables=no`, `core::fmt`-free `Serial`) under the hardware contract in [`docs/hardware-contract.md`](hardware-contract.md). The concrete execution model, region/invariant model, interrupt delivery semantics, observation trace, release-point extraction, and Milestone **M1–M3** theorem statements below are **frozen** prior to M1–M3 certification.

### 6.1 Concrete Machine State, Interrupts, DMA, Observations, and Release Points

```rust
/// Port I/O leakage observation (`IN` exposes port + width; `OUT` exposes port + width + value,
/// capturing all `COM1` `0x3f8..=0x3fd` serial writes, PIC EOIs `0xa0`/`0x20`, CMOS, and Virtio Legacy I/O).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PortIoObs {
    In { port: u16, width: Width },
    Out { port: u16, width: Width, val: u32 },
}

/// Side-channel and external-sink observation emitted by a single concrete `x86_64` step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpecObs {
    pub rip: u64,
    pub next_rip: u64,
    pub mem_read: Option<(u64, u8)>,
    pub mem_write: Option<(u64, u8)>,
    pub dyn_shift: Option<u8>,
    pub var_time_operands: Option<(u64, u64, u64)>,
    pub rep_active: Option<(bool, bool)>,
    pub port_io: Option<PortIoObs>,
    /// `(sink_byte_mask, masked_written_bytes)` whenever a memory store writes >= 1 byte
    /// inside `s.mem_sink` (`BUFFERS.tx`, `TX_QUEUE_MEM`, or `MMIO_NOTIFY`); `None` otherwise.
    pub sink_write: Option<(u8, u64)>,
}

/// Concrete `x86_64` architectural state (`16` GPRs as `128` flat bytes, status `RFLAGS` + `IF`,
/// `RIP`, interrupt vector target `irq_handler_rip` = `uws_irq_eoi_isr`, byte-granular
/// readable/writable/sink/DMA maps, byte memory `mem`, and private hardware RNG stream `rng_tape`).
pub struct SpecConcreteState {
    pub regs: Seq<u8>,
    pub flags: ArchFlags,
    pub if_flag: bool,
    pub rip: u64,
    pub irq_handler_rip: u64,
    pub mem_readable: Map<u64, bool>,
    pub mem_writable: Map<u64, bool>,
    pub mem_sink: Map<u64, bool>,
    pub mem_dma: Map<u64, bool>,
    pub mem: Map<u64, u8>,
    pub rng_tape: Map<nat, u64>,
    pub rng_pos: nat,
}

/// Public external hardware, Virtio DMA, and interrupt input at a single execution step.
/// Quantified universally (`forall|ext_tape: Seq<ExtStepInput>|`) with zero preconditions:
/// `dma_writes` updates `s.mem[a]` strictly at addresses with `s.mem_dma[a] == true`
/// (`RX_QUEUE_MEM`, `BUFFERS.rx`, and `TX_QUEUE_MEM` in M2–M3; empty in M1).
pub struct ExtStepInput {
    pub port_in_val: u32,
    pub cpuid_out: (u32, u32, u32, u32),
    pub rdtsc_val: u64,
    pub rng_ok: bool,
    pub irq_deliver: bool,
    pub dma_writes: Seq<(u64, u8)>,
    pub undef_flags: ArchFlags,
    pub undef_val: u64,
}
```

- **Maskable Interrupt Delivery at `hlt` & `uws_irq_eoi_isr` (`P3.3`):** `arch::idle_wait` (`sti; hlt; cli`, reached from `run_network` and `client/tls.rs`) is the sole post-boot steady-state path where `RFLAGS.IF == 1` (**machine-checked by `uws-x86-ct`**, which rejects `if_flag != Const(false)` at every instruction except `sti` immediately preceding `hlt` and `hlt` immediately preceding `cli`). At `X86Inst::Hlt` with `s.if_flag == true`:
  - if `ext.irq_deliver == false`, execution remains halted at `s.rip` (`next_rip = s.rip`);
  - if `ext.irq_deliver == true`, the CPU aligns `RSP` to `aligned_rsp = old_rsp & !0xf`, allocates the 5-quadword (`40`-byte) CPL0 x86-64 interrupt frame at `frame_rsp = aligned_rsp - 40` (`[fallthrough_rip, KERNEL_CS (0x08), packed_rflags, old_rsp, KERNEL_SS (0x10)]`), checks `s.mem_writable[frame_rsp .. frame_rsp + 40)` (and `!s.mem_sink`), clears `if_flag = false`, sets `RSP = frame_rsp` and `RIP = s.irq_handler_rip` (`uws_irq_eoi_isr`), and emits `mem_write = Some((frame_rsp, 40))`. `uws_irq_eoi_isr` (`push rax; mov al, 0x20; out 0xa0, al; out 0x20, al; pop rax; iretq`) executes from `.text` under its own `FuncCert`, emitting both `OUT` port observations and restoring `RIP`, `RSP`, `flags`, and `if_flag` via `X86Inst::Iretq`. Both the 16-byte alignment pad (`<= 8` B), the `40`-byte interrupt frame, and `uws_irq_eoi_isr`'s `8`-byte `push rax` (`<= 56` B total) count directly toward the M2 stack bound. Non-maskable interrupts (`NMI`), `SMI`, and `#MC` cannot be masked by `cli` and are stated in `H-BOOT-1` / `H-IRQ-1`.
- **Region Memory & Value Invariants (`P3.1`–`P3.2`):**
  - Each certified `MemRegionSpec` has a default security class `RegionDefault::{Secret, PubUnknown}` plus `is_sink: bool` and `is_dma: bool`, overlaid with byte-granular `TrackedMemByte` overrides. A store at a non-constant offset proven to lie in `[lo, hi)` weakens only tracked bytes inside `[lo, hi)` while preserving all tracked bytes outside `[lo, hi)`.
  - Each `FuncCert` carries structured per-region value invariants `RegionValInv` (`WordRange` bounding `width`-byte words at strided offsets `start_off + q * stride + field_off < end_off` to `[lo, hi]`, and `PtrInRegion` bounding 8-byte pointers to `[base(target), base(target) + len(target) - min_rem_len]`). Every store must provably preserve every invariant on its target region (`is_dma` regions may carry zero invariants), and loads from invariant slots may assume them; loads from unconstrained `PubUnknown` memory yield fresh unconstrained public variables requiring explicit machine-code bounds checks.
- **Annotated Release Points (`RP-1`–`RP-10`):**

```rust
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReleaseId {
    Rp1, Rp2, Rp3, Rp4, Rp5, Rp6, Rp7, Rp8, Rp9, Rp10,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReleaseValSource {
    Const(u64),
    Reg { reg: u8, width: Width },
    StackSlot { disp: u32, width: Width },
    /// Address of a stack-local buffer `rsp.wrapping_add(disp as u64)` (no memory load).
    StackAddr { disp: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReleaseWhat {
    Reg { reg: u8, width: Width },
    MemSlice { ptr_src: ReleaseValSource, len_src: ReleaseValSource, max_len: u64 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReleasePointSpec {
    pub id: ReleaseId,
    pub rip: u64,
    pub what: ReleaseWhat,
}

pub struct ReleasedValue {
    pub id: ReleaseId,
    pub rip: u64,
    pub bytes: Seq<u8>,
}

pub struct ConcreteExecTrace {
    pub final_state: SpecConcreteState,
    pub obs: Seq<SpecObs>,
    pub released: Seq<ReleasedValue>,
}
```

At each step of `spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, steps)`, after applying `ext.dma_writes` on `s.mem_dma`, every `rp` in `rps` with `rp.rip == s_dma.rip` extracts its exact concrete `ReleasedValue` from `s_dma` (failing closed to `None` if a `MemSlice` release has `len > max_len`, overflows, or reads outside `s_dma.mem_readable`; e.g., `max_len: 16384` for `RP-2s`) before fetching and stepping the instruction at `s_dma.rip`. In **M1** and **M2**, `rps == Seq::empty()`.

---

### 6.2 Frozen Theorem M1 (All-Public-Inputs Constant-Time Non-Interference Across All 92 Inductive Certificates)

```rust
pub proof fn lemma_m1_cert_noninterference_all_public_inputs(
    bundle: CertBundle<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    sentinel_rip: u64,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_m1_bundle_valid(bundle, code, code_base, rdata, rdata_base, sentinel_rip),
        env.vars.len() >= (bundle.funcs@[0].num_func_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(bundle.funcs@[0].func_nodes@, bundle.funcs@[0].preconditions@, env),
        rel_matches(spec_func_entry_rel(bundle.funcs@[0], env), param_env1, s1),
        rel_matches(spec_func_entry_rel(bundle.funcs@[0], env), param_env2, s2),
        spec_func_region_invs_hold(bundle.funcs@[0], env, s1),
        spec_func_region_invs_hold(bundle.funcs@[0], env, s2),
    ensures
        spec_run_until_sentinel(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s1, fuel).is_some(),
        spec_run_until_sentinel(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s2, fuel).is_some(),
        ({
            let tr1 = spec_run_until_sentinel(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s1, fuel).unwrap();
            let tr2 = spec_run_until_sentinel(code, code_base, Seq::empty(), ext_tape, sentinel_rip, s2, fuel).unwrap();
            tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
                && (tr1.final_state.rip == sentinel_rip ==> exists|exit_env: PubEnv|
                    spec_env_agrees_func_prefix(bundle.funcs@[0].num_func_vars as nat, exit_env, env)
                    && #[trigger] rel_matches(spec_func_exit_rel(bundle.funcs@[0], exit_env), param_env1, tr1.final_state)
                    && rel_matches(spec_func_exit_rel(bundle.funcs@[0], exit_env), param_env2, tr2.final_state)
                    && spec_func_region_invs_hold(bundle.funcs@[0], exit_env, tr1.final_state)
                    && spec_func_region_invs_hold(bundle.funcs@[0], exit_env, tr2.final_state))
        });
```

---

### 6.3 Frozen Theorem M2 (Steady-State Memory Safety, Instruction-Boundary CFI, Call-Graph Acyclicity, and 512 KiB Stack Bound)

```rust
pub proof fn lemma_m2_steady_state_safety_and_cfi(
    bundle: CertBundle<'_>,
    layout: SteadyStateLayout,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    ext_tape: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_m2_bundle_valid(bundle, layout, code, code_base, rdata, rdata_base),
        spec_h_boot_1(layout, rdata_base, rdata, s0),
    ensures
        // (1) Execution never faults, and every load and store stays in a permitted region:
        spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s0, fuel).is_some(),
        ({
            let tr = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s0, fuel).unwrap();
            (forall|t: int| 0 <= t < tr.obs.len() ==> (
                (match (#[trigger] tr.obs[t]).mem_read {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s0.mem_readable[(addr + k) as u64]),
                })
                && (match tr.obs[t].mem_write {
                    None => true,
                    Some((addr, len)) =>
                        (addr as int) + (len as int) <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < (len as int) ==> #[trigger] s0.mem_writable[(addr + k) as u64]),
                })
                // (2) Every executed PC and every jump/call/ret/interrupt/iretq target lands on an
                //     instruction boundary listed in the certificate, with zero indirect branches:
                && spec_cert_listed_inst_boundary(bundle, code, code_base, tr.obs[t].rip)
                && spec_cert_listed_inst_boundary(bundle, code, code_base, tr.obs[t].next_rip)
                && !spec_inst_is_indirect_branch(code, code_base, tr.obs[t].rip)
            ))
            // (3) The static call graph has no cycles:
            && spec_call_graph_acyclic(bundle)
            // (4) The stack pointer, counting hardware interrupt frames and `uws_irq_eoi_isr` stack use,
            //     never goes below `stack_top - 512 KiB + 64`:
            && spec_read_reg_concrete(tr.final_state.regs, 4u8, Width::W64, true)
                >= sub(layout.stack_top, 512u64 * 1024u64) + 64u64
            && spec_read_reg_concrete(tr.final_state.regs, 4u8, Width::W64, true) <= layout.stack_top
        });
```

*(Note: Because `fuel: nat` is universally quantified over all `nat`, the stack-pointer bound on `tr.final_state` holds at **every** reachable step `0, 1, ..., fuel` of every steady-state execution, including steps during `hlt` interrupt-frame delivery and inside `uws_irq_eoi_isr`.)*

#### M2 Exact Scope, `H-BOOT-1` Post-Boot Assumption, and CLI/Negative-Test Gate

- **Exact Scope (Boot Code Out of Scope; Fault/Panic Scrubbing & Post-EBS Trampoline Verified):** Milestone M2 covers post-boot steady-state execution rooted at `run_network` (`bundle.funcs[0]`, diverging with no `Ret`/`Iretq`), every function transitively reachable from `run_network`, and the maskable-IRQ handler `uws_irq_eoi_isr` (`bundle.irq_cert_idx`) on the linked `a-baseline` (`-C jump-tables=no`, `core::fmt`-free `Serial`) PE32+ `BOOTX64.EFI` binary. In addition, `verify-safety` machine-code verifies: `scrub_live_secrets()` (CT + `5,358,672 B` zeroed-memory postcondition across `LIVE_NET.isn_secret`, `LIVE_NET.tls`, `LIVE_TLS_CFG`, and `BUDDY_TX_SEC`, covering `18/19` writable `BufferRw` `M3_SECRET_FIELDS` = `2,151,248 B`; `BUDDY_RX_SEC` is read-only `StackArgRo` `8,192 B` and `RAW_ORIGIN_VERIFY_TOKEN` is `.rdata` `SecretRo` `64 B`), `uws_cpu_exception_handler` (`51` funcs, `216 / 16,384 B` on the 16 KiB `IST1` `DF_STACK`, `0` indirect branches), `panic_claim_and_scrub` (`IF=false` & `IF=true`, `96 B`, `0` indirect branches), `post_ebs_stage_handoff` (`144 B`, `0` indirect branches), and the `global_asm!` trampolines `uws_post_ebs_enter_run_network` (linked onto the full merged `run_network` M2 `CertBundle`, `6,244` combined funcs), Core 0's `uws_enter_serve_loop` and APs' `uws_ap_enter_serve_loop` (each linked onto the merged `serve_loop` bundle, `3,826` combined funcs), all with `IF=true & DF=true` entry verified (`run_network`: `542` unique funcs / `6,243` certified instances, `128,042` blocks, `1,045,206` insts, max stack `160,736 / 524,288 B`, headroom `363,552 B / 355.0 KiB`). **Earlier pre-handoff boot code** (`efi_main`, UEFI `ExitBootServices`, `kernel_post_ebs`, GDT/TSS/IDT setup, `mmu::init_kernel_page_tables` register activation, `DOIT`/`SPEC_CTRL` MSR configuration, boot self-tests, `arch::init_timer_interrupt`, and `VirtioNet::init`) remains out of scope of binary proofs and is trusted under narrowed `H-BOOT-1`.
- **Stated Post-Boot Assumption (`H-BOOT-1` / `spec_h_boot_1`):** Prior to `run_network` entry, `H-BOOT-1` assumes that:
  1. UEFI `ExitBootServices` has completed and the unikernel runs single-core at CPL 0 with `RFLAGS.DF == false` and `RFLAGS.IF == false`;
  2. Kernel-owned `W^X` page tables (`NXE`, `WP`, `SMEP`, `SMAP`), GDT (`KERNEL_CS = 0x08`, `KERNEL_SS = 0x10`), 64-bit TSS (`IST1` = `#DF` stack), and IDT (with legacy PIC vectors `0x20..=0x2f` bound to `uws_irq_eoi_isr` as `0x8e` interrupt gates) are installed, and `.rdata` matches the linked PE32+ image (`spec_pub_mem_matches_rdata`);
  3. The dedicated 512 KiB kernel stack `[stack_top - 512 KiB, stack_top)` (`stack_top = KERNEL_STACK + 4096 + 512 KiB` derived from `build/uws-kernel.map` via `SteadyStatePlacement::from_kernel_map`, backed by an unmapped 4 KiB guard page) is mapped readable/writable and non-sink, and all permitted steady-state regions (the 10 logical static `.data`/`.bss` globals — 12 region spans with `LIVE_NET` split into `.tls`/`.tcp`/`.meta`, including DMA-shared `RX_QUEUE_MEM`/`TX_QUEUE_MEM`/`BUFFERS.rx` marked `is_dma = true` with zero invariants — the 4 KiB Modern Virtio 1.0 MMIO notify BAR (`MMIO_NOTIFY_LEN = 4096`), `nic: &mut VirtioNet`, and `content: &Content<'static>`) are mapped, pairwise-disjoint, and satisfy initial `RegionValInv` bounds;
  4. Non-maskable interrupts (`NMI`), System Management Interrupts (`SMI`), asynchronous hardware machine-check exceptions (`#MC`), and a second pending PIC interrupt firing between `IRETQ` and `CLI` are explicitly assumed absent during steady-state execution (see [`docs/hardware-contract.md` §4.1](hardware-contract.md#41-stated-post-boot-assumption-h-boot-1--m2-steady-state-scope)).
- **Summary of Proven Guarantees:** Whenever `uws_x86_ct::symbolic::theorems::safety_cfi::check_m2_bundle` accepts a bundle, `lemma_m2_steady_state_safety_and_cfi` establishes (with zero `assume`/`admit`/`external_body`) across every adversarial `ext_tape` (arbitrary Virtio DMA writes, port I/O, RNG outcomes, and maskable IRQ delivery at `hlt`) and every finite step count `fuel`:
  1. **Permitted-region memory safety:** zero faults, and every load/store byte lies within `s0.mem_readable` / `s0.mem_writable` with no 64-bit wraparound. Because `spec_h_boot_1` uses permission-superset framing (`rel_matches_perm_superset`), the real guarantee that accesses stay inside `layout ∪ stack` comes from instantiating `s0.mem_*` to the layout's exact permission maps (`lemma_layout_perm_superset_substate`);
  2. **CFI & zero indirect branches:** every executed `rip` and every branch/call/ret/interrupt/`iretq` target `next_rip` starts a verified basic block instruction boundary in the certified function graph (`spec_cert_listed_inst_boundary`), with **0 indirect `JMP`/`CALL`** (`!spec_inst_is_indirect_branch`) and `IF == 0` machine-checked outside `sti; hlt; cli`;
  3. **Acyclic call graph:** every static `Call` and `Hlt` IRQ edge strictly increases function index (`spec_call_graph_acyclic` → `lemma_call_graph_acyclic_no_cycle`, excluding recursion);
  4. **512 KiB stack bound counting interrupt frames:** `RSP` stays in `[stack_top - 512 KiB + 64, stack_top]` at every step (non-ISR functions stay in `[stack_top - 512 KiB + 128, stack_top]`, reserving headroom for 16-byte interrupt alignment `<= 8` B + `40`-byte hardware frame + `8`-byte `uws_irq_eoi_isr` scratch `<= 56` B).
- **CLI & Negative-Test Coverage:** `cargo xtask verify-safety` (alias `verify-m2`; also run by `cargo xtask verify` / `cargo xtask ci`) runs the whole-image Milestone M2 verifier: Verus SMT check of `crates/x86-ct` when installed, release `a-baseline` build of `BOOTX64.EFI`, `verify_isr_standalone`, and the 4-layer compositional contract synthesizer (`verify_safety_compositional_on_pe`), which certifies `run_network` and every transitively reachable L0/L1/L2 boundary module independently, merges them with `uws_irq_eoi_isr` into a single `CertBundle`, and validates the merged bundle through frozen `uws_x86_ct::symbolic::theorems::safety_cfi::check_m2_bundle`. Fail-closed negative tests in `crates/ct-contracts/tests/safety_negative.rs`, `crates/ct-contracts/tests/boundaries.rs`, and `crates/x86-ct/src/tests/safety_cfi.rs` verify that `check_m2_bundle` and M2 synthesis reject a 1-byte out-of-bounds store (both constant and symbolic offsets), a jump into the middle of an instruction (including into an embedded `ff e0` indirect-jump gadget), indirect branches, call-graph cycles, contract mismatches, and stack-floor violations.

---

### 6.4 Frozen Theorem M3 (Steady-State Whole-Image Secrecy Modulo RP-1..RP-8)

> *Informal statement:* For any two executions of `serve_loop` starting from `H-BOOT-1` that agree on public inputs and on every value released at `RP-1` to `RP-8` (`RP-9`/`RP-10` govern `boot_phase` policy), the observation traces are identical (covering program counter, memory addresses, operands of variable-time instructions, port I/O including `COM1`, and bytes written to sink regions `BUFFERS.tx`, `TX_QUEUE_MEM`, and `MMIO_NOTIFY`).

```rust
// Frozen post-boot paired initial-state invariant (`H-BOOT-1` for `(s1, s2)` sharing public inputs;
// `crates/x86-ct/src/symbolic/bundle.rs`):
pub open spec fn spec_h_boot_1_m3_pair(
    layout: SteadyStateLayout,
    rdata_base: u64,
    rdata: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
) -> bool {
    layout.stack_top >= 512u64 * 1024u64
        && (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1
        && s1.rip == layout.run_network_rip
        && s2.rip == layout.run_network_rip
        && s1.irq_handler_rip == layout.isr_entry_rip
        && s2.irq_handler_rip == layout.isr_entry_rip
        && !s1.flags.df
        && !s2.flags.df
        && (forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s1.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && s1.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && !s1.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64])
        && (forall|k: int| 0 <= k < 512 * 1024 ==>
            #[trigger] s2.mem_readable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && s2.mem_writable[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64]
            && !s2.mem_sink[(sub(layout.stack_top, (512u64 * 1024u64) as u64) + k) as u64])
        && (exists|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>|
            #![trigger
                rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env1, s1),
                rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env2, s2)
            ]
            env.vars.len() >= (layout.num_func_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(layout.func_nodes, layout.preconditions, env)
            && spec_regions_env_valid(layout.func_nodes, layout.regions, rdata_base, rdata, env)
            && rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env1, s1)
            && rel_matches_perm_superset(spec_layout_entry_rel(layout, env), param_env2, s2)
            && spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s1)
            && spec_region_invs_hold(layout.func_nodes, layout.regions, layout.region_invs, env, s2))
}

// Frozen M3 top-level theorem (`crates/x86-ct/src/symbolic/theorems/secrecy.rs`):
pub proof fn lemma_m3_steady_state_secrecy_modulo_releases(
    bundle: CertBundle<'_>,
    layout: SteadyStateLayout,
    rps: Seq<ReleasePointSpec>,
    code: Seq<u8>,
    code_base: u64,
    rdata: Seq<u8>,
    rdata_base: u64,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    fuel: nat,
)
    requires
        spec_m3_bundle_valid(bundle, layout, rps, code, code_base, rdata, rdata_base),
        spec_h_boot_1_m3_pair(layout, rdata_base, rdata, s1, s2),
    ensures
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).is_some(),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).is_some(),
        ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, fuel).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, fuel).unwrap();
            tr1.released == tr2.released ==> (
                tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
            )
        });
```

*(Non-vacuity witness: `lemma_h_boot_1_m3_pair_non_vacuous` in `crates/x86-ct/src/symbolic/theorems/secrecy.rs` constructs a concrete disjoint `SteadyStateLayout` and two states `s1`, `s2` satisfying `spec_h_boot_1_m3_pair` that differ in a readable `SecByte::Secret` byte.)*

**Verification status:** Whole-image Milestone M3 verification (rooted at `serve_loop` after `boot_phase` completes DHCP/ARP and Secret Manager `UWSTLS02` provisioning) passes on `BOOTX64.EFI` at link-time `ImageBase = 0x140000000` via `cargo xtask verify-secrecy` (alias `verify-m3`) and is enforced in `cargo xtask verify` and `cargo xtask ci` (4,506 certified function instances / 391 unique functions, 122,191 blocks, 987,608 instructions, 27 release sites across `RP-1..RP-8` with `RP-4` cached `x25519_basepoint` at `set_x25519_priv_and_cache_pub`, strict RFC 6979 §3.2 ECDSA P-384 `RP-5` untouched, and machine-checked `max_len: 16384` cap on `RP-2s`, 20 static secret fields totaling 2,159,504 B, 8 sinks including `BUFFERS.tx` + `TX_QUEUE_MEM` + `MMIO_NOTIFY` + `MMIO_LAPIC` + `CORE0_CTRL_WRITE` + `BUDDY_TX_PUB` + `BUDDY_TX_CT` + `SG_TX_HDRS`, 0 indirect branches, cross-block `.reloc` non-overlap gate, `< 1 GiB` rebased M2/M3 root-address tests, and fail-closed negative tests). M3 relies on M2 (`check_m2_bundle`) for CFI & stack bounds (M3's symbolic policy disables redundant CFI/stack checks), and bridges `boot_phase` -> `serve_loop` under `H-HANDOFF-1` (`boot_phase` is M2-verified and M1-verified at leaf CT codecs; it serves inbound `:443` during boot sync, so `boot_phase` explicitly scrubs inbound TLS slots and rotates STEK before entering `serve_loop`; `verify_boot_to_serve_handoff` audits every touched global and `check_boot_to_serve_layout_compatibility` proves layout compatibility under `spec_post_boot_handoff_pair`, not whole-function M3-checked). Under `H-BUDDY-1`, `BUDDY_RX_SEC` exposes sibling core `c ^ 1`'s active keys read-only within a 2-core pod while all other pods remain hardware-isolated by `theorem_smp_buddy_pod_isolation`. Operators wishing to eliminate long-term key visibility on network-facing cores can build with optional **`--features pod-vault` (`--pod-vault`)**: `CR3[2p]` (Frontend Core) unmaps `LIVE_TLS_CFG + 0x2000` (`LongTermKeyVault`) while `CR3[2p + 1]` (Vault Core) unmaps NIC MMIO, `LIVE_NET`, and all DMA rings (checked at boot by `verify_pod_vault_isolated_exec` / `theorem_smp_pod_vault_isolation`), all 4 steady-state vault touchpoints (ephemeral rotation, epoch STEK sync, `REQ_KIND_TLS13_HS` + `X-Origin-Verify`, and `REQ_KIND_SEAL_NST = 3` for `ClientFinished` + `NewSessionTicket`) execute solely on Vault Core `2p + 1`, `scrub_live_secrets()` dispatches by `POD_VAULT_SCRUB_ROLE` so cross-core `#NMI` scrubs both halves without `#PF`, and `cargo xtask verify-safety --pod-vault` + `cargo xtask verify-secrecy --pod-vault` machine-verify **dual M2 & M3 roots** with `0` indirect branches:
- **Root A (`frontend_serve_loop`, `LIVE_TLS_CFG` unmapped)**: M2 (`277` unique funcs / `3,010` instances, `56,329` blocks, `407,509` insts, `434.1 KiB` stack headroom) + M3 (`277` unique funcs / `4,855` instances, `128,832` blocks, `901,748` insts, `27` release sites);
- **Root B (`pod_vault_worker_loop`, NIC/MMIO/`LIVE_NET` unmapped)**: M2 (`184` unique funcs / `843` instances, `16,276` blocks, `219,319` insts, `459.8 KiB` stack headroom) + M3 (`184` unique funcs / `970` instances, `18,983` blocks, `261,549` insts, `27` release sites).

### 6.5 Milestone M1 — Inductive Certificate Entry Points (`[M1-01]..[M1-92]`)

Every entry point below (**92 all-public-inputs inductive binary certificates**, paired with **99 concrete single-trace harnesses** (incl. `caps=0x0f, pt_len=135` SIMD AEAD traces), run `cargo xtask verify-ct` for the live VMA table and live `[M1-NN]` ordering; fixed-size key/vault zeroizers `<= 2048 B` have machine-checked binary zeroed-memory postconditions, while the 3 large ML-KEM scratch zeroizers `MlKemScratch`/`PkeScratch`/`SamplerScratch` `> 2048 B` have Verus source-level zeroization proofs + M1 binary CT proofs) is certified on the linked PE32+ `BOOTX64.EFI` (`a-baseline`) by `crates/ct-contracts` against `uws_x86_ct::symbolic::theorems::leaf_ct::check_m1_cert_bundle` (backing `lemma_m1_cert_noninterference_all_public_inputs`), enforced by the root-spec comparison gate, `.rdata` `RAW_ORIGIN_VERIFY_TOKEN` `SecretRo` isolation, and PE32+ `.reloc` non-overlap gate. All entries assume pairwise-disjoint valid input/output regions, a 64 KiB caller stack frame with public return-address slot (`RegionKind::StackRetAddr`), and `RAW_ORIGIN_VERIFY_TOKEN` in `.rdata` marked `SecretRo`. Additional entry-specific public preconditions are listed below (`—` means no scalar preconditions beyond region validity/disjointness):

| # | Entry Point | Public Inputs & Preconditions | Secret Inputs |
|---:|---|---|---|
| 1–2 | `p256::u256_add_mod`, `u256_sub_mod` | Disjoint 32 B buffers (`out`, `a`, `b`, `m`) | All buffer bytes |
| 3–6 | `p256::{p256_fp_mont_mul64, p256_fn_mont_mul64, p256_fp_mul_mod, p256_fn_mul_mod}` | Disjoint 32 B buffers (`out`, `a`, `b`) | All buffer bytes |
| 7 | `p256::u256_reduce_once` | Disjoint 32 B buffers (`out`, `a`, `m`) | All buffer bytes |
| 8 | `p256::u256_cmov` | Disjoint 32 B buffers (`out`, `a`, `b`) | `choice` (`r9`) and all buffer bytes |
| 9 | `p256::u64x4_is_zero_ct` | 32 B input buffer | All buffer bytes |
| 10 | `p256::u64x4_eq_ct` | Disjoint 32 B buffers (`a`, `b`) | All buffer bytes |
| 11 | `p256::point64_cmov` | Disjoint 96 B point buffers (`out`, `a`, `b`) | `choice` (`r9`) and all buffer bytes |
| 12 | `p256::select_base_precomp_ct` | `window_idx <= 63` (`rdx`), 64 B `out` | `digit` (`r8`) and `.rdata` table lookup result |
| 13 | `p256::select_window_point64_ct` | Disjoint 96 B `out`, 1,536 B table | `digit` (`r8`) and all table bytes |
| 14–15 | `aead::{ct_eq_16, ct_eq_32}` | Disjoint 16 B / 32 B buffers (`a`, `b`) | All buffer bytes |
| 16 | `aead::ct_is_zero_32` | 32 B input buffer | All buffer bytes |
| 17 | `sha256::compress_block` | 32 B state, `block.len >= 64` | State and block bytes |
| 18 | `aead::aes_sbox_ct` | — (`u8` register input) | Input byte (`rcx`) |
| 19 | `aead::aes128_expand_key` | Disjoint 176 B `rk`, 16 B `key` | Key bytes |
| 20 | `aead::aes128_encrypt_block` | Disjoint 16 B `out`, 176 B `rk`, 16 B `pt` | Round keys and plaintext |
| 21 | `aead::ghash_mul` | — (`u128` register inputs) | `x`, `h` |
| 22 | `aead::chacha20_block` | Disjoint 64 B `out`, 32 B `key`, 12 B `nonce` | Key, counter, nonce |
| 23 | `aead::poly1305_blocks` | 40 B `acc`, 40 B `r`, arbitrary valid slice `data: &[u8]` (`data.len >= 0`) | State and data bytes |
| 24 | `aead::poly1305_finalize` | Disjoint 16 B `out`, 40 B `acc` | State bytes |
| 25–27 | `x25519::{fe_mul, fe_sq, fe_mul121665}` | Disjoint 40 B field-element buffers | All limb bytes |
| 28 | `x25519::fe_cswap` | Disjoint 40 B `f`, `g` | `swap` (`r8`) and limb bytes |
| 29–30 | `x25519::{fe_invert, fe_to_bytes}` | Disjoint 40 B / 32 B buffers | All limb bytes |
| 31–32 | `x25519::{x25519, x25519_basepoint}` | Disjoint 32 B `out`, `scalar`, (`u`) | Scalar and point bytes |
| 33 | `uws_tls::derive_traffic_keys` | Arbitrary `cipher_suite: u16` (`0..=65535`), disjoint 46 B `out`, 32 B `secret` | Secret bytes |
| 34 | `uws_tls::encrypt_tls13_record` | Arbitrary `suite: u16`, `1 <= pt_len <= 16384`, `out_len >= pt_len + 22`, disjoint 46 B keys, `pt`, `out` | Keys, seq, content type, plaintext |
| 35 | `p256::p256_fp_inv_mont64` | Disjoint 32 B `out`, `a` | Input bytes |
| 36 | `p256::p256_fn_pow_mod` | Disjoint 32 B `out`, `base`, public `exp: &[u32; 8]` (`PublicRo`, all $2^{256}$ values) | `base` bytes |
| 37–39 | `p256::{point_double_mont64, point_add_mont64, point_add_mixed_mont64}` | Disjoint 96 B / 32 B point buffers | All point coordinates |
| 40–41 | `p256::{point_base_scalar_mul_affine, point_scalar_mul_affine}` | Disjoint 64 B `out`, 32 B `scalar`, (96 B point) | Scalar and point bytes |
| 42 | `uws_http::verify_origin_token_64_ct` | Disjoint 64 B `provided`, `expected` | Both 64 B token buffers |
| 43 | `uws_tls::TrafficKeys::zeroize` | 46 B `TrafficKeys` (+ verified postcondition: all 46 bytes equal `Const(0)` at every exit) | Initial key bytes |
| 44–45 | `uws_tls::{Tls13ResumableSessionKeys, ClientHandshakeKeys}::zeroize` | Struct buffers | Initial key bytes |
| 46–47 | `uws_tls::{seal_resumption_ticket, open_resumption_ticket}` | Disjoint ticket/key/secret buffers (`70 B`, `32 B`, `12 B`) | Ticket key, secret, nonce |
| 48 | `uws_tls::verify_psk_binder_ct` | Disjoint 32 B `psk`, `trunc_hash`, `offered_binder` | All 3 buffers |
| 49 | `uws_gcp_codecs::http_deframe_ct` | `1 <= resp.len <= 16384`, `is_head_req <= 1`, disjoint `sret` and `resp` (`SecretRo`) | `secret_len` (`r9`) and all `resp` bytes |
| 50 | `uws_gcp_codecs::json_extract_string_field_ct` | `1 <= json.len <= 16384`, `2 <= key.len <= 15` (`PublicRo`), `out.len >= 1`, `work.len >= json.len`, `shift.len >= json.len` (`<= 2^{62}`) | `secret_len` (`r8`) and all `json` bytes |
| 51 | `uws_gcp_codecs::base64_decode_strict_ct` | `src.len == 10240` (`SecretRo`), `out.len >= 7680` | `secret_len` (`rdx`) and all `src` bytes |
| 52–53 | `hmac_sha384::{hmac_sha384, zeroize_u64x8}` | `key.len == 48`, `1 <= msg.len <= 255` (`hmac_sha384`); 64 B state (`zeroize_u64x8`) | Key, message, and state bytes |
| 54–57 | `p384::{p384_fp_mont_mul64, p384_fn_mont_mul64, p384_fn_mul_mod, p384_fp_inv_mont64}` | Disjoint 48 B field-element buffers | All buffer bytes |
| 58 | `p384::p384_fn_pow_mod` | Disjoint 48 B `out`, `base`, public `exp: &[u64; 6]` (`PublicRo`, all $2^{384}$ values) | `base` bytes |
| 59–61 | `p384::{p384_point_double_mont64, p384_point_add_mixed_mont64, p384_point_base_scalar_mul_affine}` | Disjoint 144 B / 104 B / 48 B point & scalar buffers | Point coordinates, `q_is_inf`, scalar |
| 62–66 | `p384::{encode_der_integer_48_ct, p384_keygen_from_seed, p384_public_key_uncompressed, p384_ecdsa_sign_raw, p384_ecdsa_sign_der}` | Disjoint 48 B / 64 B / 96 B / 97 B / 104 B input/output buffers | Seed, private scalar, digest, signature encoding |
| 67–70 | `p384::{zeroize_u384x64, zeroize_p384_point64, zeroize_u8_48, zeroize_u8_145}` | 48 B / 144 B / 48 B / 145 B buffers | Initial secret bytes |
| 71 | `uws_gcp_codecs::parse_tls_secret_bundle_v2` | Arbitrary `buf.len`, **RP-9** public header bytes `[0..8]` (magic), `[104..112]` (`not_after`), `[112..114]` (`cert_chain_len`) | Private key scalars `[8..104]` and payload bytes |
| 72–75 | `mlkem::{pke::phase2_release_rho, ntt::multiply_ntts_acc, sample::sample_poly_cbd2, ct_neq_1088}` | Disjoint 32 B / 64 B / 128 B / 512 B / 1,088 B FIPS 203 ML-KEM-768 buffers | Seed, polynomial, sample, ciphertext bytes |
| 76–83 | `mlkem::field::{poly_add, poly_sub, poly_compress_{1,4,10}, poly_decompress_{1,4,10}}` | Disjoint 512 B polynomial buffers | All polynomial coefficient bytes |
| 84–86 | `mlkem::{MlKemScratch, PkeScratch, SamplerScratch}::zeroize` | Scratch struct buffers | Initial secret bytes |
| 87–88 | `keccak::{keccak_f1600, zeroize_keccak_state}` | 200 B FIPS 202 Keccak-f[1600] state buffer | State bytes |
| 89–90 | `drbg::FastKeyErasureDrbg::{reseed, draw_32}` | `FastKeyErasureDrbg` state buffer with public counter/remaining fields, 32 B `SecretRo` entropy (`reseed`), 8 B public tag + 32 B `out` (`draw_32`) | DRBG key, entropy, and output bytes |
| 91 | `simd_aead::uws_aes128_ctr_ghash_stitched_aesni` (S3.3 4× stitched single-pass AES-128-GCM) | All public `bulk_len ≤ 16384` (in/out regions sized `bulk_len & !63`), disjoint 176 B round keys, 12 B nonce, 16 B `H`, 16 B GHASH state `Y`, plaintext, and ciphertext buffers | Round keys, nonce, `H`, `Y`, and plaintext bytes |
| 92 | `simd_aead::uws_poly1305_blocks_avx2` (S3.4 4-way AVX2 Poly1305) | All public `data_len`, disjoint 40 B accumulator, 288 B `r^1..r^4` schedule, and data buffers | Accumulator, `r` schedule, and data bytes |

