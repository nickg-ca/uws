# `uws-db`: Verified Zero-Heap Multi-Core Unikernel Database & Dynamic Application Server Architecture

**Status:** Complete Technical Architecture & Formal-Verification Plan (Baseline: `5857dde`, Stages 1–3 + [`docs/arm64-design.md`](arm64-design.md) complete)
**Target Binaries:** `x86_64-unknown-uefi` (`EFI/BOOT/BOOTX64.EFI`, PE32+ `0x8664`) & `aarch64-unknown-uefi` (`EFI/BOOT/BOOTAA64.EFI`, PE32+ `0xAA64`), UEFI Secure Boot Authenticode
**Target Cloud & Local Platforms:**
- **Tier 0 (`$0`-Idle / Micro Dynamic Web + DB):** GCE `e2-micro` (`2` shared x86 vCPUs, `1 GiB` RAM, `pd-balanced`/`pd-ssd` via fixed-CDB `virtio-scsi` + encrypted GCS WAL/snapshot archival) & local QEMU (`-device nvme` / `-device virtio-blk-pci`)
- **Tier 1 (Dedicated Multi-Core Cloud Origin + ACID DB):** GCE `t2a-standard-2/4` (Ampere Altra), `c4a-standard-2/4` (Google Axion Armv9 + `FEAT_DIT` + `hyperdisk-balanced` NVMe), & `n2-standard-2/4` / `c3-standard-4` (`--features pod-vault` hardware-MMU KEK/DEK privilege separation)
- **Tier 2 (High-Throughput Shared-Nothing Cluster-in-a-Box & Spot-Safe Stateful Origin):** GCE `c3-standard-22-lssd` / `n2-standard-16` (`x86_64`) & `c4a-standard-16-lssd` (`aarch64`) with **Titanium Local SSD PCIe NVMe (`> 600,000` IOPS)** + continuous zero-trust encrypted WAL & CoW snapshot streaming to **Google Cloud Storage (`storage.googleapis.com:443`)**

Companion documents:
- [`AGENTS.md`](../AGENTS.md) — crate trust boundaries, non-obvious invariants, and verification workflow.
- [`docs/design.md`](design.md) — system topology, threat model, and frozen `x86_64` Milestone M1–M3 theorem statements.
- [`docs/hardware-contract.md`](hardware-contract.md) — sequential `SpecObs` leakage model, `H-BOOT-1`, `H-HANDOFF-1`, `H-BUDDY-1`, and `RP-1..RP-10` cryptographic release policy.
- [`docs/arm64-design.md`](arm64-design.md) — `aarch64-unknown-uefi` VMSA page tables, `aarch64.cat` `LDAR`/`STLR` memory model, GICv3 synchronous `WFI`, `gVNIC`, and `sail-arm` verification pipeline.
- [`docs/operations.md`](operations.md) — GCP bootstrap, encrypted OpenTofu state, off-server ACME v2 DNS-01 certificate renewal, watchdog monitoring, and rollback.

---

## 1. Executive Summary, Concrete Demo Target & Crate Reuse Matrix

### 1.1 Why `uws` Stages 1–3 Already Implement ~95% of a Hardware-MMU-Enforced Shared-Nothing Database Runtime

High-performance modern database and stateful storage engines—**ScyllaDB (Seastar)**, **TigerBeetle**, and **VoltDB / H-Store**—all converge on the exact same systems architecture in user space to escape POSIX kernel overhead:
1. **Pinned thread-per-core runloops** with zero OS scheduler preemption, zero mutexes, and explicit cooperative polling;
2. **Pre-allocated static memory slabs** with zero steady-state `malloc`/`free`, deterministic admission control, and zero page-fault stalls;
3. **Kernel-bypass ring-buffer I/O** (`io_uring` / DPDK / user-space NVMe) polling network and storage queues directly from the owning shard core;
4. **Lock-free Single-Producer / Single-Consumer (SPSC) cross-core message meshes** routing requests to the core that owns a key partition;
5. **Hardware-accelerated bulk authenticated encryption** (`AES-NI`/`VAES` + `PCLMULQDQ` on `x86_64`; `AESE`/`AESMC` + `PMULL` on `aarch64`) for TLS 1.3 wire security and at-rest page integrity.

At commit `5857dde` (`609,224` workspace LoC across Rust, `Cargo.toml`, and OpenTofu, backed by `10,000+` mechanized Verus items and post-link M1/M2/M3 binary machine-code proofs), **`uws` has already built and formally verified this entire distributed-systems runtime directly on bare-metal/VM hardware—with one decisive architectural advantage that no Linux user-space engine can enforce**:

> [!IMPORTANT]
> **Hardware-MMU Shared-Nothing Isolation (`CR3[c]` / `TTBR0_EL1[c]`) vs. Process-Shared Threads:**
> In ScyllaDB, TigerBeetle, PostgreSQL, or Redis, every worker thread executes inside a single shared virtual address space (`CR3`). Any pointer bug or bounds flaw on Core 0 can silently overwrite Core 7's B-tree pages, corrupt global WAL buffers, or exfiltrate long-term TLS and KMS keys.
>
> In `uws-db`, **each shard core `c` executes under its own immutable hardware page table `CR3[c]` (`TTBR0_EL1[c]`)** while mapping its private shard B-tree, buffer pool, WAL staging ring, and NVMe `SQ[c]`/`CQ[c]` queues at the **exact same fixed virtual addresses** (`0x2_0000_0000+`):
> - **Cross-shard memory corruption is prevented in silicon** (`theorem_smp_shard_mesh_isolation`): Shard `c`'s physical B-tree and DMA frames are completely unmapped in every peer `CR3[c']` (`c' != c`).
> - **Cross-shard communication has hardware-enforced single-writer discipline**: SPSC channel `mesh_pa[src][dst]` is mapped `RW- | NX` solely in `CR3[src]`, mapped strictly read-only `R-- | NX` (`RegionKind::StackArgRo`) in `CR3[dst]`, and completely unmapped in every `CR3[k]` (`k != src, dst`).
> - **Master cryptographic keys are unmapped from all network and storage cores** (`--features pod-vault`): TLS P-384 signing keys, session-ticket seeds, client auth root keys, and the database Master Key-Encryption Key (`db_master_kek`) reside exclusively in Vault Core `CR3[v]`, which has **zero** NIC or NVMe/Virtio storage MMIO/DMA rings mapped.
> - **Post-link M2 & M3 binary verification remains `O(1)` in core count `N`**: Because every shard core executes identical `.text` machine code against identical virtual addresses, `uws-x86-ct` and `uws-arm64-ct` certify a 64-core database server in the exact same time as a 2-core VM.

```mermaid
flowchart TB
  subgraph ClientNet["Dual-Stack Internet / Edge Proxy (:443 TLS 1.3 X25519MLKEM768 + P-384)"]
    CLI["Browser SPA + HTTPS JSON-RPC / Binary RPC Clients"]
  end

  subgraph Unikernel["uws-db Unikernel (BOOTX64.EFI / BOOTAA64.EFI, no_std, Zero Heap)"]
    subgraph ShardCores["Hardware-Isolated Shard + Frontend Cores c in 0..N (Distinct CR3[c], Same VMA)"]
      NET["uws-net + uws-tls + uws-http: Static .rdata UWSC + /db/v1/* Multiplexer"]
      WIRE["crates/db-wire: CT Bearer/HMAC Auth & Redaction (RP-DB-2) + Typed RPC Codec"]
      TXN["crates/db-txn: O(1) Single-Shard Fast Path + Calvin Deterministic Multi-Shard VM"]
      MESH["N-Core RW- -> R-- SPSC Mesh (0x1_7000_0000..0x1_7180_0000, Zero Locks)"]
      BTREE["crates/db-btree: 16 KiB CoW Merkle B+Tree + HotPlaintextWindow + CiphertextPool"]
      WAL["crates/db-wal: Ping-Pong Superblocks + Stitched AES-128-GCM Group-Commit WAL (RP-DB-1)"]
      STGIO["crates/storage-io: Per-Core NVMe SQ[c]/CQ[c] + FUA/Flush + virtio-blk/scsi"]
    end

    subgraph VaultCore["Optional Dedicated Vault Core CR3[v] (--features pod-vault, Zero NIC/Disk DMA)"]
      VAULT["DbMasterKeyVault: P-384 cert_priv + STEK + auth_hmac_root_key + db_master_kek -> Per-Shard DEK"]
    end

    GCS["Outbound TLS 1.3 Archiver (crates/gcp-codecs -> storage.googleapis.com:443)"]
  end

  subgraph StorageHW["Untrusted Ciphertext Storage & Cloud Persistence Sinks (is_sink = true)"]
    NVME["PCIe NVMe (Hyperdisk / Titanium Local SSD / PD) or Virtio-Blk/Scsi"]
    BUCKET[("GCS Encrypted WAL & CoW Snapshot Bucket")]
  end

  CLI -->|"TCP :443"| NET
  NET --> WIRE
  WIRE --> TXN
  TXN <-->|"LDAR / STLR"| MESH
  TXN --> BTREE
  TXN --> WAL
  BTREE --> WAL
  WAL -->|"Ciphertext Only"| STGIO
  STGIO -->|"PRP1/PRP2 DMA"| NVME
  WAL -.->|"Zero-Trust Ciphertext Ship"| GCS
  GCS -->|"TLS 1.3 PUT"| BUCKET
  TXN <-->|"SPSC KEK-to-DEK & TLS13 HS"| VAULT
```

---

### 1.2 Flagship Application Target: Hybrid Static Web + Transactional Relational-KV & Double-Entry Ledger Engine

Because `uws` already serves static `.rdata` assets (`UWSC` HTML/CSS/JS/Wasm via [`crates/content-format`](../crates/content-format) and [`crates/http`](../crates/http)) at line rate on TCP `:443`, `uws-db` turns a single Secure Boot UEFI image into a **complete full-stack application origin**: `GET`/`HEAD` requests for static paths continue streaming zero-copy pre-compressed `br`/`gzip` assets from `.rdata`, while authenticated requests on `/db/v1/*` (or negotiated via `ALPN "uws-db/1"` binary framing on `:443`) execute strongly serializable ACID transactions against local NVMe storage.

To prevent verification bloat while covering real production workloads, `uws-db` ships two built-in, formally specified schema & operation families over a unified **composite-keyed, typed-tuple Copy-on-Write B+Tree storage engine**:

1. **Dynamic Web-Application Relational-KV Tables (`TableKind::RelationalKv`):**
   - **Schema Model:** Up to `MAX_TABLES = 64` statically declared tables per image. Each row maps a big-endian composite primary key `PrimaryKey` (`1..=128 B`, preserving lexicographic byte order for range scans: `encode_key(tenant_id: u32, table_id: u16, pk_fields...)`) to a typed fixed-header + bounded-varlen tuple `RowValue` (`<= 4,096 B`), with optional synchronous secondary index maintenance inside the same ACID transaction.
   - **Reference Web-App Tables:**
     - `sessions(tenant_id: u32, session_id: [u8; 32]) -> { user_id: u64, role_mask: u32, expires_unix: u64, csrf_secret: Secret<[u8; 32]> }`
     - `comments(tenant_id: u32, post_slug_hash: u64, comment_ulid: u128) -> { author_id: u64, created_unix: u64, status: u8, body_utf8: BoundedBytes<1024> }`
     - `analytics_rollup(tenant_id: u32, route_id: u32, minute_epoch: u32) -> { hits: u64, bytes_sent: u64 }` (atomic `UpsertAdd` aggregation)
   - **Supported Operations:** `Get`, `BatchGet`, `ScanRange { start_key, end_key, limit <= 256, reverse: bool }`, `Put`, `InsertIfAbsent` (`CAS`), `CompareAndSwap { expected_ver: u64 }`, `UpsertAdd`, and `Delete`, composable into multi-statement ACID transactions (`MAX_OPS_PER_TXN = 64`).

2. **TigerBeetle-Style Double-Entry ACID Financial Ledger (`TableKind::DoubleEntryLedger`):**
   - **Fixed `#[repr(C, align(64))]` `128 B` `LedgerAccount` & `128 B` `LedgerTransfer` Records:**
     ```rust
     #[repr(C, align(64))]
     #[derive(Clone, Copy, PartialEq, Eq, Debug)]
     pub struct LedgerAccount {
         pub account_id: u128,        // Hash-partitioned across shards 0..N
         pub tenant_id: u32,
         pub ledger_id: u32,          // Currency / asset partition (must match across debit & credit)
         pub code: u16,               // Chart-of-accounts classification
         pub flags: u16,              // bit 0: DEBITS_MUST_NOT_EXCEED_CREDITS, bit 1: CREDITS_MUST_NOT_EXCEED_DEBITS, bit 2: CLOSED
         pub reserved: u32,
         pub debits_pending: u128,
         pub debits_posted: u128,
         pub credits_pending: u128,
         pub credits_posted: u128,
         pub created_ts_ns: u64,
         pub version_lsn: u64,
     }

     #[repr(C, align(64))]
     #[derive(Clone, Copy, PartialEq, Eq, Debug)]
     pub struct LedgerTransfer {
         pub transfer_id: u128,       // Client-supplied 128-bit idempotency UUID/ULID
         pub debit_account_id: u128,
         pub credit_account_id: u128,
         pub amount: u128,
         pub pending_id: u128,        // For 2-phase pending -> post/void reservations
         pub user_data_128: u128,
         pub tenant_id: u32,
         pub ledger_id: u32,
         pub code: u16,
         pub flags: u16,              // POST | PENDING | POST_PENDING | VOID_PENDING | LINKED
         pub timeout_secs: u32,
         pub committed_ts_ns: u64,
         pub committed_lsn: u64,
     }
     ```
   - **Source-Proved Conservation of Value (`lemma_ledger_batch_conserves_net_balance`):** Every single-shard or multi-shard `CreateTransfers` batch (including `LINKED` all-or-nothing chains across distinct shards) is proved in Verus (`crates/db-txn/src/ledger.rs`) to preserve exact global double-entry conservation $\sum_{a} \text{debits\_posted}(a) == \sum_{a} \text{credits\_posted}(a)$, strict `u128` overflow freedom, idempotency on `transfer_id`, and balance constraints (`DEBITS_MUST_NOT_EXCEED_CREDITS`).

#### Wire & HTTP/1.1 API Example on `:443`

Clients interact over standard HTTP/1.1 keep-alive TLS 1.3 connections (`POST /db/v1/txn` with `Content-Type: application/json` for web browsers/serverless functions, or `Content-Type: application/x-uws-db-v1` zero-copy fixed-layout binary RPC for `> 500k` ops/s backend services):

```http
POST /db/v1/txn HTTP/1.1
Host: db.example.com
Authorization: Bearer <64-byte-ct-verified-and-redacted-api-token>
X-Origin-Verify: <optional-64-byte-proxy-secret>
Content-Type: application/json
Content-Length: 286

{
  "idempotency_key": "019426a0-7f1b-7000-8000-000000000042",
  "isolation": "serializable",
  "ops": [
    {"op": "transfer", "id": "019426a0-7f1b-7000-8000-000000000042", "debit": 1001, "credit": 2048, "ledger": 1, "amount": 5000},
    {"op": "put", "table": "comments", "key": [1, 99, 42], "val": "Order paid!"}
  ]
}
```

#### Target GCE Deployment Tiers

| Tier | GCE Instance & Architecture | vCPUs & Topology | RAM & Static DB Arena Budget | Storage Hardware & Driver | Persistence & Cost Profile |
|---|---|---|---|---|---|
| **Tier 0 (`$0`-Idle / Micro)** | `e2-micro` (`x86_64`) | `2` shared vCPUs (`2` symmetric shards, or `1` shard + `1` buddy crypto helper) | `1 GiB` VM RAM; **`2 × 64 MiB = 128 MiB`** shard arenas (`> 750 MiB` free headroom) | `10–30 GB` `pd-standard` / `pd-balanced` via `VirtioScsiFixed` (`VirtioBlk` on QEMU) | Always Free eligible (`us-central1` `pd-standard` $\le 30\text{ GB}$); async encrypted WAL shipping to GCS Archive/Standard. |
| **Tier 1 (Dedicated Prod)** | `c4a-standard-4` (`aarch64` Axion) / `t2a-standard-4` / `c3-standard-4` (`x86_64`) | `4` dedicated vCPUs (`--features pod-vault`: **`3` Shard+Frontend Cores + `1` Vault Core**) | `16 GiB` VM RAM; **`3 × 4 GiB = 12 GiB`** shard arenas (`4 GiB` OS/DMA/PT headroom) | `NVMe` **`hyperdisk-balanced`** (`c4a`/`c3`) or `pd-ssd` (`t2a`), `25k–100k` IOPS | Hardware `FEAT_DIT` / Intel `DOITM` timing guarantee; `1` `FUA` group-commit per batch + periodic encrypted GCS snapshots. |
| **Tier 2 (Line-Rate / Spot-Safe)** | `c4a-standard-16-lssd` (`aarch64`) / `c3-standard-22-lssd` / `n2-standard-16` (`x86_64`) | `16–22` dedicated vCPUs (`--features pod-vault`: **`15–21` Shard Cores + `1` Vault Core**) | `64–88 GiB` VM RAM; **`15 × 3.5 GiB = 52.5 GiB`** shard arenas (2 MiB hugepage backed) | **Titanium Local SSD PCIe NVMe** (`375 GB–3 TB`, `> 600,000` IOPS, `< 80 µs` p99 `FUA`) | Optional **Spot VM (`60–91%` discount)**: Local SSD delivers sub-`100 µs` commits while continuous encrypted WAL archival + GCE preemption-notice flush to GCS achieves deterministic recovery. |

---

### 1.3 Quantitative Workspace Crate Reuse & New Verified Crate Matrix

Measured directly against commit `5857dde` (`609,224` total workspace LoC), **`95.4%` (`581,200+` LoC) of `uws` is reused directly**, while `uws-db` adds **five `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume`, zero-`external_body` Verus-verified crates** (`~36,500` LoC):

| Crate | Baseline `5857dde` Size | `verus!` Mods | `uws-db` Disposition | Exact Role & Delta in `uws-db` |
|---|---:|---:|---|---|
| [`crates/tls`](../crates/tls) | `89,754` LoC (`57` files) | `51` | **99.5% Reused Unchanged** | Reuses TLS 1.3 `X25519MLKEM768` + P-384 handshake, `HKDF-Expand-Label`, `HMAC-SHA256`, and **S3.3/A3.3 `4×`/`8×` stitched `AES-128-GCM` (`uws_aes128_ctr_ghash_stitched_*`)** directly for at-rest WAL & `16 KiB` B+Tree page authenticated encryption (`> 20 GB/s` per core); extends `LongTermKeyVault` → `DbMasterKeyVault` (+`db_master_kek`, +`auth_hmac_root_key`, `~450` LoC). |
| [`crates/asm-equiv`](../crates/asm-equiv) *(+ `asm-equiv-arm64`)* | `84,444` LoC (`27` files) | `26` | **100% Reused Unchanged** | **0 lines changed.** All `14/14` machine-code-proved crypto kernels (incl. stitched AES-128-GCM and zero-spill 4-way Poly1305) accelerate both wire TLS 1.3 and at-rest database storage with zero new assembly! |
| [`crates/x86-ct`](../crates/x86-ct) *(+ `arm64-ct`)* | `172,790` LoC (`52` files) | `38` | **99% Reused (+ Optional Tier-B Domain Tag)** | Reuses frozen M1, M2, and Tier-A M3 checkers (`RegionDefault::StridedSecretRanges`, `is_dma`, `is_sink`, `ReleaseId` extended with `RpDb1..RpDb3`). Phase D4 optionally adds parameterized `AbsByte::SecretDomain` (`~1,800` LoC) for Tier-B multi-tenant relational proofs. |
| [`crates/ct-dag`](../crates/ct-dag) & [`crates/ct-explorer`](../crates/ct-explorer) | `131,413` LoC (`61` files) | `0` | **99% Reused Unchanged** | Reuses bit-vector/interval/disjointness DAG solver, inductive loop widening, and `cert-cache/` function normalizer across all new `db-*` crates; adds fixed VMA constants in [`pe.rs`](../crates/ct-dag/src/pe.rs). |
| [`crates/ct-contracts`](../crates/ct-contracts) | `35,561` LoC (`19` files) | `0` | **Extended (+`~2,800` LoC)** | Adds `@ct_contract` compositional L1/L2 boundaries for `storage-io`/`db-wal`/`db-btree`/`db-txn`, M1 leaf CT specs `[M1-93]..[M1-106]`, `STORAGE_DMA_TX` sink & `RP-DB-1..3` policies, and `HotPlaintextWindow` + `ShardKeySlot` `#NMI` scrub verification. |
| [`crates/net`](../crates/net) | `31,196` LoC (`21` files) | `11` | **98% Reused (+ DB Async Hook)** | Reuses dual-stack TCP/IPv4/IPv6, SYN cookies, 128-slot `TlsTcpConn` + `ConnMeta` bitmasks, `Buddy{Pub,Sec,Ct}Zone`, and `virtio.rs` split-queue proofs. Adds non-blocking `DbConnState` suspension/wakeup hooks (`WaitWalCommit`, `WaitPageRead`, `WaitRemoteShard`) so slow disk/remote ops never block keep-alive peers (`~750` LoC). |
| [`crates/mmu`](../crates/mmu) *(+ `mmu-aarch64`)* | `13,357` LoC (`6` files) | `5` | **Extended (+`~2,400` LoC)** | Preserves `(I-1)..(I-5)`, Buddy Pods, and `--pod-vault`; adds `MMIO_STORAGE_DB_BASE` (`0x1_6000_8000`), `N`-core `RW- -> R--` SPSC crossbar (`0x1_7000_0000..0x1_7180_0000`, `theorem_smp_shard_mesh_isolation`), and `0x2_0000_0000+` per-shard arena mapping (4 KiB leaves + verified 2 MiB `PTE_PS` hugepage option). |
| [`crates/http`](../crates/http) & [`crates/content-format`](../crates/content-format) | `7,534` LoC (`8` files) | `5` | **97% Reused (+ `POST` Body Framing)** | Static `GET`/`HEAD` `.rdata` `UWSC` serving works unchanged; `crates/http` adds bounded `POST` `Content-Length <= 14,336` (`MAX_HEADER_BYTES = 16,384` total request cap) body slice extraction (`~250` LoC) feeding `crates/db-wire`. |
| [`crates/gcp-codecs`](../crates/gcp-codecs) | `7,376` LoC (`9` files) | `7` | **Extended (+`~900` LoC)** | Reuses constant-time HTTP/JSON/Base64/`UWSTLS02`/Metadata OAuth2 codecs; adds Google Cloud Storage JSON/XML API `POST /upload/storage/v1/b/<bucket>/o?uploadType=media` & `GET` range-restore request/response codecs for encrypted WAL & snapshot archival. |
| [`crates/kernel`](../crates/kernel) | `17,002` LoC (`17` files) | `0` | **Extended (+`~3,200` LoC)** | Adds `src/storage/{nvme,virtio_blk,virtio_scsi}.rs` hardware drivers, `BootFrameAlloc` `> 4 GiB` shard-arena allocator, `serve_loop` storage CQ polling + mesh dispatch, and GCS background checkpoint streamer. |
| **`crates/storage-io`** *(New)* | *New (`~5,500` LoC)* | *`4`* | **New Tier-1 Verified Crate** | `#![no_std]`, `#![forbid(unsafe_code)]`, `0` `assume`/`external_body`: NVMe `SQ`/`CQ` & `PRP1`/`PRP2` builders, bijective `cid <-> (slot, gen)`, LBA shard partitioning, `virtio-blk` & fixed-CDB `virtio-scsi` descriptor plans, and `AbstractDisk` `FUA`/`Flush` crash model. |
| **`crates/db-wal`** *(New)* | *New (`~7,500` LoC)* | *`5`* | **New Tier-1 Verified Crate** | `#![no_std]`, `#![forbid(unsafe_code)]`, `0` `assume`/`external_body`: ping-pong `Superblock`s, circular group-commit encrypted `WalFrame` ring, `boot_incarnation` crash-safe AEAD nonce proofs, tag-chained log prefix validator, and `theorem_wal_recovery_refines_abstract_kv`. |
| **`crates/db-btree`** *(New)* | *New (`~11,000` LoC)* | *`6`* | **New Tier-1 Verified Crate** | `#![no_std]`, `#![forbid(unsafe_code)]`, `0` `assume`/`external_body`: zero-heap `16 KiB` Copy-on-Write Merkle B+Tree (`MAX_BTREE_HEIGHT = 8`, `0` recursion), parent-pointer `child_gcm_tag` verification, epoch free-page bitmap allocator, and SIEVE `HotPlaintextWindow` + `CiphertextPool`. |
| **`crates/db-txn`** *(New)* | *New (`~7,500` LoC)* | *`5`* | **New Tier-1 Verified Crate** | `#![no_std]`, `#![forbid(unsafe_code)]`, `0` `assume`/`external_body`: single-shard lock-free execution, async WAL group-commit state machine, Calvin deterministic multi-shard epoch sequencer, bounded-fuel (`MAX_OPS_PER_TXN = 64`) typed-opcode VM, and double-entry ledger conservation proofs. |
| **`crates/db-wire`** *(New)* | *New (`~5,000` LoC)* | *`4`* | **New Tier-1 Verified Crate** | `#![no_std]`, `#![forbid(unsafe_code)]`, `0` `assume`/`external_body`: constant-time Bearer/HMAC-SHA256 auth & in-place credential redactor (`RP-DB-2`), iterative JSON-RPC & binary RPC parsers (`0` recursion), and streaming response serializer. |

---

## 2. Hardware-Isolated Shared-Nothing Multi-Core Shard Topology & `N`-Core SPSC Mesh (`crates/mmu` Extension)

### 2.1 Exact 64-Bit Same-VMA Virtual Address Map (`0x1_4000_0000 .. 0xA_1000_0000`)

In live `uws` ([`crates/mmu/src/walk.rs`](../crates/mmu/src/walk.rs)), all post-boot virtual addresses sit inside `PML4[0] -> PDPT[5]` (`[0x1_4000_0000, 0x1_8000_0000)`): the PE32+ image occupies `PD[0..255]` (`0x1_4000_0000+`), fixed MMIO/control pages and `BOOT_SCRATCH_BASE` occupy `PD[256]` (`0x1_6000_0000..0x1_6020_0000`), Stage 2 Buddy TX/RX slabs occupy `PD[257..258]` (`0x1_6020_0000..0x1_6060_0000`), and Core 0's read-only AP `PageTableArena` audit aliases start at `AP_ARENA_AUDIT_BASE = 0x1_6060_0000` (`PD[259..]`).

`uws-db` extends this map **strictly upward with zero changes to any existing `uws` VMA**, placing the `N`-core SPSC crossbar in `PDPT[5] -> PD[384..399]` (`0x1_7000_0000..0x1_7200_0000`) and each shard core's private storage DMA + database engine arena across a `2 GiB` unmapped chasm at **`PDPT[8+]` (`0x2_0000_0000+`)**:

```text
Virtual Address Range               PML4 / PDPT / PD        Size        CR3[c] (Shard Core c)          CR3[v] (Pod-Vault Core v)
===========================================================================================================================================
0x0000_0000_0000..0x0001_4000_0000  PML4[0] -> PDPT[0..4]   5 GiB       UNMAPPED (Null & <4G Guard)    UNMAPPED
0x0001_4000_0000..0x0001_5FFF_FFFF  PML4[0] -> PDPT[5]      512 MiB     PE32+ .text (R-X), .rdata      PE32+ .text (R-X), .rdata (R--),
                                    -> PD[0..255]                       (R--), Private .bss/Stacks;    Private .bss/Stacks + Vault Page
                                                                        LIVE_TLS_CFG+0x2000 UNMAPPED!  RW-; LIVE_NET/NIC DMA UNMAPPED!
-------------------------------------------------------------------------------------------------------------------------------------------
0x0001_6000_0000..0x0001_6000_7000  PDPT[5]->PD[256]->PT    28 KiB      NIC Notify/ISR, LAPIC/UART,    LAPIC/UART, BootSeed, Core0Ctrl;
                                                                        BootSeed, Core0Ctrl            NIC Notify/ISR UNMAPPED!
0x0001_6000_7000..0x0001_6000_8000  PDPT[5]->PD[256]->PT[7] 4 KiB       UNMAPPED Guard Page            UNMAPPED
0x0001_6000_8000..0x0001_6000_9000  PDPT[5]->PD[256]->PT[8] 4 KiB       MMIO_STORAGE_DB_BASE           UNMAPPED (Zero Disk Access!)
                                                                        (RW- | UC/Dev | NX: SQ/CQ DB)
0x0001_6000_9000..0x0001_6000_A000  PDPT[5]->PD[256]->PT[9] 4 KiB       MMIO_STORAGE_ISR_BASE          UNMAPPED
                                                                        (R-- | UC/Dev | NX: Virtio)
0x0001_6020_0000..0x0001_6060_0000  PDPT[5]->PD[257..258]   4 MiB       Stage 2/2.5 Buddy/Vault Slabs  Stage 2.5 Vault Slabs
0x0001_6060_0000..0x0001_6860_0000  PDPT[5]->PD[259..322]   128 MiB     Core 0 AP_ARENA_AUDIT (R--)    UNMAPPED on APs
0x0001_6860_0000..0x0001_7000_0000  PDPT[5]->PD[323..383]   122 MiB     UNMAPPED Chasm                 UNMAPPED
-------------------------------------------------------------------------------------------------------------------------------------------
0x0001_7000_0000..0x0001_7080_0000  PDPT[5]->PD[384..387]   8 MiB       MESH_TX_BASE: 64 x 128 KiB     VAULT_TX_BASE: 64 x 128 KiB
                                                                        slots (64 KiB RW- mesh_pa[c][d] (RW- vault_pa[v][d] + 64 KiB Guard)
                                                                        + 64 KiB Guard; dst==c UNMAP!)
0x0001_7080_0000..0x0001_7100_0000  PDPT[5]->PD[388..391]   8 MiB       UNMAPPED Crossbar Guard        UNMAPPED Crossbar Guard
0x0001_7100_0000..0x0001_7180_0000  PDPT[5]->PD[392..395]   8 MiB       MESH_RX_BASE: 64 x 128 KiB     VAULT_RX_BASE: 64 x 128 KiB
                                                                        slots (64 KiB R-- mesh_pa[s][c] (R-- vault_pa[s][v] + 64 KiB Guard)
                                                                        + 64 KiB Guard; src==c UNMAP!)
0x0001_7180_0000..0x0002_0000_0000  PDPT[5..7]              2,280 MiB   UNMAPPED Guard Chasm           UNMAPPED
-------------------------------------------------------------------------------------------------------------------------------------------
0x0002_0000_0000..0x0002_0002_0000  PDPT[8]->PD[0]->PT      128 KiB     STORAGE_SQ_VMA (RW- | NX,      UNMAPPED
                                                                        is_sink=true: NVMe SQ[c]+PRP2)
0x0002_0002_0000..0x0002_0002_1000  PDPT[8]->PD[0]->PT[32]  4 KiB       UNMAPPED Guard Page            UNMAPPED
0x0002_0002_1000..0x0002_0003_1000  PDPT[8]->PD[0]->PT      64 KiB      STORAGE_CQ_VMA (RW- | NX,      UNMAPPED
                                                                        is_dma=true: NVMe CQ[c])
0x0002_0003_1000..0x0002_0004_0000  PDPT[8]->PD[0]->PT      60 KiB      UNMAPPED Guard Gap             UNMAPPED
0x0002_0004_0000..0x0002_0044_0000  PDPT[8]->PD[0..2]       4 MiB       STORAGE_DMA_TX_VMA (RW- | NX,  UNMAPPED
                                                                        is_sink=true: 256x16K CT Out)
0x0002_0044_0000..0x0002_0060_0000  PDPT[8]->PD[2]          1,792 KiB   UNMAPPED Guard Gap             UNMAPPED
0x0002_0060_0000..0x0002_00A0_0000  PDPT[8]->PD[3..4]       4 MiB       STORAGE_DMA_RX_VMA (RW- | NX,  UNMAPPED
                                                                        is_dma=true: 256x16K CT In)
0x0002_00A0_0000..0x0002_0100_0000  PDPT[8]->PD[5..7]       6 MiB       UNMAPPED Guard Gap             UNMAPPED
0x0002_0100_0000..+SHARD_ARENA_LEN  PDPT[8..39]             64 MiB ..   SHARD_ARENA_VMA (RW- | NX:     UNMAPPED (Zero DB Plaintext/CT!)
                                                            32 GiB      Private WAL Stage, CoW B+Tree,
                                                                        HotPlaintextWindow, CipherPool)
+SHARD_ARENA_LEN..0xFFFF_FFFF_FFFF  Remaining Canonical     ~256 TiB    UNMAPPED (Top Guard + Upper)   UNMAPPED
```

#### Why Every Shard Maps Its Private Mutable Arena at the Exact Same Fixed VMA (`0x2_0100_0000`)
1. **`O(1)` Post-Link Binary Verification Independent of `N`:** In [`crates/ct-contracts/src/steady_state.rs`](../crates/ct-contracts/src/steady_state.rs), `SteadyStateLayout` binds each region (`STORAGE_SQ_VMA`, `STORAGE_CQ_VMA`, `STORAGE_DMA_TX_VMA`, `STORAGE_DMA_RX_VMA`, `SHARD_ARENA_VMA`) to concrete `SymNode::Const(base_vma)` and `SymNode::Const(len_bytes)` nodes. Because `CR3[0], CR3[1], ..., CR3[N-1]` translate `0x2_0100_0000` to disjoint physical memory extents `[shard_pa[c], shard_pa[c] + SHARD_ARENA_LEN)` carved by `BootFrameAlloc` above `4 GiB`, **one** M2 safety certificate and **one** M3 secrecy certificate cover every shard core simultaneously.
2. **Zero Pointer Swizzling Across Shards or Restarts:** Internal in-RAM buffer-pool indices (`FrameId(u32)`) index `[0 .. num_frames)` inside `SHARD_ARENA_VMA` via `SHARD_ARENA_VMA + (frame_id as usize) * 16384`, requiring zero per-core base-pointer loads from TLS/`GS` registers and zero pointer relocation.

---

### 2.2 Generalizing Stage 2 Buddy Pods (`c ^ 1`) to an `N`-Core Unidirectional `RW- -> R--` SPSC Crossbar

Stage 2 ([`crates/mmu/src/smp.rs`](../crates/mmu/src/smp.rs) `theorem_smp_buddy_pod_isolation` and [`crates/net/src/buddy.rs`](../crates/net/src/buddy.rs)) proved that two cores `(c, c ^ 1)` can exchange requests, responses, and slot-free acknowledgements at `< 150 ns` latency with **zero atomic RMWs (`LOCK CMPXCHG` / `LOCK XADD` / `LDXR-STXR`)** by pairing two unidirectional hardware-enforced single-writer slabs: Core `c` writes `BUDDY_TX_*_VMA` (`RW-`), while Core `c ^ 1` reads that physical slab at `BUDDY_RX_*_VMA` (`R--`) and writes its responses and `free_seq` acknowledgements to its own `BUDDY_TX_*_VMA` (`RW-`).

`uws-db` generalizes this exact dual-unidirectional SPSC pattern from `2` cores to an **`N × N` lock-free shard crossbar (`N <= 64`)**:

1. **Physical Channel Allocation (`mesh_pa[src][dst]`):**
   For every ordered pair `(src, dst)` with `0 <= src < N`, `0 <= dst < N`, and `src != dst`, `BootFrameAlloc` allocates a contiguous `16`-page (`64 KiB`) physical slab `mesh_pa[src][dst]`:
   - **Pages `0..2` (`+0x0000..+0x2000`, `8 KiB`, `MeshChanCtrl`):** Cache-line-isolated (`align(64)`) monotonic 64-bit sequence descriptors for `MESH_SLOTS = 32` pipelined request slots (`out_reqs[0..32]` with `req_seq: u64`), `32` response slots (`out_resps[0..32]` with `done_seq: u64`), `32` consumer-ack slots (`in_acks[0..32]` with `free_seq: u64`), and Calvin epoch broadcast watermark (`calvin_epoch_seq: u64`).
   - **Pages `2..16` (`+0x2000..+0x10000`, `56 KiB`, `MeshChanPayloads`):** `32 × 1,792 B` payload slots carrying serialized `MeshDbMsg` values (single-shard forwarded `TxnPlan` / `QueryResult`, Calvin `TxnManifest` micro-batches, and `16 B` `CalvinReadPiece` deterministic execution exchanges).

2. **Virtual Stride & Guard Pages in `CR3[c]`:**
   Each slot `k in 0..64` occupies a `128 KiB` (`32`-page) VA stride (`0x2_0000 B`): `[+0x0000..+0x1_0000)` (`16` mapped pages) followed by `[+0x1_0000..+0x2_0000)` (**`16` unmapped `4 KiB` guard pages** catching any out-of-bounds slice overrun in hardware):
   - **`MESH_TX_VMA(dst) = 0x1_7000_0000 + dst * 0x2_0000`:** For `dst != c` (`dst < N`), mapped **`RW- | NX`** to `mesh_pa[c][dst]`. For `dst == c` or `dst >= N`, **strictly unmapped** (`None`).
   - **`MESH_RX_VMA(src) = 0x1_7100_0000 + src * 0x2_0000`:** For `src != c` (`src < N`), mapped **`R-- | NX`** (`StackArgRo + is_dma = true`) to `mesh_pa[src][c]`. For `src == c` or `src >= N`, **strictly unmapped** (`None`).

3. **Causal Wait-Free Protocol (`x86-TSO` `mov` & Armv8 `aarch64.cat` `LDAR`/`STLR`):**
   - **Send (`src -> dst`, slot `s`):** `src` verifies `(next_seq - LDAR(MESH_RX_VMA(dst).in_acks[s].free_seq)) <= 1`, writes payload bytes to `MESH_TX_VMA(dst).payloads[s]`, writes request header fields, and publishes `STLR(&MESH_TX_VMA(dst).out_reqs[s].req_seq, next_seq)`.
   - **Receive & Reply (`dst -> src`, slot `s`):** `dst` observes `LDAR(&MESH_RX_VMA(src).out_reqs[s].req_seq) == expected_seq`, copies/executes the request from read-only `MESH_RX_VMA(src)` (defensively bounds-checking every field because `is_dma == true`!), writes the result into its **own** writable `MESH_TX_VMA(src).payloads[s]` and `out_resps[s]`, and publishes `STLR(&MESH_TX_VMA(src).out_resps[s].done_seq, expected_seq)`.
   - **Harvest & Free (`src`, slot `s`):** `src` observes `LDAR(&MESH_RX_VMA(dst).out_resps[s].done_seq) == expected_seq`, reads the response from `MESH_RX_VMA(dst)`, and recycles slot `s` by publishing `STLR(&MESH_TX_VMA(dst).in_acks[s].free_seq, expected_seq)`.
   - **Zero `LOCK` RMWs, Zero `DSB`/`MFENCE`, Zero False Sharing:** Every cache line has **exactly one hardware-permitted writer core** for the entire lifetime of the VM.

#### Page-Table Pool (`PT_POOL_PAGES`) & Physical Memory Budget Math

| Deployment Scale | Crossbar Physical RAM (`N*(N-1)*64 KiB`) | Crossbar Leaf `PT`s per `CR3[c]` | `SHARD_ARENA_VMA` Size per Core | `SHARD_ARENA` Mapping Mode | Total `PT_POOL_PAGES` Used per Core | Fits Existing `PT_POOL_PAGES = 128`? |
|---|---:|---:|---:|---|---:|---|
| **2 Shards (`e2-micro` Tier 0)** | `128 KiB` (`2` slabs) | `2` `PT`s (`PD[384]`, `PD[392]`) | `64 MiB` | `4 KiB` leaves (`32` `PT`s + `8` DMA `PT`s + `1` `PDPT` + `1` `PD`) | **`~62 / 128` pages** | **Yes (`51.5%` free headroom, `0` hugepages)** |
| **16 Shards (`n2-standard-16` / `c4a-16`)** | `15.0 MiB` (`240` slabs) | `2` `PT`s (`16 × 32 = 512` PTEs = `1` `PT` each for TX & RX!) | `4 GiB` | **Option A:** `4 KiB` leaves (`PT_POOL_PAGES = 2304`, `9 MiB` `.bss`/core)<br>**Option B (Preferred):** Verified `2 MiB` `PTE_PS` / VMSA `L2` blocks (`1` `PDPT` + `4` `PD` + `8` `4K` DMA `PT`s) | Option A: `2,083 / 2,304`<br>**Option B: `~33 / 128` pages** | **Yes under Option B (`74%` free headroom + `99.8%` fewer dTLB misses!)** |
| **64 Shards (`c4a-64` / `c3-88`)** | `252.0 MiB` (`4,032` slabs, `< 0.1%` of `256 GiB` RAM) | `8` `PT`s (`PD[384..387]`, `PD[392..395]`) | `32 GiB` | Verified `2 MiB` `PTE_PS` / VMSA `L2` block leaves (`1` `PDPT` + `32` `PD`s + `8` `4K` DMA `PT`s) | **`~67 / 128` pages** | **Yes (`47.6%` free headroom inside `PT_POOL_PAGES = 128`!)** |

> [!TIP]
> **Why `crates/mmu` Already Supports Option B (`2 MiB` `PTE_PS` Leaves for `SHARD_ARENA_VMA`) Cleanly:**
> [`crates/mmu/src/walk.rs`](../crates/mmu/src/walk.rs#L363-L382) (`spec_translate_4level`) already models `2 MiB` `PTE_PS` PDE leaves (`PD_HUGE_MASK`, `PD_HUGE_RSVD_MASK`, `Translation.is_huge == true`). Relaxing `!tr.is_huge` to `(tr.is_huge ==> spec_va_in_shard_arena(va) && !tr.executable && !tr.user)` allows `4–32 GiB` shard buffer pools to use `2 MiB` TLB entries while keeping `.text`, `.rdata`, `.bss`, stacks, guard pages, MMIO, and the `N`-core SPSC mesh at strict `4 KiB` page granularity.

#### Mechanized Verus Isolation Theorem (`theorem_smp_shard_mesh_isolation`)

Extending [`crates/mmu/src/smp.rs`](../crates/mmu/src/smp.rs) (`theorem_smp_same_vma_cr3_isolation` and `theorem_smp_buddy_pod_isolation`), `crates/mmu/src/mesh.rs` proves and runtime-checks (`verify_shard_mesh_isolated_exec`) before `ARENA` lock-down:

```rust
/// Configuration of an `N`-shard unidirectional SPSC mesh (`1 <= num_shards <= 64`)
/// and per-shard private storage/B-tree physical extents.
pub struct ShardMeshConfig {
    pub num_shards: usize,
    /// `mesh_phys[src * MAX_SMP_CORES + dst]` = 16-page (64 KiB) physical base for `src != dst`; `0` for `src == dst`.
    pub mesh_phys: [u64; MAX_SMP_CORES * MAX_SMP_CORES],
    /// Disjoint per-shard `[start_phys, start_phys + num_pages * 4096)` backing `0x2_0000_0000+` (`DMA + SHARD_ARENA`).
    pub shard_private_extents: [PhysRange; MAX_SMP_CORES],
}

pub proof fn theorem_smp_shard_mesh_isolation(
    arenas: Seq<&PageTableArena>,
    mesh: &ShardMeshConfig,
    shared_ro_frames: ISet<u64>,
    single_writer_frames: Seq<(nat, u64)>,
    mmio_frames: ISet<u64>,
)
    requires
        spec_shard_mesh_isolated(arenas, mesh, shared_ro_frames, single_writer_frames, mmio_frames),
    ensures
        // (M-1) Global W^X, supervisor-only, non-null, MAXPHYADDR, A/D preset, and PT self-immutability (I-1, I-2).
        forall|c: int, va: u64| 0 <= c < arenas.len() ==>
            match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                Some(tr) => !(tr.writable && tr.executable) && !tr.user
                    && (tr.writable ==> !spec_is_any_arena_pt_frame(arenas, tr.phys & PAGE_MASK)),
                None => true,
            },
        // (M-2) Pairwise Unidirectional SPSC Channel Isolation: for every `src != dst`,
        //       `mesh_pa(src, dst)` is mapped `RW- | NX` ONLY at `MESH_TX_VMA(dst)` in `CR3[src]`,
        //       mapped `R-- | NX` ONLY at `MESH_RX_VMA(src)` in `CR3[dst]`, and UNMAPPED (`None`)
        //       across all 2^48 canonical VAs in every other core `CR3[k]` (`k != src && k != dst`)!
        forall|c: int, src: int, dst: int, va: u64|
            0 <= c < mesh.num_shards as int
                && 0 <= src < mesh.num_shards as int
                && 0 <= dst < mesh.num_shards as int
                && src != dst
                && spec_is_canonical_48(va) ==>
                match #[trigger] spec_translate_4level_arena(arenas[c], va) {
                    Some(tr) => spec_pa_in_mesh_chan(mesh, src, dst, tr.phys & PAGE_MASK) ==> {
                        &&& !tr.executable
                        &&& (c == src || c == dst)
                        &&& (c == src ==> (tr.writable && spec_va_in_mesh_tx_slot(va, dst)))
                        &&& (c == dst ==> (!tr.writable && spec_va_in_mesh_rx_slot(va, src)))
                    },
                    None => true,
                },
        // (M-3) Self-slots `MESH_TX_VMA(c)`, `MESH_RX_VMA(c)`, and all 64 KiB inter-slot guards are UNMAPPED.
        forall|c: int, slot: int, va: u64|
            0 <= c < mesh.num_shards as int && 0 <= slot < MAX_SMP_CORES as int
                && (spec_va_in_mesh_guard(va, slot) || (slot == c && spec_va_in_mesh_any_slot(va, slot))) ==>
                #[trigger] spec_translate_4level_arena(arenas[c], va) == None::<Translation>,
        // (M-4) Strict Per-Shard B-Tree / WAL / Storage-DMA Physical Disjointness:
        //       no core `c1 != c2` maps a single 4 KiB frame of `shard_private_extents[c2]` at ANY canonical VA!
        forall|c1: int, c2: int, va: u64|
            0 <= c1 < arenas.len() && 0 <= c2 < mesh.num_shards as int && c1 != c2
                && spec_is_canonical_48(va) ==>
                match #[trigger] spec_translate_4level_arena(arenas[c1], va) {
                    Some(tr) => !spec_pa_in_phys_range(#[trigger] mesh.shard_private_extents@[c2], tr.phys & PAGE_MASK),
                    None => true,
                };
```

---

### 2.3 Composing `--features pod-vault` (`1` Dedicated Vault Core + `N` Shard Cores) for KEK/DEK Privilege Separation

In stateless `uws` (`S2.5`, [`crates/mmu/src/smp.rs`](../crates/mmu/src/smp.rs#L5281)), `--features pod-vault` pairs each Frontend Core `2p` with a Vault Core `2p + 1`. For a stateful multi-core database (`4..64` vCPUs), dedicating 50% of cores to key-vault duties would waste shard B-tree/NVMe capacity because TLS 1.3 handshakes and key derivations consume `< 3%` of one CPU core while bulk TLS record encryption (`RP-1`) and bulk database page encryption (`RP-DB-1`) execute locally on each shard core using short-lived session keys and derived shard DEKs.

`uws-db` generalizes `--features pod-vault` to an **`N`-Shard + `1`-Vault Asymmetric Topology** (`online_cores = N + 1`: Shard+Frontend Cores `0..N`, Dedicated Vault Core `v = N`; on 2-vCPU VMs `N = 1, v = 1`, which is bit-identical to `S2.5`!):

1. **Vault Core `v = N` (`CR3[v]` — Runs `pod_vault_worker_loop`):**
   - **Exclusively maps `[LIVE_TLS_CFG + 0x2000 .. +0x3000)` (`DbMasterKeyVault`, `RW- | NX`):**
     - `cert_priv: Secret<[u8; 48]>` (TLS 1.3 P-384 signing key from Secret Manager `UWSTLS02`),
     - `stek_master_seed: Option<Secret<[u8; 32]>>` (6-hour TLS session-ticket master seed),
     - `origin_verify_token: Option<Secret<[u8; 64]>>` (optional CDN proxy secret),
     - **`db_master_kek: Secret<[u8; 32]>`** (256-bit Database Master Key-Encryption Key fetched at boot from GCP Secret Manager `uws-db-kek` / Cloud KMS envelope under `H-HANDOFF-1`, **never** persisted on the VM's NVMe/PD disk!),
     - **`auth_hmac_root_key: Secret<[u8; 32]>`** (256-bit root key verifying/deriving client bearer & HMAC-SHA256 API credentials).
   - **Unmaps ALL external attack surfaces (`theorem_smp_db_vault_isolation`):** Zero NIC MMIO/DMA (`MMIO_NOTIFY_BASE`, `MMIO_ISR_BASE`, `LIVE_NET`, `BUFFERS`, `{RX,TX}_QUEUE_MEM`), **zero Storage MMIO/DMA** (`MMIO_STORAGE_DB_BASE`, `STORAGE_{SQ,CQ,DMA_TX,DMA_RX}_VMA`), and **zero `SHARD_ARENA_VMA` mappings**.
   - **SPSC Vault Service Endpoints (`VAULT_TX_VMA(c)` / `VAULT_RX_VMA(c)` for `c in 0..N`):**
     - `REQ_KIND_TLS13_HS = 2` & `REQ_KIND_SEAL_NST = 3` (existing TLS 1.3 `ClientHello` / `NewSessionTicket` offloads),
     - **`REQ_KIND_DERIVE_SHARD_DEK = 4`**: Derives `shard_dek[c] = HKDF-Expand-Label(db_master_kek, "uws db dek v1", le16(c) || be64(dek_epoch), 32)` and returns it strictly via `VAULT_TX_SEC(c)` (`BuddySecZone` page) so Shard `c` can decrypt/encrypt its own partition without ever seeing `db_master_kek` or `shard_dek[c' != c]`!
     - **`REQ_KIND_VERIFY_DB_TOKEN = 5`**: Constant-time verification of scoped client API tokens signed under `auth_hmac_root_key`, returning `(auth_ok: bool, tenant_id: u32, role_mask: u32, key_expiry: u64)` (or issuing a 15-minute shard-cached HMAC verifier subkey).
     - **`REQ_KIND_WRAP_GCS_BACKUP_KEY = 6`**: Wraps per-checkpoint ephemeral GCS archive keys under `db_master_kek` (AES-256-KW / ChaCha20-Poly1305) so GCS object metadata contains zero unwrap capability without Secret Manager.

2. **Shard+Frontend Cores `c in 0..N` (`CR3[c]` — Run `frontend_db_serve_loop`):**
   - **Strictly unmaps `LIVE_TLS_CFG + 0x2000`**: Core `0` volatile-zeroes its boot copy (`scrub_core0_vault_page_before_unmap`) after `boot_phase` Secret Manager sync and unmaps the page before `ARENA` lock-down.
   - Stores only its own `ShardKeySlot` (`wal_aead_key: [u8; 16]`, `page_aead_key: [u8; 16]`, `tenant_kdf_subkey: [u8; 32]`) inside `SHARD_ARENA_VMA.key_slot`, role-scrubbed on `#NMI` / `SGI 0` via `POD_VAULT_SCRUB_ROLE`.

---

## 3. Verified Zero-Heap Block Storage Stack (`virtio-blk`, `virtio-scsi-fixed` & PCIe `NVMe`, `crates/storage-io`)

### 3.1 GCE & Local Storage Hardware Reality Check (`x86_64` & `aarch64`)

> [!WARNING]
> **Real-World Google Compute Engine Block-Interface Constraints (Verified Against GCE Hypervisor Matrix):**
> Unlike local QEMU (where `-device virtio-blk-pci` and `-device nvme` can be attached arbitrarily), **GCE pins Persistent Disk, Hyperdisk, and Local SSD interfaces strictly by machine series**:
> 1. **GCE Arm64 (`t2a-standard-*`, `c4a-standard-*`) and Gen-3/4 x86 (`c3`, `c3d`, `c4`, `m3`, `h3`, Confidential VMs):** Expose **PCIe `NVMe` (`01:08:02`) exclusively** for all block volumes (`pd-standard`/`pd-ssd`, `hyperdisk-balanced`, and Titanium Local SSD). Neither `virtio-blk` nor `virtio-scsi` exists on these VMs!
> 2. **GCE `n2-standard-*` / `n2d-standard-*` (`x86_64`):** Persistent Disks attach via `virtio-scsi-pci`, whereas **Local SSDs (`375 GB × k`) attach via PCIe `NVMe`** when `scratch_disk { interface = "NVME" }` is set in OpenTofu.
> 3. **GCE `e2-micro`..`e2-standard-*` (`x86_64` Always Free / Low-Cost Tier 0):** GCE `e2` does **not** expose `virtio-blk-pci` and does **not** support NVMe Persistent Disks—data Persistent Disks on `e2` attach exclusively via **`virtio-scsi-pci` (`0x1AF4:0x1004` / `0x1048`)**!
> 4. **Local Development & CI (`qemu-system-x86_64` / `qemu-system-aarch64`, Apple HVF, KVM):** Support both **`-device nvme`** (including multi-queue + MSI-X + configurable `dstrd`) and **`-device virtio-blk-pci` (`0x1AF4:0x1001` / `0x1042`)**.

To achieve **zero-lock multi-core production performance on modern GCE** *and* **100% Tier-0 `e2-micro` + QEMU compatibility** without dynamic dispatch (`0` `dyn Trait` indirect calls!), `crates/storage-io` verifies a static three-variant `BlockDevice` enum:

```rust
pub enum BlockDevice {
    /// Primary production multi-core driver: 1:1 per-core IO SQ[c]/CQ[c] + MSI-X (`c4a`, `t2a`, `c3`, `c4`, `n2` Local SSD, QEMU `nvme`).
    Nvme(NvmeCoreQueue),
    /// Lightweight Virtio 1.0 split-virtqueue block driver for local QEMU / KVM / HVF (`0x1AF4:0x1001` / `0x1042`).
    VirtioBlk(VirtioBlkCoreQueue),
    /// Fixed-4-opcode 16-byte CDB Virtio-SCSI block adapter for GCE `e2-micro` / `n2` Persistent Disks (`0x1AF4:0x1004` / `0x1048`),
    /// sharing 100% of Virtio 1.0 split-queue & 3-descriptor chain arithmetic with `VirtioBlk`!
    VirtioScsiFixed(VirtioScsiCoreQueue),
}
```

| Storage Dimension | PCIe `NVMe` (`NvmeCoreQueue` — Primary Production) | `VirtioBlk` (`VirtioBlkCoreQueue` — QEMU/HVF) | `VirtioScsiFixed` (`VirtioScsiCoreQueue` — GCE `e2` PD) |
|---|---|---|---|
| **PCI IDs / Class** | Base Class `0x01`, Subclass `0x08`, ProgIF `0x02` (`NVMe 1.4+`) | Vendor `0x1AF4`, Device `0x1001` (trans.) / `0x1042` (modern) | Vendor `0x1AF4`, Device `0x1004` (trans.) / `0x1048` (modern) |
| **Boot-Only Setup (`H-BOOT-1`, Unmapped Before `serve_loop`)** | `BAR0 + 0x0000` (`CAP`, `CC`, `CSTS`, `AQA`, `ASQ`, `ACQ`) + `AdminQ` (`qid = 0`): `Identify Controller`, `Identify Namespace (CNS=0)`, `Set Features (Number of Queues = N)`, `Create IO CQ[1..=N]` (MSI-X `vec = c`), `Create IO SQ[1..=N]`. **Unmaps `BAR0 + 0x0000` and `AdminQ` before `serve_loop`!** | Modern Virtio 1.0 `common_cfg` / `device_cfg` (`capacity`, `blk_size`, `VIRTIO_BLK_F_FLUSH`, `VIRTIO_BLK_F_MQ` `num_queues = N`). Unmaps `common_cfg` / `device_cfg` / MSI-X BAR before `serve_loop`! | Modern Virtio 1.0 `common_cfg` / `device_cfg` (`VIRTIO_SCSI_F_MQ`, `cdb_size = 32`, `sense_size = 96`; probes Target `1` LUN `0` via `READ CAPACITY(16) = 0x9E` once at boot; `controlq`/`eventq` unused & left quiet in steady state). |
| **Steady-State Queue Isolation (`CR3[c]`)** | Dedicated `IO SQ[c + 1]` (`1024 × 64 B`) at `STORAGE_SQ_VMA` + `IO CQ[c + 1]` (`1024 × 16 B`) at `STORAGE_CQ_VMA` + doorbell at `MMIO_STORAGE_DB_BASE`. | Dedicated `requestq[c]` split virtqueue (`size = 256`, `3` descs/req -> `85` concurrent ops) across `STORAGE_{SQ,CQ}_VMA`. | Dedicated `requestq[2 + c]` split virtqueue (`size = 256`, `3` descs/req: `51 B` `VirtioScsiReqHdr` -> data -> `108 B` `VirtioScsiRespHdr`). |
| **Durability Barrier Primitive** | Per-write **`CDW12.FUA = 1` (`bit 30`)** for single-step WAL group-commit durability + **`NVMe Flush` (`opcode = 0x00`)** before CoW superblock flip! | `VIRTIO_BLK_T_OUT (1)` -> **`VIRTIO_BLK_T_FLUSH (4)`** (`sector = 0`). | **`WRITE(16)` (`0x8A`) with `CDB[1].FUA = 1 (`0x08`)`** for WAL commits + **`SYNCHRONIZE CACHE(16)` (`0x91`)** before CoW superblock flip! |
| **Atomic Hardware Tear Unit** | Validated `AWUPF` / `LBA Format = 4096 B` (`4 KiB` atomic fail-safe sector; fallback `512 B` LBA stepped in `8`-LBA `4 KiB` multiples with CRC/GCM detection). | `4 KiB` sector multiple (`8 × 512 B` sectors); GCM tag detects sub-4K QEMU tear on simulated crash. | `4 KiB` sector multiple (`8 × 512 B` logical blocks). |

---

### 3.2 Exact NVMe Queue, Doorbell Stride (`CAP.DSTRD`), `PRP1`/`PRP2` & Bijective `CID` Proofs (`crates/storage-io`)

`crates/storage-io` (`#![no_std]`, `#![forbid(unsafe_code)]`, zero `assume`/`admit`/`external_body`) discharges all storage descriptor, physical scatter-gather (`PRP1`/`PRP2`), LBA partition isolation, and untrusted `CQ` completion validation in Verus, narrowing the hardware storage TCB (`H-STORAGE-DMA`) solely to the physical base addresses programmed during single-threaded boot.

#### 1. Per-Core NVMe Doorbell MMIO Isolation (`CAP.DSTRD` Page-Isolated vs. Sub-Page Checked)
Per NVMe Base Specification 2.0 §3.1.1 & §3.1.26, `BAR0 + 0x0000..0x1000` contains global controller-reset and admin-queue registers (`CAP`, `CC.EN`, `AQA`, `ASQ`, `ACQ`), whereas I/O queue doorbells start at **`BAR0 + 0x1000`**:
$$\text{sq\_tail\_off}(q) = 0x1000 + (2q) \cdot 4 \cdot 2^{\text{DSTRD}}, \qquad \text{cq\_head\_off}(q) = 0x1000 + (2q + 1) \cdot 4 \cdot 2^{\text{DSTRD}}$$
where shard core `c in 0..N` owns I/O queue `q = c + 1` (`q >= 1`):
- **Global Admin Protection:** `BAR0 + 0x0000..0x1000` is **unmapped from all `CR3[0..N]` before entering `serve_loop`**. No steady-state core can reset the NVMe controller or touch `AdminQ`.
- **When `CAP.DSTRD == 9` (`2,048 B` stride = `4,096 B` per `SQ`+`CQ` doorbell pair, NVMe Virtualization page-per-queue mode):** Queue `q = c + 1`'s doorbells occupy their own dedicated physical `4 KiB` page `BAR0 + (c + 2) * 0x1000`. `CR3[c]` maps **strictly** that physical page at `MMIO_STORAGE_DB_BASE = 0x1_6000_8000` (`sq_in_page_off = 0x000`, `cq_in_page_off = 0x800`), giving 100% hardware-MMU cross-core doorbell isolation!
- **When `CAP.DSTRD < 9` (e.g., `DSTRD == 0`, `4 B` stride on standard GCE Titanium / QEMU NVMe where queues `1..=64` share `BAR0 + 0x1000..0x2000`):** `CR3[c]` maps `BAR0 + 0x1000` (`4 KiB`, `UC` / `Device-nGnRnE`) at `MMIO_STORAGE_DB_BASE`, and `NvmeCoreQueue` stores `sq_db_off: u16` and `cq_db_off: u16` constrained by M2 `RegionValInv::WordRange` (`8 <= sq_db_off <= 4088`, `cq_db_off == sq_db_off + (4 << dstrd)`), proving in post-link machine code that Core `c` never writes to `AdminQ` (`off < 8`) or outside `[0, 4092]`!

#### 2. Verified `PRP1` / `PRP2` Physical Page-List Builder (`build_nvme_rw_sqe`)
NVMe commands do not accept arbitrary byte lengths per scatter-gather entry; every `PRP` entry after `PRP1` **must** be `4 KiB` page-aligned (`(pa & 0xfff) == 0`), and a `PRP2` list **must never cross a `4 KiB` physical page boundary**:
- Inside `STORAGE_SQ_VMA` (`0x2_0000_0000..0x2_0002_0000`, `128 KiB`), bytes `[0x00000..0x10000)` (`64 KiB`) hold the `1,024 × 64 B` `NvmeSqe` ring, and bytes `[0x10000..0x20000)` (`64 KiB` = `16` pages) hold **`256` fixed `256-byte`-aligned `PrpList` slots** (`[u64; 32]` per slot, `16` slots per `4 KiB` page — **mathematically impossible for any `256 B` slot to straddle a `4 KiB` page boundary!**).
- Each in-flight slot `slot in 0..256` supports contiguous `4 KiB`-aligned DMA transfers from `4 KiB` (`1` page) up to `128 KiB` (`32` pages = `1` `PRP1` + up to `31` `PRP2` entries; covering `4 KiB` WAL commits, `16 KiB` CoW B+Tree pages, and `128 KiB` batched WAL/checkpoint flushes):
  - `num_pages == 1` (`4 KiB`): `prp1 = buf_pa`, `prp2 = 0` (`0` list memory reads).
  - `num_pages == 2` (`8 KiB`): `prp1 = buf_pa`, `prp2 = buf_pa + 4096` (`0` list memory reads).
  - `3 <= num_pages <= 32` (`12..128 KiB`): `prp1 = buf_pa`, `prp2 = prp_table_pa + (slot as u64) * 256`, populating `prp_list[0 .. num_pages - 1]` with `buf_pa + (p + 1) * 4096`.

```rust
/// Verified NVMe Read/Write SQE & PRP-list plan (`crates/storage-io/src/nvme.rs`).
/// Proves:
/// 1. `is_write == true` sources DMA strictly from ciphertext-only `STORAGE_DMA_TX` (`tx_pool_pa..+4 MiB`);
///    `is_write == false` targets DMA strictly into untrusted `STORAGE_DMA_RX` (`rx_pool_pa..+4 MiB`) —
///    NEVER aliasing page tables, Vault keys, `.text`/`.bss`, or plaintext `SHARD_ARENA_VMA`!
/// 2. `[slba, slba + nlb)` lies strictly inside core `c`'s owned disk partition `[part_lba_start, part_lba_end)`.
/// 3. `prp2` list stays inside `[slot * 256, slot * 256 + 256)` without crossing a 4 KiB page boundary.
/// 4. Bijective `cid == ((gen_tag as u16) << 8) | (slot as u16)` with `slot < 256` and `gen_tag != 0`.
pub fn build_nvme_rw_plan(
    cfg: &VerifiedNvmeShardCfg,
    slot: usize,
    gen_tag: u8,
    is_write: bool,
    fua: bool,
    dma_4k_idx: usize,     // 0..1024 (4 KiB units inside 4 MiB DMA_TX or DMA_RX pool)
    num_4k_pages: usize,   // 1..=32 (4 KiB .. 128 KiB)
    rel_block_4k: u64,     // 4 KiB block offset within this shard's disk partition
) -> (res: Option<VerifiedNvmeSubmission>)
    requires
        cfg.wf(), // 4 KiB aligned bases, disjoint TX/RX/PRP pools, valid lba_shift in {9, 12}
    ensures
        res matches Some(sub) ==> {
            let pool_pa = if is_write { cfg.dma_tx_pool_pa } else { cfg.dma_rx_pool_pa };
            let byte_len = num_4k_pages * 4096;
            &&& slot < 256 && gen_tag != 0
            &&& sub.sqe.cid() == (((gen_tag as u16) << 8) | (slot as u16))
            &&& 1 <= num_4k_pages && num_4k_pages <= 32
            &&& dma_4k_idx + num_4k_pages <= 1024
            &&& sub.sqe.prp1 == pool_pa + (dma_4k_idx as u64) * 4096
            &&& (sub.sqe.prp1 & 0xfffu64) == 0
            &&& (num_4k_pages >= 3 ==> (
                    sub.sqe.prp2 == cfg.prp_table_pa + (slot as u64) * 256
                    && (sub.sqe.prp2 >> 12) == ((sub.sqe.prp2 + ((num_4k_pages - 1) as u64) * 8 - 1) >> 12)
                ))
            &&& cfg.part_lba_start <= sub.slba()
            &&& sub.slba() + sub.nlb() <= cfg.part_lba_end
            &&& (fua ==> (sub.sqe.cdw12 & (1u32 << 30)) != 0)
        };
```

#### 3. Untrusted `STORAGE_CQ_VMA` (`is_dma = true`) Bijective Completion Classifier
Directly mirroring [`crates/net/src/virtio.rs`](../crates/net/src/virtio.rs#L1560) (`classify_tx_used_id`), `STORAGE_CQ_VMA` is marked `is_dma = true` with zero trusted invariants. Every completion entry read via `LDARH` (Arm64) / `LFENCE` + `read_volatile` (x86_64) passes through Verus-verified `classify_nvme_cqe(raw_cid, raw_status_phase, raw_sq_head, expected_phase, qsize, inflight_states, inflight_gens)`:
- Rejects `(raw_status_phase & 1) != expected_phase` (`NotReady`);
- Decodes `slot = (raw_cid & 0xff) as usize` and `gen = (raw_cid >> 8) as u8`;
- Fails closed (`ProtocolFault`) if `gen == 0`, `inflight_states[slot] != IO_IN_FLIGHT`, `inflight_gens[slot] != gen`, or `raw_sq_head >= qsize`—preventing a buggy or malicious virtual NVMe controller from triggering OOB indexing, ABA slot double-free, or premature WAL commit acknowledgement!
- **DMA Memory Ordering:** Before ringing `MMIO_STORAGE_DB_BASE` (`SQTDBL`), x86_64 executes `compiler_fence(Release)` (Normal WB → `UC` MMIO store ordered by x86-TSO) and Arm64 executes **`dsb oshst`** (Normal WB → `Device-nGnRnE` store barrier, matching [`docs/arm64-design.md` §2.3](arm64-design.md#23-critical-memory-model-transition-x86-tso--armv8-weakly-ordered-memory-aarch64cat)). After observing `CQE` phase flip on `STORAGE_CQ_VMA`, x86_64 executes `lfence` and Arm64 executes **`dmb oshld`** before reading `STORAGE_DMA_RX_VMA`.

---

## 4. Zero-Heap Crash-Consistent Storage Engine, At-Rest AEAD & Verus Refinement Proofs (`crates/db-wal`, `crates/db-btree`)

### 4.1 Fixed-Arena Zero-Heap Memory Budget & `HotPlaintextWindow` + `CiphertextPool` Architecture

Every byte of per-shard runtime state lives inside `SHARD_ARENA_VMA` (`0x2_0100_0000 .. +SHARD_ARENA_LEN`), statically partitioned at boot with **zero `alloc`**, **zero dynamic fragmentation**, and **deterministic OOM-free admission control** (any transaction whose worst-case CoW split budget `MAX_OPS_PER_TXN * MAX_BTREE_HEIGHT = 64 * 8 = 512` free pages exceeds `free_dirty_slots` receives an immediate deterministic HTTP `503 Retry-After` backpressure response before mutating a single byte):

| Sub-Arena Inside `SHARD_ARENA_VMA` | Tier 0 (`e2-micro`: `64 MiB` / Shard) | Tier 1 (`c4a-4` / `n2-4`: `4 GiB` / Shard) | Tier 2 (`c4a-16` / `c3-22`: `32 GiB` / Shard) | Security Class & Role |
|---|---:|---:|---:|---|
| **`ShardKeySlot` & Engine Control** (`+0x0000_0000`) | `64 KiB` | `64 KiB` | `64 KiB` | `Secret` keys (`wal_aead_key`, `page_aead_key`, `tenant_kdf_key`) + public LSN/epoch watermarks. **Scrubbed in `< 2 µs` on `#NMI`/`SGI 0`.** |
| **`WalStagingArena`** (Double-Buffered Group-Commit) | `2 MiB` (`2 × 1 MiB`) | `8 MiB` (`2 × 4 MiB`) | `16 MiB` (`2 × 8 MiB`) | Active plaintext redo accumulation buffer (`Secret` value slices) -> sealed in-place/out-of-place via `RP-DB-1` into `STORAGE_DMA_TX_VMA`. **Scrubbed on fault.** |
| **`CoWSplitScratch` & `ActiveTxnTable`** (`128` conns) | `1.94 MiB` | `7.94 MiB` | `15.94 MiB` | Pre-allocated `8`-level `16 KiB` CoW path scratch (`0 B` on `KERNEL_STACK`!), Calvin epoch buffers, and free-page bitmaps (`1` bit per `16 KiB` disk page: `4 MiB` bitmap addresses **`512 GiB` of disk per shard!**). |
| **`HotPlaintextWindow`** (Decoded Working-Set Frames) | **`16 MiB` (`1,024 × 16 KiB`)** | **`16 MiB` (`1,024 × 16 KiB`)** | **`16 MiB` (`1,024 × 16 KiB`)** | **Capped at `16 MiB` across all tiers!** Holds currently decoded/dirty `16 KiB` B+Tree pages (`HotFrame[0..1024]`). Because `HotPlaintextWindow + WalStagingArena <= 32 MiB`, **`scrub_live_secrets()` volatile-zeroes 100% of in-RAM database plaintext in `< 1.3 ms`** inside an `#NMI` handler! |
| **`CiphertextPool`** (SIEVE-Evicted Authenticated Cache) | `44 MiB` (`2,816 × 16 KiB`) | `3,968 MiB` (`253,952 × 16 KiB`) | `31,952 MiB` (`2,044,928 × 16 KiB`) | Multi-GiB RAM page cache storing **AES-128-GCM-encrypted `16 KiB` disk pages** (`PubUnknown` ciphertext!). Promoting a cold page from `CiphertextPool` to `HotPlaintextWindow` takes **`< 750 ns`** via `22+ GB/s` stitched `AES-NI`/`CE` (`0` disk I/O!) and requires **zero `#NMI` scrubbing** because bytes at rest in `CiphertextPool` are already post-`RP-DB-1` ciphertext! |

---

### 4.2 Engine Architecture Trade-Off Analysis: Why No-Steal Group-Commit WAL + Deferred CoW Merkle B+Tree Wins

Choosing the right page-update discipline determines whether the formal crash-consistency proof in Verus is clean (`~3,000` LoC) or intractable (`50,000+` LoC):

| Engine Design | Small-Txn Write Amplification & Sync Barriers | Torn-Page Hazard (`16 KiB` Page > `4 KiB` Sector) | Concurrency & Snapshot Isolation | Verus Formal Crash-Proof Complexity |
|---|---|---|---|---|
| **1. Pure Shadow-Paging CoW B+Tree (LMDB-style, no WAL)** | **Poor (`512×` WA):** A `128 B` transfer rewrites `4–6` `16 KiB` root-to-leaf pages (`64–96 KiB`) and requires **2 serial hardware barriers** (`Data Flush` → `Superblock FUA`) per commit. | **None:** Never overwrites live pages in place. | **Clean:** Readers pin immutable `root_page_id`. | **Simple**, but IOPS & write amplification are unacceptable for high-rate OLTP/ledger commits. |
| **2. In-Place Mutable B+Tree + ARIES Steal/No-Force WAL (Postgres / InnoDB)** | **Low (`1–3×` WA):** Group-commit WAL needs 1 `FUA` write, **except** first touch after checkpoint forces `16 KiB` Full-Page Writes (`FPW`). | **Severe:** Overwriting a live `16 KiB` page in place tears across `4 × 4 KiB` NVMe sectors on crash, requiring `FPW` double-buffering. | **Complex:** Requires per-page latch crabbing and MVCC vacuuming. | **Prohibitive:** `Steal` requires physiological **`Undo` logging**, **Compensation Log Records (`CLRs`)**, and crash-during-recovery idempotence proofs. |
| **3. `uws-db` Choice: No-Steal Group-Commit WAL + Deferred Epoch CoW B+Tree Checkpointing** | **Optimal (`~1.1×` WA, 1 `FUA` barrier):** Commits append compact redo records (`64–256 B`) to sequential `4 KiB`-aligned `WalFrame`s (`1` `NVMe Write(FUA=1)` per batch of `1..128` txns). Background checkpoints amortize CoW path writes across thousands of mutations! | **Zero Torn-Page Hazard (`0` `FPW`s):** Dirty `16 KiB` B+Tree pages are **never** written in place and **never** flushed before commit (`No-Steal`) — checkpoints write solely to **unreferenced free `phys_page_id`s** before flipping the inactive `4 KiB` ping-pong `Superblock`! | **Lock-Free:** Single owning shard core mutates working root; local snapshot scans pin previous checkpoint/CoW root with `0` latches. | **Minimal & Compositional:** Zero `Undo` log, zero `CLR`s, zero torn live pages! Recovery is a pure deterministic functional fold: `fold(apply_wal_frame, load_cow_tree(latest_valid_sb), valid_wal_prefix)`. |

---

### 4.3 Physical On-Disk Format (`Superblock`, Tag-Chained `WalFrame` & `16 KiB` Merkle `CoWBTreePage`)

Each shard `c in 0..N` owns a strictly disjoint contiguous LBA partition `[part_start[c], part_end[c])` divided into `4 KiB` physical sectors:

```text
Shard c Partition Layout (4 KiB Atomic Sectors):
+----------------------+----------------------+-----------------------------------+-------------------------------------------+
| Sector 0 (4 KiB)     | Sector 8 (4 KiB)     | Sectors 16 .. 16 + W (e.g. 64 MiB)| Sectors 16 + W .. End (16 KiB = 4 Sectors)|
| Ping-Pong Superblock | Ping-Pong Superblock | Pre-Allocated Circular Encrypted  | Copy-on-Write 16 KiB Encrypted Merkle     |
| Slot A (epoch even)  | Slot B (epoch odd)   | Group-Commit WAL Ring             | B+Tree & Free-Space Bitmap Pages          |
+----------------------+----------------------+-----------------------------------+-------------------------------------------+
  (32 KiB spacing avoids adjacent-sector flash disturbance)
```

1. **Dual Ping-Pong `4 KiB` Superblocks (`ShardSuperblock`, Sectors `0` and `8`):**
   - `magic: [u8; 8] = *b"UWSDBSB1"`, `shard_id: u16`, `total_shards: u16`, `format_version: u32 = 1`,
   - **`boot_incarnation: u32`** (strictly incremented and `FUA`-persisted on every boot recovery **before** `serve_loop` emits any write — the cornerstone of crash-safe AEAD nonce uniqueness in §4.4!),
   - **`sb_epoch: u64`** (monotonically increasing superblock sequence; even writes go to Slot A, odd writes go to Slot B),
   - `ckpt_wal_head_lsn: u64` (all WAL transactions with `lsn < ckpt_wal_head_lsn` are materialized in `root_page_id`),
   - `ckpt_head_prev_tag: [u8; 16]` (anchor AES-128-GCM tag for the WAL hash-chain starting at `ckpt_wal_head_lsn`),
   - `calvin_durable_epoch: u64` (last multi-shard deterministic epoch materialized in this checkpoint),
   - **`root_ptr: MerklePagePtr`** (`{ phys_page_id: u32, flags: u32, nonce_prefix_64: u64, gcm_tag: [u8; 16] }` — **root of the entire on-disk B+Tree Merkle DAG!**),
   - `free_bitmap_root_ptr: MerklePagePtr` (CoW root of the free-page allocator bitmap at `sb_epoch`),
   - `gcs_archived_lsn: u64` (last WAL LSN confirmed uploaded to GCS),
   - `sb_gcm_nonce: [u8; 12]` (`le32(boot_incarnation) || le64(sb_epoch)`), **`sb_gcm_tag: [u8; 16]`** (authenticating bytes `[0..4080)` as AAD/ciphertext under `shard_wal_key`).

2. **Tag-Chained Group-Commit `WalFrame` (`4 KiB × m`, `1 <= m <= 16`):**
   - Header (`48 B`, authenticated as **AES-128-GCM AAD**, kept cleartext only for LSN/magic framing):
     - `magic: [u8; 4] = *b"UWLF"`, `frame_4k_blocks: u16`, `shard_id: u16`,
     - `boot_incarnation: u32`, `frame_seq_in_boot: u32`,
     - **`start_lsn: u64`**, **`txn_count: u32`**, `payload_bytes: u32`,
     - **`prev_frame_gcm_tag: [u8; 16]`** (**Cryptographic Tag Chain**: binds `WalFrame[k]` to the exact ciphertext and AAD of `WalFrame[k - 1]`!).
   - Encrypted Payload (`[48 .. 4096*m - 16)`): Ciphertext of `txn_count` deterministic redo records (`Put`, `Delete`, `LedgerTransfer`, `CalvinEpochBatch`) encrypted via stitched `uws_aes128_ctr_ghash_stitched_*`.
   - Trailer (`16 B`): `frame_gcm_tag: [u8; 16]`.
   - **Why `prev_frame_gcm_tag` Chaining Is Essential for Multi-Frame Pipelining:** Even if up to `4` group-commit `WalFrame`s are pipelined in flight on the NVMe queue simultaneously and an abrupt power loss persists frame `L + 2` while dropping frame `L + 1` (an out-of-order subset crash), `WalFrame[L + 2].prev_frame_gcm_tag` will **fail to match** the stale wrap-around bytes at `L + 1`'s ring slot, **mathematically guaranteeing strict contiguous prefix recovery without log holes!**

3. **`16 KiB` Copy-on-Write Merkle `CoWBTreePage` (`4 × 4 KiB` Sectors):**
   - Unencrypted `32 B` AAD Header (`BTreePageAad`): `magic = *b"UWBP"`, `shard_id: u16`, `level: u8` (`0` = leaf, `1..=7` = internal), `flags: u8`, `key_count: u16`, `free_bytes: u16`, `phys_page_id: u32`, `boot_incarnation: u32`, `ckpt_seq_in_boot: u32`, `table_id: u16`, `_pad: [u8; 6]`.
   - Encrypted `16,336 B` Body (`[32 .. 16368)`):
     - *Internal Node (`level >= 1`):* Sorted separator keys + up to `256` **`32-byte` `MerklePagePtr` child descriptors** (`{ child_phys_page_id: u32, child_key_count: u16, child_level: u8, _pad: u8, child_nonce_prefix: u64, child_gcm_tag: [u8; 16] }`).
     - *Leaf Node (`level == 0`):* Slotted `u16` offset directory + sorted `(key_len, val_len, PrimaryKey, RowValue)` records (or fixed-stride `128 B` `LedgerAccount` / `StridedSecretRanges` slots for Tier-A2 value-secret tables).
   - Trailer (`16 B`, `[16368 .. 16384)`): `page_gcm_tag: [u8; 16]`.
   - **Full Storage Anti-Rollback & Anti-Swap Merkle Guarantee:** When reading `child` from `STORAGE_DMA_RX_VMA`, `decrypt_db_page_aead_ct` checks **both** that `AES-128-GCM` succeeds under `BTreePageAad { phys_page_id == ptr.child_phys_page_id, ... }` **and** `ct_eq_16(&page.gcm_tag, &ptr.child_gcm_tag)`! An untrusted cloud hypervisor, bit-rotted SSD, or compromised GCS bucket **cannot swap two valid pages, replay an older valid checkpoint's version of a child page, or tamper with a single bit** without failing verification up to the `Superblock` root!

---

### 4.4 Closing the Crash-Replay AEAD Nonce Hazard (`lemma_at_rest_aead_nonce_unique_across_crashes`)

> [!CAUTION]
> **The Subtle Fatal Flaw in Naive Encrypted Databases ("Crash-Replay Nonce Reuse"):**
> AES-128-GCM (`uws_aes128_ctr_ghash_stitched_aesni` / `_ce`) loses **both confidentiality and polynomial-MAC forgery resistance** if two distinct plaintexts are ever encrypted under the same `(key, 96-bit nonce)`.
>
> Suppose a database constructs page or WAL nonces purely from `(lsn)` or `(checkpoint_epoch, page_id)`:
> 1. Before a crash, Shard `c` encrypts dirty CoW page `page_id = 500` for `checkpoint_epoch = 12` (or pipelined WAL `lsn = 9001`) and submits the DMA write to the NVMe disk (or streams it to a host observer) **before** `Superblock(epoch = 12)` is `FUA`-committed.
> 2. GCE Spot preemption or power loss strikes! On reboot, `Superblock(epoch = 11)` (`lsn = 9000`) is the latest valid superblock.
> 3. After recovery, new client transactions arrive with *different* payloads, and the database again encrypts `checkpoint_epoch = 12, page_id = 500` (or `lsn = 9001`) under the **exact same 96-bit nonce**! An observer who captured disk sectors before and after the crash immediately recovers the GHASH key $H$ and can forge arbitrary database pages!

#### `uws-db` Two-Step Nonce Uniqueness Protocol & Verus Proof

`uws-db` eliminates crash-replay nonce reuse unconditionally—**without re-encrypting existing pages on reboot**:

1. **Mandatory Pre-Serve `boot_incarnation` Fence (`recover_shard`):**
   During shard boot recovery (`crates/db-wal/src/recovery.rs`), *before* `serve_loop` accepts any network packet or encrypts a single new `WalFrame` or `CoWBTreePage`:
   - Read both ping-pong superblocks (`Slot A` and `Slot B`), verify their `AES-128-GCM` tags, and let `b_prev = max(sb_a.boot_incarnation, sb_b.boot_incarnation)` (even if the higher-incarnation superblock belonged to an incomplete/older epoch, we take the **maximum valid `boot_incarnation` ever persisted**!).
   - Require `b_prev < u32::MAX` (4.29 billion reboots; fails closed to read-only export mode if saturated), set **`b_cur = b_prev + 1`**, replay the valid tag-chained WAL prefix into RAM, and write a fresh ping-pong `Superblock` recording `boot_incarnation = b_cur` with **`NVMe Write(FUA = 1)` + `NVMe Flush`**, waiting for hardware completion before entering `serve_loop`!

2. **Exact Bijective 96-Bit (`12 B`) Nonce Encodings (Domain-Separated `wal_aead_key` vs. `page_aead_key`):**
   - `wal_aead_key = HKDF-Expand-Label(shard_dek[c], "uws db wal v1", le16(c), 16)` (128-bit AES key):
     $$\text{nonce}_{\text{wal}}(b_{\text{cur}}, \text{kind}, \text{seq}) = \underbrace{\text{le32}(b_{\text{cur}})}_{4\text{ B}} \;\|\; \underbrace{\text{le64}((\text{kind} \ll 62) \mid \text{seq})}_{8\text{ B}}$$
     where `kind = 0` for `WalFrame` (`seq = frame_seq_in_boot < 2^{62}`) and `kind = 1` for `Superblock` (`seq = sb_epoch < 2^{62}`).
   - `page_aead_key = HKDF-Expand-Label(shard_dek[c], "uws db page v1", le16(c), 16)` (separate 128-bit AES key!):
     $$\text{nonce}_{\text{page}}(b_{\text{cur}}, \text{ckpt\_in\_boot}, \text{phys\_page\_id}) = \underbrace{\text{le32}(b_{\text{cur}})}_{4\text{ B}} \;\|\; \underbrace{\text{le32}(\text{ckpt\_in\_boot})}_{4\text{ B}} \;\|\; \underbrace{\text{le32}(\text{phys\_page\_id})}_{4\text{ B}}$$

```rust
/// Mechanized Verus theorem (`crates/db-wal/src/nonce_proof.rs`):
/// Across an arbitrary sequence of boots, arbitrary subset crashes (`spec_crash`), and arbitrary
/// steady-state WAL & CoW checkpoint operations, no two `encrypt_wal_or_sb_aead` calls ever share a
/// 96-bit nonce, and no two `encrypt_btree_page_aead` calls ever share a 96-bit nonce.
pub proof fn lemma_at_rest_aead_nonce_unique_across_crashes(
    history: CrashExecutionHistory,
    e1: int,
    e2: int,
)
    requires
        spec_valid_crash_history(history), // Enforces FUA superblock fence `b_cur = max_durable_b + 1` before any steady-state seal
        0 <= e1 < e2 < history.seal_events.len(),
        history.seal_events[e1].key_domain == history.seal_events[e2].key_domain,
    ensures
        history.seal_events[e1].nonce_96 != history.seal_events[e2].nonce_96,
{
    let ev1 = history.seal_events[e1];
    let ev2 = history.seal_events[e2];
    if ev1.boot_idx == ev2.boot_idx {
        // Same boot: `frame_seq_in_boot` / `sb_epoch` strictly increases for WAL/SB, and CoW
        // writes each `phys_page_id` at most once per `ckpt_in_boot`.
        lemma_intra_boot_seal_counter_strict(history, e1, e2);
    } else {
        // Distinct boots `boot1 < boot2`: before `boot2` entered `serve_loop` (and thus before `ev2`
        // could occur), `boot2` observed `boot1`'s FUA-durable `b_1` and FUA-persisted `b_2 >= b_1 + 1`.
        lemma_fua_boot_incarnation_monotonic(history, ev1.boot_idx, ev2.boot_idx);
        assert(ev1.boot_incarnation < ev2.boot_incarnation);
        lemma_le32_prefix_injective(ev1.boot_incarnation, ev2.boot_incarnation);
    }
}
```

---

### 4.5 Formal Crash-Consistency Disk Model & Verus Refinement Theorem (`theorem_wal_recovery_refines_abstract_kv`)

To prove **true crash consistency** (not just serialization round-trips), `crates/storage-io/src/crash_model.rs` and `crates/db-wal/src/recovery.rs` formalize the asynchronous reorderable block device and arbitrary power-loss transitions directly in Verus:

```rust
/// Asynchronous reorderable block device with 4 KiB atomic fail-safe sectors (`AWUPF >= 4 KiB`).
pub struct AbstractDisk {
    /// Durable 4 KiB sectors guaranteed to survive power loss / VM reset.
    pub durable: Map<u64, Seq<u8>>,
    /// Unflushed non-FUA 4 KiB sector writes currently buffered in the volatile drive/hypervisor cache.
    pub volatile_inflight: Seq<(u64, Seq<u8>)>,
}

/// Apply an arbitrary crash subset `persist_mask` during power loss or GCE Spot preemption:
/// any subset of `volatile_inflight` writes may hit media (in any relative order for distinct sectors,
/// or taking any subsequence per sector), while every `FUA == true` or pre-`Flush` write is already in `durable`.
pub open spec fn spec_crash(disk: AbstractDisk, persist_mask: Seq<bool>) -> Map<u64, Seq<u8>>
    decreases disk.volatile_inflight.len(),
{
    if disk.volatile_inflight.len() == 0 {
        disk.durable
    } else {
        let rest = AbstractDisk {
            durable: if persist_mask.len() > 0 && persist_mask[0] {
                let (sector_4k, bytes) = disk.volatile_inflight[0];
                disk.durable.insert(sector_4k, bytes)
            } else {
                disk.durable
            },
            volatile_inflight: disk.volatile_inflight.subrange(1, disk.volatile_inflight.len() as int),
        };
        let rest_mask = if persist_mask.len() > 0 {
            persist_mask.subrange(1, persist_mask.len() as int)
        } else {
            Seq::empty()
        };
        spec_crash(rest, rest_mask)
    }
}

/// Master Crash-Refinement Theorem (`crates/db-wal/src/recovery.rs`):
/// Proves that at EVERY step of normal execution and EVERY step of an in-progress CoW checkpoint,
/// for EVERY adversarial volatile-cache subset crash `persist_mask`:
/// 1. `recover_shard` deterministically succeeds without error;
/// 2. The recovered key-value / ledger state equals the exact committed abstract state for all
///    `FUA`-acknowledged WAL batches (`acknowledged_txns`), plus any suffix of in-flight `FUA`/pipelined
///    WAL frames whose contiguous cryptographic `prev_frame_gcm_tag` chain survived on media;
/// 3. Zero uncommitted (`No-Steal`), aborted, torn, or out-of-order transactions ever appear!
pub proof fn theorem_wal_recovery_refines_abstract_kv(
    st: ShardEngineState,
    disk: AbstractDisk,
    dek: ShardAeadKeys,
    persist_mask: Seq<bool>,
)
    requires
        st.wf_with_disk(disk, dek),
        // Key invariant maintained by CoW allocator + No-Steal buffer pool:
        // Every `(sector_4k, _)` in `disk.volatile_inflight` lies inside `st.free_sectors_at_last_sb`
        // (strictly disjoint from Slot A/B active superblock, active Merkle CoW tree, and live WAL prefix!).
        spec_volatile_writes_disjoint_from_committed_image(st, disk),
    ensures
        ({
            let crashed_media = spec_crash(disk, persist_mask);
            let recovered = spec_recover_shard(crashed_media, dek);
            &&& recovered.is_some()
            &&& exists|k: int|
                    st.durable_acked_batch_count() <= k <= st.submitted_wal_batches.len()
                    && #[trigger] recovered.unwrap()
                        == spec_apply_wal_batches(st.checkpointed_kv, st.submitted_wal_batches.subrange(0, k))
        });
```

---

### 4.6 Zero-Trust Encrypted WAL & Incremental CoW Snapshot Archival to Google Cloud Storage (GCS)

Local SSD NVMe on GCE (`c3-*-lssd`, `c4a-*-lssd`, `n2` scratch NVMe) offers `10–20×` higher IOPS and `5×` lower tail latency than network Persistent Disk, **and** GCE Spot VMs reduce compute spend by `60–91%`—provided the database survives Spot VM preemption or host-hardware failure with zero data loss.

`uws-db` reuses [`crates/gcp-codecs`](../crates/gcp-codecs) and `crates/kernel/src/client/`'s verified outbound TLS 1.3 client (`X25519MLKEM768` + `GTS Root R1/R4` X.509 validation against `storage.googleapis.com:443`) to stream **already-sealed `RP-DB-1` ciphertext** directly to a versioned GCS bucket (`gs://<project>-uws-db-archive/`):

1. **Zero Plaintext & Zero Key Exposure to GCS:** The archiver reads sealed `WalFrame`s and dirty CoW `16 KiB` `CoWBTreePage` ciphertexts *after* `RP-DB-1`, prepending a Vault-wrapped per-epoch manifest (`REQ_KIND_WRAP_GCS_BACKUP_KEY`). Even full read/write compromise of the GCS bucket reveals zero plaintext and cannot forge or roll back pages (rejected on restore by the `Superblock` Merkle root + `UWSTLS02`/Secret Manager `db_master_kek` anchor).
2. **Two Configurable Durability Modes (`DbGcsSyncPolicy`):**
   - `AsyncContinuous` *(default, `< 100 µs` NVMe commit latency)*: Background state machine uploads sealed WAL segments every `250 ms` or `1 MiB` and incremental CoW page deltas after each checkpoint; **polls GCE Metadata `GET /computeMetadata/v1/instance/preempted` every `1 s`** so on a **30-second Spot VM preemption notice**, `uws-db` immediately stops new writes (`503`), flushes the final WAL tail + `Superblock` to GCS (`< 400 ms`), updates Guest Attribute `uws/db_clean_preempt_lsn`, and halts cleanly with **`RPO = 0` (`0` transactions lost)!**
   - `SyncStrict` *(zero-disk / `e2-micro` ultra-durable financial mode)*: Holds `DbConnState::WaitGcsArchive` until `storage.googleapis.com` returns HTTP `200 OK` on the batched WAL object (`~8–15 ms` group-commit latency inside `us-central1`).
3. **Least-Privilege IAM Extension:** `uws-origin` SA receives resource-scoped `roles/storage.objectAdmin` strictly on `gs://<project>-uws-db-archive` + `roles/secretmanager.secretAccessor` on `uws-db-kek` (still **zero project-wide IAM roles**).

---

## 5. Lock-Free Single-Shard Execution & Deterministic Multi-Shard ACID Transactions (`crates/db-txn`)

### 5.1 Single-Shard Asynchronous Group-Commit Fast Path (Zero Blocking Spins in `serve_loop`)

Every table partition key routes in `O(1)` constant time to an owning shard core:
$$\text{owner\_shard}(\text{tenant\_id}, \text{table\_id}, \text{partition\_key}) = \text{siphash13\_ct}(K_{\text{route}}, \text{tenant\_id} \,\|\, \text{table\_id} \,\|\, \text{partition\_key}) \bmod N$$
where $K_{\text{route}}$ is the public `BootSeedPage` routing salt.

Crucially, **a shard core's `serve_loop` multiplexes `128` concurrent `TlsTcpConn` keep-alive connections and NEVER spins waiting for an NVMe read, an NVMe `FUA` WAL commit, or a peer shard's SPSC reply**. Instead, [`crates/net/src/pool.rs`](../crates/net/src/pool.rs)'s `ConnMeta` table is paired with a compact `16-byte` per-connection `DbConnSlot` (`128 × 16 B = 2,048 B` L1-resident) and `u64` `lo`/`hi` wakeup bitmasks:

```mermaid
stateDiagram-v2
  [*] --> IdleKeepAlive
  IdleKeepAlive --> ParseAndAuth: TLS 1.3 App Record Decrypted (RP-2 then RP-DB-2)
  ParseAndAuth --> ExecLocal: Single-Shard and owner == self
  ParseAndAuth --> WaitRemoteShard: Single-Shard and owner != self (STLR MESH_TX)
  ParseAndAuth --> WaitCalvinEpoch: Multi-Shard Txn (STLR MESH_TX Sequencer)

  ExecLocal --> EmitTlsResp: Read-Only Cache Hit (0 Disk I/O, under 2 us)
  ExecLocal --> WaitPageRead: Cold B+Tree Page Miss (NVMe Read SQE)
  WaitPageRead --> ExecLocal: CQ Read Complete + AES-GCM Merkle Verify

  ExecLocal --> WaitWalCommit: Read-Write Applied in RAM + Appended to WalGroupBuilder
  WaitWalCommit --> EmitTlsResp: Batch NVMe Write FUA CQE Observed (target_lsn <= durable_lsn)

  WaitRemoteShard --> EmitTlsResp: LDAR MESH_RX done_seq
  WaitCalvinEpoch --> EmitTlsResp: Calvin Epoch Executed + Local WAL FUA Complete
  EmitTlsResp --> IdleKeepAlive: encrypt_tls13_record (RP-1) to Virtio or gVNIC TX
```

- **Group-Commit Batching Efficiency:** During a single `serve_loop` poll pass across active connections, if `64` connections execute read-write transactions on Shard `c`, all `64` redo records coalesce into **one** `WalStagingArena` frame, encrypted in **one** stitched `AES-128-GCM` call (`RP-DB-1`) and persisted via **one** `NVMe Write(FUA = 1)` command (`64×` IOPS amplification: `10,000` NVMe `FUA` IOPS sustains **`640,000` ACID transactions/sec per shard!**).

---

### 5.2 Multi-Shard Serializable ACID via Deterministic Calvin / TigerBeetle Epoch Sequencing

Traditional distributed databases coordinate multi-partition transactions using **Two-Phase Locking (`2PL`) + Two-Phase Commit (`2PC`)**. In a zero-heap formally verified unikernel, `2PL + 2PC` has three fatal defects:
1. **Dynamic Deadlocks:** Concurrent transactions locking `(Account A, Account B)` vs. `(Account B, Account A)` deadlock, requiring cycle detection or randomized timeout aborts;
2. **Disk-Stall Lock Contention (`2PC` Prepare Barrier):** Shards hold exclusive row locks across **two** sequential NVMe `FUA` flushes (`Prepare` + `Commit`), collapsing throughput under hot-account contention;
3. **Coordinator Blocking Hazard:** Stalled `Prepare` votes complicate deterministic crash recovery.

`uws-db` eliminates **both `2PL` deadlocks and `2PC` disk-prepare stalls** using **Calvin Deterministic Epoch Sequencing** over the hardware-isolated `RW- -> R--` SPSC mesh:

```mermaid
sequenceDiagram
  participant C as "Gateway Core a (TlsTcpConn)"
  participant S0 as "Shard 0 Sequencer + Local Shard"
  participant S1 as "Shard 1 (Owns Debit Account A)"
  participant S2 as "Shard 2 (Owns Credit Account B)"

  C->>S0: "1. STLR MESH_TX[0]: MultiShardTxnManifest (keys={A@S1, B@S2})"
  S0->>S0: "2. Stamp CalvinEpochBatch (epoch=E, total order [T_1..T_m]) + Append to S0 WAL (FUA=1)"
  S0->>S1: "3a. STLR MESH_TX[1]: CalvinEpochBatch(E)"
  S0->>S2: "3b. STLR MESH_TX[2]: CalvinEpochBatch(E)"
  Note over S1,S2: "All shards step T_1..T_m in IDENTICAL deterministic order (0 deadlocks!)"
  S1->>S2: "4a. STLR MESH_TX[2]: CalvinReadPiece(E, T_i, A_ok=true, bal_ok=true) [~150 ns RAM]"
  S2->>S1: "4b. STLR MESH_TX[1]: CalvinReadPiece(E, T_i, B_ok=true, not_frozen=true) [~150 ns RAM]"
  Note over S1,S2: "Identical pure eval_txn_deterministic() -> Both commit T_i (or both abort T_i)!"
  S1->>S1: "5a. Apply Debit A + Group-Commit Epoch E to S1 NVMe WAL (1 FUA)"
  S2->>S2: "5b. Apply Credit B + Group-Commit Epoch E to S2 NVMe WAL (1 FUA)"
  S1->>C: "6. STLR MESH_TX[a]: Epoch E Txn T_i Result (after S0/S1/S2 durable_epoch >= E)"
```

#### Key Properties & Verus / M2 Invariants of the Calvin Sequencer
1. **Pre-Declared Bounded Read/Write Key Sets (`MAX_OPS_PER_TXN = 64`):** Every transaction submitted to the sequencer carries an explicit sorted `read_write_keys: BoundedArray<ShardKeyRef, 64>`. *(For queries whose write keys depend on an index lookup—e.g., "update user where `email = X`"—`crates/db-txn` runs Calvin's Optimistic Lock Location Prediction (`OLLP`): a lock-free local/remote read resolves `pk` and `expected_version_lsn`, and submits the deterministic `CAS`-guarded `TxnManifest` containing `pk`!)*
2. **Zero `2PC` `Prepare` Disk Flush:** Because Shard `0`'s `CalvinEpochBatch(E)` is already `FUA`-durable on Shard `0`'s WAL (and deterministically fixes the exact input batch for epoch `E`), participating shards exchange their `16 B` `CalvinReadPiece` precondition checks **purely in RAM over the SPSC mesh (`~150 ns`)** and evaluate the **exact same pure Verus-verified transition function** `eval_calvin_txn(manifest, pieces) -> TxnOutcome::{Commit(writes), Abort(reason)}`. No shard ever writes a `Prepare` record to disk; each shard writes only **one** `FUA` WAL batch per epoch!
3. **Deterministic Multi-Shard Crash Recovery:** Each shard `c` publishes its `durable_calvin_epoch` in its `MESH_TX` control header so the gateway core `a` emits the client's TLS 1.3 `200 OK` only once $\min_{p \in \text{participants}(T_i)} \text{durable\_calvin\_epoch}[p] \ge E$. If a crash interrupts epoch `E` after Shard `1` persisted `E` while Shard `2` was still in flight, post-reboot recovery reads Shard `0`'s durable `CalvinEpochBatch` log from $\min_c \text{recovered\_epoch}[c] + 1$ and deterministically re-executes the missing epoch across the mesh before opening `:443`!
4. **Compile-Time Loop Fuel (`M2` Termination & Latency Guarantee):**
   - `MAX_CALVIN_TXNS_PER_EPOCH = 32`, `MAX_OPS_PER_TXN = 64`, `MAX_BTREE_HEIGHT = 8`, `MAX_SCAN_ROWS = 256`.
   - Every loop in `db-wire`, `db-txn`, `db-btree`, `db-wal`, and `storage-io` has a **strict constant upper bound**, guaranteeing both acyclic/inductive `BlockCert` convergence in `ct-explorer` and bounded worst-case per-tick latency so NIC RX rings never drop packets under burst load.

---

## 6. Extending Post-Link Binary Proofs (M1, M2, M3) to a Stateful Database (`crates/x86-ct`, `crates/arm64-ct` & `crates/ct-contracts`)

### 6.1 Milestone M1 (`verify-ct`): New Inductive Binary Constant-Time Certificates (`[M1-93]..[M1-106]`)

All security-critical database authentication, key-derivation, AEAD page-sealing, and zeroization entry points are certified on the linked `BOOTX64.EFI` and `BOOTAA64.EFI` binaries via frozen `check_m1_cert_bundle` (`lemma_m1_cert_noninterference_all_public_inputs`):

| Cert ID | Symbol (`BOOTX64.EFI` / `BOOTAA64.EFI`) | Public Preconditions | Secret Inputs & Postconditions |
|---|---|---|---|
| **`[M1-93]`** | `uws_db_wire::authenticate_and_redact_db_auth_ct` | `1 <= req_len <= 16384`, disjoint `http_req_buf` & `expected_key` | All `http_req_buf` & token bytes; proves constant-time HMAC/Bearer check + **in-place zeroization of credential bytes** prior to `RP-DB-2`. |
| **`[M1-94]`** | `uws_db_wire::verify_hmac_api_token_ct` | Disjoint `64 B` token, `32 B` `auth_subkey`, public `now_unix: u64` | Token secret MAC & subkey bytes. |
| **`[M1-95]`** | `uws_db_wal::encrypt_db_page_aead` | `page_len == 16384`, disjoint `16 B` `page_key`, `12 B` `nonce`, `32 B` `aad`, `pt`, `out_ct` | Key & plaintext body bytes (dispatches to proved `4×`/`8×` stitched AES-128-GCM). |
| **`[M1-96]`** | `uws_db_wal::decrypt_db_page_aead_ct` | `page_len == 16384`, disjoint `16 B` `page_key`, `16 B` `expected_merkle_tag`, `in_ct`, `out_pt` | Key, ciphertext, and tag bytes; constant-time dual verification of GCM tag & parent `expected_merkle_tag`! |
| **`[M1-97]`** | `uws_db_wal::encrypt_wal_frame_aead` | `1 <= blocks_4k <= 16`, disjoint `16 B` `wal_key`, `48 B` `hdr_aad`, `pt`, `out_ct` | Key, `prev_frame_gcm_tag`, and redo plaintext bytes. |
| **`[M1-98]`** | `uws_db_wal::decrypt_wal_frame_aead_ct` | `1 <= blocks_4k <= 16`, disjoint `16 B` `wal_key`, `16 B` `expected_prev_tag`, `in_ct`, `out_pt` | Key and WAL payload bytes; constant-time `prev_frame_gcm_tag` chain check + GCM tag check. |
| **`[M1-99]`** | `uws_db_wal::derive_shard_aead_keys_ct` | `shard_id < 64`, `dek_epoch: u64`, disjoint `32 B` `master_kek` & `64 B` `out_slot` | `master_kek` & derived `ShardKeySlot` bytes (`HKDF-Expand-Label`). |
| **`[M1-100]`** | `uws_db_wal::derive_tenant_row_key_ct` | `tenant_id: u32`, disjoint `32 B` `tenant_kdf_subkey` & `16 B` `out_key` | Subkey & derived per-tenant AEAD key bytes. |
| **`[M1-101]`** | `uws_db_txn::siphash13_route_key_ct` | `key_len <= 128`, disjoint `16 B` `salt` & `key` | Key bytes (fixed-bound padded constant-time hash when keys contain sensitive IDs). |
| **`[M1-102]`** | `uws_db_btree::ct_cmp_fixed_key_32` | Disjoint `32 B` `k1`, `k2` | Constant-time 3-way lexicographic comparison `{-1, 0, +1}` with zero branches (`SBB`/`CSEL` cascade). |
| **`[M1-103]`–`[M1-106]`** | `{DbMasterKeyVault, ShardKeySlot, HotFrameHeader, TxnAuthCtx}::zeroize` | Struct buffers (`<= 2048 B` each) | Initial secret bytes + **machine-checked `Const(0)` binary postcondition on every byte at every `Ret`!** |

---

### 6.2 Milestone M2 (`verify-safety`): Why Conventional SQL Engines Fail Binary Verification—and How `uws-db` Certifies `0` Indirect Branches & `< 220 KiB` Stack

Frozen Theorem M2 ([`docs/design.md` §6.3](design.md#63-frozen-theorem-m2-steady-state-memory-safety-instruction-boundary-cfi-call-graph-acyclicity-and-512-kib-stack-bound), `lemma_m2_steady_state_safety_and_cfi`) enforces four non-negotiable binary properties across every instruction reachable from `run_network` / `frontend_db_serve_loop` / `pod_vault_worker_loop`:
1. Every memory load and store lies strictly inside `s0.mem_readable` / `s0.mem_writable` with zero 64-bit wraparound, under universally quantified adversarial DMA (`ExtStepInput.dma_writes` on all `is_dma == true` regions);
2. Every instruction and target starts a certified basic block with **zero indirect `JMP`/`CALL` (`BR`/`BLR`) instructions**;
3. The static function call graph is **strictly acyclic** (`spec_call_graph_acyclic`);
4. Worst-case `RSP` / `SP_EL0` usage (counting x86 `hlt` IRQ frames) never exceeds **`512 KiB`**.

Every conventional database architecture violates at least three of these four constraints:

| Conventional DB Pattern | Why It Fails `uws-x86-ct` / `uws-arm64-ct` M2 | `uws-db` Verified Replacement (`0` Indirect Branches, Acyclic, Bounded Stack) |
|---|---|---|
| **Recursive-Descent SQL / JSON Parser** (`parse_expr -> parse_subexpr -> parse_expr`) | Creates **cycles in the static call graph**, failing `spec_call_graph_acyclic` and making worst-case stack depth data-dependent! | **Iterative Pushdown / Pratt Table Parser** in `crates/db-wire`: uses an explicit fixed-capacity value stack `[JsonParseState; 16]` (`32 B`), **zero recursion**, bounded `16,384 B` single-pass cursor! |
| **Volcano Iterator Trees** (`Box<dyn PlanNode>::next()`, `fn(&Row) -> Datum` closures) | Compiles to **vtable indirect `CALL [rax + 0x10]` / `BLR x8`**, immediately rejected fail-closed by `!spec_inst_is_indirect_branch`! | **Flat Typed-Opcode Bytecode VM (`#[repr(u8)] enum DbOp`, `16` opcodes)** compiled with `-C jump-tables=no`: LLVM lowers `match op` into a 4-level balanced binary `CMP`+`Jcc` tree (**`0` indirect branches**, `<= 4` direct branches/op)! |
| **Query Expression JIT** (LLVM / Cranelift / BPF codegen) | Requires writable-then-executable pages, violating **global `W^X`** (`SCTLR_EL1.WXN = 1` and `!(tr.writable && tr.executable)`). | Static vectorized tuple predicates (`Eq`, `Lt`, `Le`, `Between`, `PrefixMatch`, `AddOverflowChecked`) operating directly on validated slice bounds. |
| **Recursive B+Tree Split / Merge & Stack-Local `16 KiB` Page Buffers** | `8` recursive stack frames × `16 KiB` page buffer = `128+ KiB` stack spike + cyclic call graph! | **Iterative `for level in 0..MAX_BTREE_HEIGHT` Descent & Bottom-Up Split Loop** storing its 8-entry path cursor and `16 KiB` CoW split staging buffers in **`SHARD_ARENA_VMA.split_scratch` (`BufferRw`)**! Total `db-btree` + `db-txn` stack footprint stays **`< 28 KiB`**, preserving **`> 320 KiB` stack headroom** out of `512 KiB`! |
| **Trusting On-Disk / Wire Offsets** (e.g. `slotted_page[dir[i]]` without runtime check) | Because `STORAGE_DMA_RX_VMA`, `STORAGE_CQ_VMA`, and `MESH_RX_VMA` carry **`is_dma = true` (`0` `RegionValInv` invariants)**, any unchecked offset produces an unbounded symbolic address rejected by M2! | Every page load from `STORAGE_DMA_RX_VMA` or `CiphertextPool` runs Verus-verified `validate_btree_page_directory(&page)` (with `ct_barrier_usize` bounds guards keeping symbolic index expressions affine for `ct-explorer`). |

---

### 6.3 Milestone M3 (`verify-secrecy`): Two-Tier Secrecy Architecture, `RP-DB-1..RP-DB-3` & Bounded `#NMI` Scrubbing

Extending whole-image M3 binary non-interference (`lemma_m3_steady_state_secrecy_modulo_releases`) from a read-only `.rdata` web server to a mutable multi-tenant database requires a crystal-clear formal distinction between **Tier A (Cryptographic Key, Credential & Confidential-Value Secrecy against Network/Disk Sinks)** and **Tier B (Cross-Tenant Row/Shard Data Isolation)**.

#### New Attacker-Visible Sinks (`M3_SINK_REGIONS` Extension)
In `uws-db`, **raw block storage and cross-shard public control rings are untrusted external sinks (`is_sink = true`)**—the unikernel assumes an attacker may inspect raw NVMe/PD snapshots, QEMU disk images, or GCS objects at any step:
- `STORAGE_DMA_TX_VMA` (`4 MiB`, `is_sink = true, is_dma = false`): Outbound NVMe / Virtio-Blk write staging pool (**must receive ONLY post-`RP-DB-1` ciphertext!**).
- `STORAGE_SQ_VMA` (`128 KiB`, `is_sink = true, is_dma = false`): NVMe `SQ` / Virtio descriptors & `PRP2` lists (public LBA/DMA addresses only).
- `MMIO_STORAGE_DB_BASE` (`4 KiB`, `is_sink = true, is_dma = false`): Storage doorbell writes (public queue tail/head indices only).
- `MESH_TX_BASE` (`is_sink = true` on `MeshChanCtrl` public headers; payload pages typed per Tier A/B below).

#### Tier A: Cryptographic Key, Auth-Credential & Value-Column Non-Interference (`2-Point {Public, Secret}` Lattice)

In `uws-x86-ct` / `uws-arm64-ct`, `SpecObs` exposes **every branch condition (`rip`, `next_rip`) and every memory address (`mem_read`, `mem_write`)** to prevent timing and cache-line side channels. During an `O(log N)` B+Tree search, the CPU necessarily branches on `cmp(search_key, separator_key)` and computes child frame addresses `HotPlaintextWindow + frame_id * 16384`. Therefore, `uws-db` provides two exact Tier-A M3 profiles selectable per table:

1. **Tier A1 (Keys & Auth Credentials `Secret`; Structural & Row Data `Public` in RAM, Encrypted at Rest on Disk/GCS):**
   - `Secret` inventory: All 20 existing `uws` secrets (`cert_priv`, `stek_master_seed`, `LIVE_DRBG`, per-connection TLS keys, `X-Origin-Verify`) **plus** `db_master_kek`, `auth_hmac_root_key`, `ShardKeySlot` (`wal_aead_key`, `page_aead_key`, `tenant_kdf_key`), and unredacted inbound `Authorization` / session tokens in `http_req_buf`.
   - **Proved M3 Guarantee:** No TLS private key, master KEK, shard DEK, auth root key, or client bearer secret can **ever** leak to `BUFFERS.tx`, `STORAGE_DMA_TX_VMA` (disk!), `COM1`/`PL011` serial logs, or timing/cache addresses!

2. **Tier A2 (Confidential Value Columns `Secret` in RAM via `RegionDefault::StridedSecretRanges`, Encrypted at Rest via `RP-DB-1`):**
   - Leverages `uws-x86-ct`'s already-verified **`RegionDefault::StridedSecretRanges`** ([`crates/x86-ct/src/symbolic/domain/regions.rs`](../crates/x86-ct/src/symbolic/domain/regions.rs#L57-L65))!
   - Fixed-stride leaf pages inside `HotPlaintextWindow` (`stride = 256 B` or `512 B` per record slot) classify `[0 .. key_meta_end)` (page header, slot directory, and primary index key) as `PubUnknown`—allowing full-speed `O(log N)` binary search and pointer traversal with `Public` `SpecObs`—while classifying **`[key_meta_end .. stride)` (sensitive value payload: PII, session CSRF secrets, encrypted notes, balances)** as **`Secret` in RAM**!
   - Secret value columns are manipulated exclusively via branchless constant-time moves/arithmetic (never branched on, never used as array indices) and can exit RAM **solely** through three audited steady-state release points (`RP-DB-1..RP-DB-3`, added alongside `RP-1..RP-8` in [`crates/ct-contracts/src/secrecy_policy.rs`](../crates/ct-contracts/src/secrecy_policy.rs)):

| Release ID | Anchor Symbol | Trigger & Shape (`ReleaseWhat`) | Exact Declassified Quantity & Security Justification |
|---|---|---|---|
| **`RP-DB-1`** | `encrypt_db_page_aead` & `encrypt_wal_frame_aead` | `CalleeSingleRet`, `MemSlice { max_len: 65536 }` | Releases **only** the post-AES-128-GCM ciphertext + 16-byte authentication tag (`BTreePage` `16,384 B` or `WalFrame` `<= 65,536 B`) under a Verus-proved unique 96-bit `(boot_incarnation, ...)` nonce, permitting copy/DMA to `STORAGE_DMA_TX_VMA` and GCS archival (exact storage analog of TLS `RP-1`). |
| **`RP-DB-2`** | `authenticate_and_redact_db_auth_ct` | `BarrierCallSite` (`ct_release_u64` + `ct_release_slice`, `max_len: 16384`) | After constant-time token verification and **proved in-place zeroization** of `Authorization` / credential fields in `http_req_buf`, releases `(auth_ok: bool, auth_tenant_id: u32, role_mask: u32)` and the redacted public RPC command/key bytes (exact database analog of `X-Origin-Verify` `RP-2s`). |
| **`RP-DB-3`** | `decrypt_db_page_aead_ct` & `decrypt_wal_frame_aead_ct` | `BarrierCallSite` (`ct_release_bool` + public header prefix `max_len: 64`) | Releases the 1-bit dual AEAD + Merkle-parent tag verification `ok: bool` and authenticated public structural header (`key_count`, `level`, public index keys) while **keeping `StridedSecretRanges` value columns tainted `Secret`** in `HotPlaintextWindow` (exact analog of `decrypt_tls13_record_ct` `RP-2(a)`). |

---

#### Tier B: Multi-Tenant Row & Shard Isolation (`Tenant A` Cannot Leak to `Tenant B`)

Why is a single 2-point `{Public, Secret}` lattice insufficient *by itself* to prove cross-tenant database isolation on a shared shard?
- Under `{Public, Secret}`, if Tenant A's secret row value (`Secret`) and Tenant B's secret row value (`Secret`) coexist in the same shard's `HotPlaintextWindow`, both carry the same label `AbsByte::Secret`. When `encrypt_tls13_record` fires **`RP-1`** to send an HTTPS response to Tenant B, a 2-point lattice checks that the plaintext was encrypted under *the active connection's TLS key*, **not** whether the plaintext bytes originated from Tenant B's rows rather than Tenant A's rows!

`uws-db` solves Tier B cleanly at two complementary assurance levels:

1. **Tier B1 — Hardware-MMU Shard-per-Tenant + Cryptographic Per-Tenant AEAD Row Sealing (Zero Changes to `uws-x86-ct`!):**
   - **Dedicated-Shard Tenants:** High-security tenants pinned to disjoint shards `c_A != c_B` have **hardware-MMU isolation** (`theorem_smp_shard_mesh_isolation` `(M-4)`): `CR3[c_B]` maps zero physical frames of `CR3[c_A]`'s `SHARD_ARENA_VMA` or `STORAGE_DMA_*`!
   - **Shared-Shard Multi-Tenancy via Per-Tenant Row Subkeys:** Within a shared shard, confidential value columns are additionally sealed under `tenant_row_key = HKDF-Expand-Label(tenant_kdf_key, "uws tenant row", le32(auth_tenant_id), 16)`, where `auth_tenant_id` comes **exclusively** from `RP-DB-2`'s verified client token (`authenticate_and_redact_db_auth_ct`), and `PrimaryKey` carries `be32(auth_tenant_id)` in bytes `[0..4]` as AAD! Even a hypothetical B+Tree range-scan bug returning an adjacent row from `tenant_id' != auth_tenant_id` fails AEAD tag verification (`None`) before reaching `RP-1`!

2. **Tier B2 — Source-Level Verus Tenant-Prefix Theorem + Optional Parameterized `AbsByte::SecretDomain(SymNode)` Binary Relational Proof:**
   - **Source-Level Verus Proof (`crates/db-txn/src/tenant_isolation.rs`):** Every `TxnPlan` constructor takes `ctx: VerifiedTenantCtx` (constructible solely by `authenticate_and_redact_db_auth_ct`) and prepends `ctx.tenant_id` to every `Get`, `Put`, `Delete`, `ScanRange` (`[tenant_id || start .. tenant_id || end)`), and `LedgerTransfer` lookup. `theorem_txn_reads_and_mutates_only_authenticated_tenant` proves that for any two database states `db1, db2` agreeing on `tenant_id == T`'s keyspace (`forall|k| spec_key_tenant(k) == T ==> db1[k] == db2[k]`), executing any `TxnPlan` under `VerifiedTenantCtx(T)` produces **bit-identical return payloads and bit-identical mutations**, completely independent of every other tenant `T' != T`!
   - **Binary-Level `SecretDomain` Extension (Phase D4 Stretch):** Generalizing `AbsByte::Secret` (`1` bit) in `uws-x86-ct` / `uws-arm64-ct` to `AbsByte::SecretDomain(DomainTag)` (`DomainTag::VaultMaster`, `DomainTag::ConnAuth(conn_idx)`, `DomainTag::TenantData(tenant_sym_node)`) enforces at `RP-1` (`encrypt_tls13_record`) that `plaintext_domain in {Public, TenantData(conn.auth_tenant_node)}`, discharging end-to-end multi-tenant non-interference directly on machine code!

---

#### Bounded, Machine-Code-Verified `#NMI` & `SGI 0` Fault/Panic Scrubbing (`scrub_live_secrets`)

On a `32 GiB` Tier-2 VM, zeroing `32 GiB` of DRAM inside an `#NMI` exception handler would take `~1.3 seconds` and exceed `SCRUB_DEFAULT_MAX_STEPS = 12_000_000` in [`crates/ct-contracts/src/fault_handoff.rs`](../crates/ct-contracts/src/fault_handoff.rs#L51). `uws-db`'s **`ShardKeySlot` + `16 MiB` `HotPlaintextWindow` + `CiphertextPool`** split solves this with exact mathematical precision:

1. **What Is Already Ciphertext in RAM (Needs Zero Scrubbing):** `CiphertextPool` (`44 MiB .. 31.95 GiB`), `STORAGE_DMA_TX_VMA` (`4 MiB`), and `STORAGE_DMA_RX_VMA` (`4 MiB`) hold **exclusively AES-128-GCM ciphertext**. Once `ShardKeySlot` and `DbMasterKeyVault` are zeroed, every cached ciphertext frame in RAM and on NVMe is cryptographically erased (`128-bit` AES-GCM security).
2. **What `scrub_live_secrets()` Volatile-Zeroizes on Every Core (`< 1.5 ms` Wall Clock, Fixed Loop Count):**
   - **On Vault Core (`POD_VAULT_SCRUB_ROLE == 2`):** Zeroes `LIVE_TLS_CFG` (`DbMasterKeyVault`: `cert_priv`, `stek_master_seed`, `origin_verify_token`, **`db_master_kek`**, **`auth_hmac_root_key`**), `LIVE_DRBG`, and `VAULT_TX_SEC[0..N]` (`< 150 KiB`, `< 15 µs`).
   - **On Shard+Frontend Cores (`POD_VAULT_SCRUB_ROLE == 1` or Default SMP):** Zeroes `LIVE_NET.{isn_secret, tls}` (`5.34 MiB`), `LIVE_DRBG` (`48 B`), `BUDDY_TX_SEC` (`8 KiB`), **`SHARD_ARENA_VMA.ShardKeySlot` (`64 KiB`)**, **`WalStagingArena` (`2..16 MiB`)**, **`CoWSplitScratch` (`2..16 MiB`)**, and **`HotPlaintextWindow` (`16 MiB`)**!
   - Using 64-bit/128-bit volatile zeroing stores (`write_volatile::<u64>`), `32 MiB` is `4,194,304` `u64` stores (`~1.2 ms` at `25 GB/s`, verified inductively by M2 `check_m2_bundle` + zeroed-memory exit postcondition on `uws_cpu_exception_handler` on `16 KiB` `IST1`/`SP_EL1` and `panic_claim_and_scrub`) before hardware reset (`0xCF9` / `PSCI_SYSTEM_RESET`). For physical host-DRAM defense-in-depth, Tier 1/2 OpenTofu additionally enables GCE Confidential VM (`AMD SEV-SNP` / `Intel TDX`) per-VM hardware memory encryption.

---

## 7. Staged Resumable Implementation Roadmap (`D1.1`..`D4.4`)

Every checkpoint below keeps all existing `uws` `x86_64` (and `aarch64`) Verus, M1/M2/M3, fuzz, and QEMU E2E gates **100% green**, with strictly disjoint file ownership across parallelizable checkpoints inside each phase.

```mermaid
flowchart LR
  subgraph PD1["Phase D1: Verified Block I/O & Storage MMU"]
    D11["D1.1: crates/storage-io Verus NVMe + Virtio-Blk/Scsi + Crash Spec"] --> D13["D1.3: Kernel Storage Drivers + QEMU NVMe/Virtio Harness"]
    D12["D1.2: crates/mmu 0x1_6000_8000 DB MMIO + 0x2_0000_0000 Shard Arena"] --> D13
    D13 --> D14["D1.4: Adversarial CQE/Used-Ring Fuzz & Fault-Injection Gate"]
  end

  subgraph PD2["Phase D2: Single-Shard Encrypted WAL, CoW B+Tree & Crash Proof"]
    D21["D2.1: crates/db-wal Superblocks + Stitched AEAD + Nonce Proof"] --> D23["D2.3: Verus Crash-Refinement Proof + 100k Power-Loss Fuzzer"]
    D22["D2.2: crates/db-btree 16 KiB CoW Merkle B+Tree + CiphertextPool"] --> D23
    D23 --> D24["D2.4: Non-Blocking serve_loop Async Group-Commit Fast Path"]
  end

  subgraph PD3["Phase D3: N-Core SPSC Mesh, Calvin ACID & Pod-Vault KEK/DEK"]
    D31["D3.1: crates/mmu N-Core RW- to R-- Mesh + 2 MiB Hugepage Proof"] --> D33["D3.3: Calvin Deterministic Multi-Shard Sequencer (0 2PL/2PC)"]
    D32["D3.2: crates/db-txn Typed-Opcode VM + Ledger Conservation Proof"] --> D33
    D33 --> D34["D3.4: --features pod-vault DbMasterKeyVault KEK/DEK Isolation"]
  end

  subgraph PD4["Phase D4: Wire RPC, Encrypted GCS Backup, M1-M3 & Benchmarks"]
    D41["D4.1: crates/db-wire CT Auth/Redact (RP-DB-2) + JSON/Binary RPC"] --> D43["D4.3: Full BOOTX64/BOOTAA64 M1, M2, M3 + NMI Scrub Proofs"]
    D42["D4.2: Outbound TLS 1.3 GCS Ciphertext Archiver + Spot Preempt Flush"] --> D43
    D43 --> D44["D4.4: OpenTofu Multi-Tier GCE + YCSB/TPC-C/TigerBeetle Bench"]
  end

  D14 --> D21
  D14 --> D22
  D24 --> D32
  D34 --> D41
  D34 --> D42
```

### 7.1 Detailed 16-Checkpoint Execution & Verification Ledger (`D1.1`..`D4.4`)

| ID | Depends On | Files Owned (Strict Disjointness) | Concrete Engineering Deliverable | Primary Verification Gate(s) |
|---|---|---|---|---|
| **`D1.1`** | — | `crates/storage-io/**`, `Cargo.toml`, `.github/workflows/ci.yml` (`verus-crates`) | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume` `crates/storage-io`: `NvmeSqe`/`NvmeCqe`, `build_nvme_rw_plan` (`PRP1`/`PRP2` `256 B` non-crossing lists, LBA shard partition bounds, `FUA`), bijective `classify_nvme_cqe` (`cid <-> (slot, gen)`), 3-descriptor `VirtioBlk` & 4-opcode `VirtioScsiFixed` (`0x88`/`0x8A`/`0x91`/`0x9E`) builders, and `AbstractDisk` `spec_crash`. | `(cd crates/storage-io && ../../.tools/verus/cargo-verus verus verify)` && `cargo test -p uws-storage-io` |
| **`D1.2`** | — | `crates/mmu/src/{walk.rs,builder.rs,storage.rs}`, `crates/kernel/src/{mmu.rs,smp.rs}` | Add `MMIO_STORAGE_DB_BASE` (`0x1_6000_8000`), `MMIO_STORAGE_ISR_BASE` (`0x1_6000_9000`), and per-core `0x2_0000_0000+` (`STORAGE_{SQ,CQ,DMA_TX,DMA_RX}_VMA` + `64 MiB` 4 KiB-leaf `SHARD_ARENA_VMA`) mappings + `BootFrameAlloc` `> 4 GiB` extent allocator. | `(cd crates/mmu && ../../.tools/verus/cargo-verus verus verify)` && `cargo test -p uws-mmu` |
| **`D1.3`** | `D1.1`, `D1.2` | `crates/kernel/src/storage/{mod.rs,nvme.rs,virtio_blk.rs,virtio_scsi.rs}`, `crates/kernel/src/self_test.rs`, `xtask/src/qemu.rs` | Zero-heap kernel block drivers: boot-only NVMe `AdminQ` setup + post-init `BAR0 + 0x0000` unmap, per-core 1:1 `IO SQ[c+1]/CQ[c+1]` + MSI-X, static `BlockDevice` enum (`0` indirect branches), and QEMU `-device nvme,queues=4` + `-device virtio-blk-pci` + `-device virtio-scsi-pci` boot read/write/`FUA` self-tests. | `cargo xtask qemu --release --test --storage=nvme --smp=2` && `cargo xtask qemu --release --test --storage=virtio-blk` |
| **`D1.4`** | `D1.3` | `xtask/src/fuzz.rs`, `crates/storage-io/tests/**` | Adversarial `is_dma = true` completion ring fuzzers (`fuzz-nvme-cqe`, `fuzz-virtio-blk-used`) testing corrupt `cid`, duplicate completions, `sq_head >= qsize`, phase flips, and device error statuses (`SCT`/`SC`). | `cargo xtask fuzz --target nvme-cqe --runs 250000` |
| **`D2.1`** | `D1.4` | `crates/db-wal/**`, `Cargo.toml`, `.github/workflows/ci.yml` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume` `crates/db-wal`: dual `4 KiB` ping-pong `ShardSuperblock`, `prev_frame_gcm_tag`-chained circular `WalFrame` codec, stitched `AES-128-GCM` page/frame sealers (`encrypt_db_page_aead`, `decrypt_db_page_aead_ct`), and mechanized `lemma_at_rest_aead_nonce_unique_across_crashes` (`boot_incarnation` `FUA` fence). | `(cd crates/db-wal && ../../.tools/verus/cargo-verus verus verify)` && `cargo test -p uws-db-wal` |
| **`D2.2`** | `D1.4` | `crates/db-btree/**`, `Cargo.toml`, `.github/workflows/ci.yml` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume` `crates/db-btree`: iterative `16 KiB` Copy-on-Write Merkle B+Tree (`MAX_BTREE_HEIGHT = 8`, `0` recursion, `32 B` `MerklePagePtr` parent-tag verification), CoW epoch free-page bitmap allocator, and SIEVE `16 MiB` `HotPlaintextWindow` + multi-GiB `CiphertextPool`. | `(cd crates/db-btree && ../../.tools/verus/cargo-verus verus verify)` && `cargo test -p uws-db-btree` |
| **`D2.3`** | `D2.1`, `D2.2` | `crates/db-wal/src/recovery.rs`, `crates/db-wal/tests/crash_sim.rs` | Mechanized Verus proof of **`theorem_wal_recovery_refines_abstract_kv`** over `spec_crash(disk, persist_mask)` + deterministic host power-loss simulator injecting `100,000+` randomized subset crashes mid-WAL-pipeline and mid-CoW-checkpoint, asserting bit-exact state equivalence against an oracle `BTreeMap`. | `(cd crates/db-wal && ../../.tools/verus/cargo-verus verus focus -- --verify-module recovery)` && `cargo test --release -p uws-db-wal -- crash_sim_100k` |
| **`D2.4`** | `D2.3` | `crates/net/src/{pool.rs,tls_conn.rs}`, `crates/kernel/src/serve.rs` | Integrate single-shard non-blocking `DbConnState` (`WaitPageRead`, `WaitWalCommit`) and `u64` `lo`/`hi` bitmask group-commit wakeup into `serve_loop` (`0` spins, full concurrent `.rdata` + DB keep-alive serving). | `cargo xtask qemu --release --test --storage=nvme --db-self-test` |
| **`D3.1`** | `D1.2` | `crates/mmu/src/{mesh.rs,smp.rs}`, `crates/kernel/src/smp.rs` | `N`-core (`1..=64`) unidirectional `RW- -> R--` SPSC crossbar (`MESH_TX_BASE = 0x1_7000_0000`, `MESH_RX_BASE = 0x1_7100_0000`, `64 KiB` guard gaps), Verus proof of **`theorem_smp_shard_mesh_isolation`** + runtime `verify_shard_mesh_isolated_exec`, and verified `2 MiB` `PTE_PS` hugepage option for `4–32 GiB` `SHARD_ARENA_VMA`. | `(cd crates/mmu && ../../.tools/verus/cargo-verus verus verify)` && `cargo test -p uws-mmu -- mesh_isolation` |
| **`D3.2`** | `D2.4`, `D3.1` | `crates/db-txn/src/{lib.rs,vm.rs,ledger.rs,tenant_isolation.rs}` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume` `crates/db-txn`: bounded-fuel (`MAX_OPS_PER_TXN = 64`) 16-opcode flat VM (`0` indirect branches), cross-core single-shard SPSC forwarding, `theorem_txn_reads_and_mutates_only_authenticated_tenant`, and double-entry `lemma_ledger_batch_conserves_net_balance`. | `(cd crates/db-txn && ../../.tools/verus/cargo-verus verus verify)` && `cargo test -p uws-db-txn` |
| **`D3.3`** | `D3.2` | `crates/db-txn/src/calvin.rs`, `crates/kernel/src/serve.rs` | Deterministic Calvin epoch batch sequencer (`CalvinEpochBatch` stamped on Shard `0`, deadlock-free total reservation order, in-RAM `16 B` `CalvinReadPiece` mesh exchange with `0` `2PC` disk-prepare stalls, deterministic multi-shard crash recovery replay). | `cargo test --release -p uws-db-txn -- calvin_multishard_crash_matrix` && `cargo xtask qemu --release --test --smp=4 --storage=nvme` |
| **`D3.4`** | `D3.3` | `crates/tls/src/key_vault.rs`, `crates/mmu/src/smp.rs`, `crates/kernel/src/{serve.rs,smp.rs,client/secret_manager.rs}` | `--features pod-vault` `N`-Shard + `1`-Vault topology: `DbMasterKeyVault` (`db_master_kek` from Secret Manager `uws-db-kek` + `auth_hmac_root_key`) isolated to Vault `CR3[N]`, zero NIC/Storage/Shard mappings in Vault (`theorem_smp_db_vault_isolation`), and `REQ_KIND_DERIVE_SHARD_DEK` / `REQ_KIND_VERIFY_DB_TOKEN` / `REQ_KIND_WRAP_GCS_BACKUP_KEY`. | `cargo xtask qemu --release --test --smp=4 --pod-vault --storage=nvme` |
| **`D4.1`** | `D3.4` | `crates/http/src/parse.rs`, `crates/db-wire/**` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`assume` `crates/db-wire`: HTTP/1.1 `POST /db/v1/{txn,query}` framing, constant-time Bearer/HMAC auth & in-place credential redaction (`authenticate_and_redact_db_auth_ct`, `RP-DB-2`), iterative Pratt JSON-RPC & zero-copy binary RPC codecs (`0` recursion), multiplexed with static `.rdata` `UWSC` on `:443`. | `(cd crates/db-wire && ../../.tools/verus/cargo-verus verus verify)` && `cargo test -p uws-db-wire` |
| **`D4.2`** | `D3.4` | `crates/gcp-codecs/src/gcs.rs`, `crates/kernel/src/client/gcs_archive.rs` | Verified GCS upload/download HTTP/JSON codecs + outbound TLS 1.3 `storage.googleapis.com:443` background encrypted WAL & incremental CoW snapshot streamer, cold-boot GCS auto-restore, and 1-second GCE Metadata `preempted` Spot VM clean-flush hook (`RPO = 0`). | `(cd crates/gcp-codecs && ../../.tools/verus/cargo-verus verus verify)` && `cargo xtask test-e2e --scenario gcs-backup-restore` |
| **`D4.3`** | `D4.1`, `D4.2` | `crates/ct-dag/src/pe.rs`, `crates/ct-contracts/src/{leaf_ct.rs,boundaries/**,steady_state.rs,secrecy_policy.rs,fault_handoff.rs}`, `crates/ct-contracts/tests/**` | Full post-link `BOOTX64.EFI` (& `BOOTAA64.EFI`) **M1 (`[M1-93]..[M1-106]`)**, **M2 (`0` indirect branches, `< 220 KiB` stack, untrusted `STORAGE_CQ`/`STORAGE_DMA_RX` `is_dma = true`)**, **M3 (`STORAGE_DMA_TX` `is_sink = true`, `RP-DB-1..3`, `StridedSecretRanges` Tier-A2 value secrecy, default SMP + dual-root `--pod-vault`)**, and `< 1.5 ms` `#NMI` `HotPlaintextWindow` + `ShardKeySlot` `scrub_live_secrets()` proof + fail-closed negative tests (asserting unencrypted write to `STORAGE_DMA_TX` is rejected!). | `cargo xtask verify-ct` && `cargo xtask verify-safety` && `cargo xtask verify-secrecy` && `cargo xtask verify-safety --pod-vault` && `cargo xtask verify-secrecy --pod-vault` && `cargo test --release -p uws-ct-contracts --all-features` |
| **`D4.4`** | `D4.3` | `infra/{origin.tf,variables.tf,db_storage.tf}`, `scripts/bench-db.sh` | OpenTofu multi-tier storage & GCS archive provisioning (`e2-micro` + `pd-balanced`, `c4a-standard-4` + `hyperdisk-balanced`, `c3`/`c4a-lssd` + Titanium Local SSD NVMe + `uws-db-kek` Secret Manager + Spot VM toggle, preserving `uws-budget-guard` / `uws-cert-renewer` / `uws-watchdog`) and reproducible GCE benchmark harness (**YCSB-A/B/C**, **TPC-C-lite**, and **TigerBeetle-1M-Transfers**) against PostgreSQL 17, SQLite-WAL, and Redis 7 on identical GCE silicon. | `infra/tofu.sh validate` && `cargo xtask ci` |

---

### 7.2 Target GCE Performance Envelope & Benchmark Comparison Harness (`D4.4`)

Because `uws-db` eliminates **every** OS kernel boundary between the NIC wire, TLS 1.3 `X25519MLKEM768` termination, `O(log N)` CoW B+Tree lookup, stitched `AES-128-GCM` page encryption, and PCIe NVMe `SQ[c]`/`CQ[c]` submission—with zero syscalls, zero user/kernel `CR3`/KPTI switches, zero `epoll`/`io_uring` fd table lookups, zero mutexes, and zero dynamic heap allocations—projected steady-state throughput and tail latency on identical GCE instances are:

| Workload (Over Full TLS 1.3 `:443` Keep-Alive!) | Tier 0: `e2-micro` (`2` Shared vCPUs, `pd-balanced`) | Tier 1: `c4a-standard-4` (`3` Shards + `1` Vault, `hyperdisk-balanced`) | Tier 2: `c4a-standard-16-lssd` / `c3-standard-22-lssd` (`15–21` Shards + `1` Vault, Titanium Local SSD NVMe) | Baseline Comparison on Identical Tier-2 Hardware (Linux + TLS Proxy + Engine) |
|---|---|---|---|---|
| **YCSB-C (`100%` Point Read, Working Set in `CiphertextPool` / `HotPlaintextWindow`)** | `~65,000` req/s (`p99 < 0.8 ms`) | `~420,000` req/s (`p99 < 220 µs`) | **`2,400,000+` req/s** (`p99 < 140 µs`, `0` disk I/O, linear `N`-core scaling) | **PostgreSQL 17 + Envoy TLS:** `~380k` qps (`p99 ~ 1.4 ms`)<br>**Redis 7 Cluster + TLS:** `~1.1M` ops/s (`0` durability / `0` proofs) |
| **YCSB-A (`50%` Read / `50%` Update, Durable `FUA` Group-Commit + At-Rest AES-128-GCM)** | `~18,000` txn/s (`p99 < 4.5 ms`, PD IOPS-bound) | `~190,000` txn/s (`p99 < 650 µs`) | **`1,150,000+` ACID txn/s** (`p99 < 280 µs`, `64`-way group-commit across `15` NVMe `IO SQ`s) | **PostgreSQL 17 (`synchronous_commit=on`, LUKS):** `~95k` txn/s (`p99 ~ 3.8 ms`)<br>**SQLite-WAL (single-writer lock!):** `~35k` txn/s |
| **Double-Entry Ledger (`90%` Single-Shard + `10%` Calvin Cross-Shard Serializable Transfers)** | `~14,000` xfer/s | `~160,000` xfer/s (`p99 < 800 µs`) | **`900,000+` ACID xfer/s** (`p99 < 450 µs`, `0` deadlocks, `0` `2PC` disk-prepare stalls) | **PostgreSQL 17 (`SERIALIZABLE` 2-account update):** `~42k` xfer/s (heavy serialization retry aborts under hot accounts) |
| **Formal Machine-Checked Assurance** | **Verus Source + Post-Link `BOOTX64.EFI` M1 + M2 + M3** | **Verus Source + Post-Link `BOOTAA64.EFI` M1 + M2 + M3 + `FEAT_DIT` + `--pod-vault`** | **Verus Source + Post-Link M1 + M2 + M3 + `--pod-vault` + SEV-SNP/TDX** | **0 mechanized source or machine-code proofs** (`> 15,000,000` LoC Linux + glibc + OpenSSL + DB TCB) |
