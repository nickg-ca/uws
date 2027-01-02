//! Milestone M3 policy tables (`docs/hardware-contract.md` §§4.1, 5, 6), steady-state layout
//! construction, release-point scanner/resolver, and fail-closed M3-B policy gate.
//!
//! M3-B pins all three untrusted policy dimensions generated alongside future M3 certificates:
//! 1. **Static Initial Secret Inventory (`§5`)**: every secret symbol/field with exact stride,
//!    byte range, and instance count across `16` fields (`RAW_ORIGIN_VERIFY_TOKEN`, `LIVE_TLS_CFG`,
//!    `LIVE_NET.head`, and `LIVE_NET.tls[0..128]`), totaling `2,143,056 B`.
//! 2. **Attacker Sink Regions (`§4.1`)**: `BUFFERS.tx` (`is_sink = true, is_dma = false`) and
//!    `TX_QUEUE_MEM` (`is_sink = true, is_dma = true`), plus `COM1` port I/O via `SpecObs::PortOut`.
//! 3. **Explicit Declassification / Release Points (`§6 RP-1..RP-8` in steady state)**: keyed by symbol,
//!    trigger structure, human-readable description, release shape (`ScalarReg`, `FixedSlice`, or
//!    `DynamicSlice`), `max_bytes`, and `ReleaseId`. (`RP-9` and `RP-10` in `docs/hardware-contract.md`
//!    §6 describe `boot_phase`-only policy and are not part of steady-state `serve_loop`.)

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use uws_x86_ct::isa::model::{ReleaseId, ReleasePointSpec, ReleaseValSource, ReleaseWhat, Width};
use uws_x86_ct::symbolic::domain::{
    AbsByte, MemRegionSpec, RegionDefault, RegionKind, SecRange, SecRangeTable, SymNode,
    check_region_wf, regions_may_overlap_exec,
};

use super::steady_state::{
    BUFFERS_RX_BYTES, BUFFERS_TX_BYTES, QUEUE_MEM_BYTES, StaticGlobalRegion, SteadyStatePlacement,
    build_steady_state_layout, collect_steady_state_globals, find_module_static_vma,
    find_static_symbol_span, find_symbol_vma, is_dead_panic_symbol,
};
use uws_ct_dag::dag::{
    REG_R9, REG_R12, REG_R13, REG_R14, REG_R15, REG_RAX, REG_RBP, REG_RBX, REG_RCX, REG_RDI,
    REG_RDX, REG_RSI, REG_RSP,
};
use uws_ct_dag::pe::PeSections;
use uws_ct_dag::pe::find_origin_verify_token_vma;
use uws_ct_explorer::explorer::{OwnedSteadyStateLayout, decode_at_rip};
use uws_x86_ct::isa::model::{AluOp, Operand, RegOrMem, X86Inst};

/// Exact byte length of `RAW_ORIGIN_VERIFY_TOKEN` in `.rdata`.
pub const RAW_ORIGIN_VERIFY_TOKEN_BYTES: u64 = 64;
/// Exact `size_of::<TlsServerConfig>()` (`LIVE_TLS_CFG`) pinned by kernel `const _: ()` asserts.
/// 4 KiB-aligned 3-page layout: public pages `[0x0000..0x2000)`, secret page `[0x2000..0x3000)`.
pub const LIVE_TLS_CFG_BYTES: u64 = 0x3000;
/// Exact byte length of `LIVE_NET.head` (`NetState` prefix `[0x00..0x68)` holding `isn_secret`).
pub const LIVE_NET_HEAD_BYTES: u64 = 0x68;
/// Number of `TlsTcpConn` slots in `LIVE_NET.tls`.
pub const LIVE_NET_TLS_POOL_SLOTS: u32 = 128;
/// Exact `size_of::<TlsTcpConn>()` stride (`LIVE_NET.tls`).
pub const LIVE_NET_TLS_CONN_STRIDE: u32 = 0xa2e8;
/// Exact byte length of `LIVE_NET.tls` (`128 * 0xa2e8`).
pub const LIVE_NET_TLS_BYTES: u64 =
    (LIVE_NET_TLS_POOL_SLOTS as u64) * (LIVE_NET_TLS_CONN_STRIDE as u64);
/// Exact `size_of::<FastKeyErasureDrbg>()` (`LIVE_DRBG`) pinned by kernel `const _: ()` asserts.
pub const LIVE_DRBG_BYTES: u64 = 48;
/// Exact `size_of::<NetState>()` (`LIVE_NET`) pinned by kernel `const _: ()` asserts.
pub const LIVE_NET_BYTES: u64 = 0x520978;
/// Exact byte length of `BUDDY_TX_SEC` (`0x1_6020_4000`, `RW- | NX`).
pub const BUDDY_TX_SEC_BYTES: u64 = 8_192;
/// Exact byte length of `BUDDY_RX_SEC` (`0x1_6040_4000`, `R-- | NX`).
pub const BUDDY_RX_SEC_BYTES: u64 = 8_192;
/// Expected total initial static Secret byte count (`64 + 272 + 32 + 32 + 2_142_720 + 8_192 + 8_192`).
pub const EXPECTED_TOTAL_SECRET_BYTES: u64 = 2_159_504;

// ============================================================================
// Table 1: Static Initial Secret Field Inventory (`docs/hardware-contract.md` §5)
// ============================================================================

/// Checked-in specification of one static initial secret symbol or struct field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SecretFieldPolicy {
    pub contract_ref: &'static str,
    pub parent_region: &'static str,
    pub field_name: &'static str,
    pub kind: RegionKind,
    pub stride: u32,
    pub instances: u32,
    pub offset: u32,
    pub len: u32,
}

impl SecretFieldPolicy {
    pub const fn total_bytes(self) -> u64 {
        (self.instances as u64) * (self.len as u64)
    }
}

/// Complete checked-in table of initial static Secret byte ranges (`hardware-contract.md` §5.1–§5.2).
pub const M3_SECRET_FIELDS: &[SecretFieldPolicy] = &[
    SecretFieldPolicy {
        contract_ref: "§5.1",
        parent_region: "RAW_ORIGIN_VERIFY_TOKEN",
        field_name: "[0..64]",
        kind: RegionKind::SecretRo,
        stride: 64,
        instances: 1,
        offset: 0,
        len: 64,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #1",
        parent_region: "LIVE_TLS_CFG",
        field_name: "vault.cert_priv",
        kind: RegionKind::BufferRw,
        stride: LIVE_TLS_CFG_BYTES as u32,
        instances: 1,
        offset: 0x2040,
        len: 48,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #2",
        parent_region: "LIVE_TLS_CFG",
        field_name: "vault.x25519_priv",
        kind: RegionKind::BufferRw,
        stride: LIVE_TLS_CFG_BYTES as u32,
        instances: 1,
        offset: 0x2000,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #2b",
        parent_region: "LIVE_TLS_CFG",
        field_name: "vault.mlkem_encaps_m",
        kind: RegionKind::BufferRw,
        stride: LIVE_TLS_CFG_BYTES as u32,
        instances: 1,
        offset: 0x2020,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #3",
        parent_region: "LIVE_TLS_CFG",
        field_name: "vault.origin_verify_token (Some payload)",
        kind: RegionKind::BufferRw,
        stride: LIVE_TLS_CFG_BYTES as u32,
        instances: 1,
        offset: 0x2071,
        len: 64,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #4",
        parent_region: "LIVE_TLS_CFG",
        field_name: "vault.ticket_key (Some payload)",
        kind: RegionKind::BufferRw,
        stride: LIVE_TLS_CFG_BYTES as u32,
        instances: 1,
        offset: 0x20b2,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #5",
        parent_region: "LIVE_TLS_CFG",
        field_name: "vault.prev_ticket_key (Some payload)",
        kind: RegionKind::BufferRw,
        stride: LIVE_TLS_CFG_BYTES as u32,
        instances: 1,
        offset: 0x20d3,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #5b",
        parent_region: "LIVE_TLS_CFG",
        field_name: "vault.stek_master_seed (Some payload)",
        kind: RegionKind::BufferRw,
        stride: LIVE_TLS_CFG_BYTES as u32,
        instances: 1,
        offset: 0x20f4,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #6",
        parent_region: "LIVE_NET.head",
        field_name: "isn_secret",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_HEAD_BYTES as u32,
        instances: 1,
        offset: 0x00,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #8",
        parent_region: "LIVE_NET.tls",
        field_name: "tls[i].http_req_buf",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_TLS_CONN_STRIDE,
        instances: LIVE_NET_TLS_POOL_SLOTS,
        offset: 0x5f08,
        len: 16384,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #8",
        parent_region: "LIVE_NET.tls",
        field_name: "tls[i].origin_verify_token_buf",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_TLS_CONN_STRIDE,
        instances: LIVE_NET_TLS_POOL_SLOTS,
        offset: 0x9f08,
        len: 64,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #7",
        parent_region: "LIVE_NET.tls",
        field_name: "tls[i].keys.expected_client_verify_data",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_TLS_CONN_STRIDE,
        instances: LIVE_NET_TLS_POOL_SLOTS,
        offset: 0x9f48,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #7",
        parent_region: "LIVE_NET.tls",
        field_name: "tls[i].keys.master_secret",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_TLS_CONN_STRIDE,
        instances: LIVE_NET_TLS_POOL_SLOTS,
        offset: 0x9f68,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #7",
        parent_region: "LIVE_NET.tls",
        field_name: "tls[i].keys.transcript_after_sfin.{state,buf}",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_TLS_CONN_STRIDE,
        instances: LIVE_NET_TLS_POOL_SLOTS,
        offset: 0x9f88,
        len: 96,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #7",
        parent_region: "LIVE_NET.tls",
        field_name: "tls[i].keys.c_hs_keys.{key,iv}",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_TLS_CONN_STRIDE,
        instances: LIVE_NET_TLS_POOL_SLOTS,
        offset: 0x9ff8,
        len: 44,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #7",
        parent_region: "LIVE_NET.tls",
        field_name: "tls[i].keys.c_ap_keys.{key,iv}",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_TLS_CONN_STRIDE,
        instances: LIVE_NET_TLS_POOL_SLOTS,
        offset: 0xa026,
        len: 44,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #7",
        parent_region: "LIVE_NET.tls",
        field_name: "tls[i].keys.s_ap_keys.{key,iv}",
        kind: RegionKind::BufferRw,
        stride: LIVE_NET_TLS_CONN_STRIDE,
        instances: LIVE_NET_TLS_POOL_SLOTS,
        offset: 0xa054,
        len: 44,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #9",
        parent_region: "LIVE_DRBG",
        field_name: "key",
        kind: RegionKind::BufferRw,
        stride: LIVE_DRBG_BYTES as u32,
        instances: 1,
        offset: 0x00,
        len: 32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #10",
        parent_region: "BUDDY_TX_SEC",
        field_name: "[0..8192]",
        kind: RegionKind::BufferRw,
        stride: BUDDY_TX_SEC_BYTES as u32,
        instances: 1,
        offset: 0x00,
        len: BUDDY_TX_SEC_BYTES as u32,
    },
    SecretFieldPolicy {
        contract_ref: "§5.2 #11",
        parent_region: "BUDDY_RX_SEC",
        field_name: "[0..8192]",
        kind: RegionKind::StackArgRo,
        stride: BUDDY_RX_SEC_BYTES as u32,
        instances: 1,
        offset: 0x00,
        len: BUDDY_RX_SEC_BYTES as u32,
    },
];

// ============================================================================
// Table 2: Attacker-Visible Sink Regions (`docs/hardware-contract.md` §4.1)
// ============================================================================

/// Checked-in specification of one attacker-visible memory sink region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SinkRegionPolicy {
    pub contract_ref: &'static str,
    pub name: &'static str,
    pub base_symbol: &'static str,
    pub offset: u64,
    pub len: u64,
    pub is_dma: bool,
    pub notes: &'static str,
}

/// Complete checked-in table of memory sink regions (`COM1` I/O port `0x3f8..=0x3fd` is automatic via `SpecObs::PortOut`).
pub const M3_SINK_REGIONS: &[SinkRegionPolicy] = &[
    SinkRegionPolicy {
        contract_ref: "§4.1",
        name: "BUFFERS.tx",
        base_symbol: "virtio_net::BUFFERS",
        offset: BUFFERS_RX_BYTES,
        len: BUFFERS_TX_BYTES,
        is_dma: false,
        notes: "TX packet staging buffer pool (128 x 16384 B, DMA-read by NIC TX descriptors)",
    },
    SinkRegionPolicy {
        contract_ref: "§4.1",
        name: "TX_QUEUE_MEM",
        base_symbol: "TX_QUEUE_MEM",
        offset: 0,
        len: QUEUE_MEM_BYTES,
        is_dma: true,
        notes: "Virtio TX descriptor/avail/used ring DMA memory",
    },
    SinkRegionPolicy {
        contract_ref: "§4.1",
        name: "MMIO_NOTIFY",
        base_symbol: "MMIO_NOTIFY",
        offset: 0,
        len: crate::steady_state::MMIO_NOTIFY_LEN,
        is_dma: false,
        notes: "Virtio 1.0 MMIO queue notify register window (8 KiB: RX + TX)",
    },
    SinkRegionPolicy {
        contract_ref: "§4.1",
        name: "MMIO_LAPIC",
        base_symbol: "MMIO_LAPIC",
        offset: 0,
        len: crate::steady_state::MMIO_LAPIC_LEN,
        is_dma: true,
        notes: "Local APIC MMIO register page (EOI drain + All-Excluding-Self NMI IPI)",
    },
    SinkRegionPolicy {
        contract_ref: "§4.1",
        name: "CORE0_CTRL_WRITE",
        base_symbol: "CORE0_CTRL_WRITE",
        offset: 0,
        len: crate::steady_state::CORE0_CTRL_WRITE_LEN,
        is_dma: false,
        notes: "Core 0 writable wait-free seqlock broadcast control page (public metadata only)",
    },
    SinkRegionPolicy {
        contract_ref: "§4.1",
        name: "BUDDY_TX_PUB",
        base_symbol: "BUDDY_TX_PUB",
        offset: 0,
        len: crate::steady_state::BUDDY_TX_PUB_LEN,
        is_dma: false,
        notes: "Stage 2 Buddy-Pod writable public metadata/request zone (16 KiB)",
    },
    SinkRegionPolicy {
        contract_ref: "§4.1",
        name: "BUDDY_TX_CT",
        base_symbol: "BUDDY_TX_CT",
        offset: 0,
        len: crate::steady_state::BUDDY_TX_CT_LEN,
        is_dma: false,
        notes: "Stage 2 Buddy-Pod writable ciphertext output zone (16 x 16384 B, peer SG-2 DMA)",
    },
    SinkRegionPolicy {
        contract_ref: "§4.1",
        name: "SG_TX_HDRS",
        base_symbol: "virtio_net::SG_TX_HDRS",
        offset: 0,
        len: crate::steady_state::SG_TX_HDRS_BYTES,
        is_dma: false,
        notes: "Stage 2 SG-2 Virtio+L2-L4 TX header staging slots (16 x 128 B = 2048 B)",
    },
];

// ============================================================================
// Table 3: Steady-State Release Points RP-1..RP-8 (`docs/hardware-contract.md` §6;
// RP-9/RP-10 cover boot_phase policy only)
// ============================================================================

/// How a steady-state release point anchor is resolved in `BOOTX64.EFI`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RpTriggerKind {
    /// Single-`ret` callee epilogue at `Ret`.
    CalleeSingleRet,
    /// Single-`ret` callee epilogue right before restoring `%rsi` (when `%rsi` still holds `out`).
    CalleeBeforePopRsi,
    /// Single-`ret` callee epilogue right before `add $imm, %rsi` (when `%rsi` holds the first half of `sret`).
    CalleeBeforeAddRsi { imm: u64 },
    /// Direct call to an explicit `ct_release_*` barrier inside `symbol`.
    BarrierCallSite { callee: &'static str },
    /// Non-secret caller of `decrypt_tls13_record` releasing `out_pt` at its `Some`-check fallthrough.
    #[allow(dead_code)]
    DecryptCallerFallthrough { ptr_reg: u8 },
    /// Caller of `x25519_basepoint` releasing the 32-byte ephemeral public share after return.
    X25519PubKeyCallFallthrough,
    /// `TlsTcpConn::process_rx_records` calling `hmac_sha256` to derive `prf[12..24]` (`ticket_age_add || ticket_nonce`).
    NstPrfCallFallthrough,
    /// `TlsTcpConn::process_rx_records` calling `seal_resumption_ticket` (`sealed_ticket[70]`).
    SealTicketCallFallthrough,
    /// Public-nonce caller of `hardware_entropy_32` with an audited 8-byte domain tag in `%rdx`.
    EntropyPublicCallFallthrough { tag_ascii: &'static str },
}

/// Permitted release value shape & maximum byte width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyReleaseShape {
    ScalarReg {
        reg: u8,
        width: Width,
    },
    FixedSlice {
        len: u64,
    },
    DynamicSlice {
        ptr_reg: Option<u8>,
        len_reg: Option<u8>,
        stack_slot_ptr: Option<u32>,
        max_bytes: u64,
    },
}

impl PolicyReleaseShape {
    pub const fn max_bytes(self) -> u64 {
        match self {
            Self::ScalarReg { width, .. } => match width {
                Width::W8 => 1,
                Width::W16 => 2,
                Width::W32 => 4,
                Width::W64 => 8,
            },
            Self::FixedSlice { len } => len,
            Self::DynamicSlice { max_bytes, .. } => max_bytes,
        }
    }
}

/// One checked-in row in the steady-state RP-1..RP-8 declassification policy table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReleasePointPolicy {
    pub rp_id: ReleaseId,
    pub rp_name: &'static str,
    pub contract_ref: &'static str,
    pub symbol: &'static str,
    pub trigger: RpTriggerKind,
    pub expected_count: usize,
    pub what_released: &'static str,
    pub shape: PolicyReleaseShape,
}

/// Audited secret/private-key `hardware_entropy_32` domain tags reachable from `serve_loop` (MUST emit zero RPs).
pub const M3_RP8_SECRET_TAGS: &[(&str, &str)] = &[("drbg_reseed_from_hw", "uws-drbg")];

/// Audited helper taking a dynamic `%rdx` tag exclusively for P-384 secret scalar generation (0 RPs).
pub const M3_RP8_DYNAMIC_SECRET_CALLER: &str = "generate_p384_scalar";

/// Audited secret `decrypt_tls13_record` callers keeping decrypted plaintext bodies Secret (0 RPs).
pub const M3_SECRET_DECRYPT_CALLERS: &[&str] = &[
    "drain_tls13_app_records",
    "process_rx_records",
    "process_rx_records_no_vault",
    "verify_client_finished_and_issue_ticket_opt",
];

/// Complete checked-in steady-state RP-1..RP-8 policy table (`docs/hardware-contract.md` §6;
/// RP-9/RP-10 cover `boot_phase` policy only).
pub const M3_RELEASE_POINTS: &[ReleasePointPolicy] = &[
    // RP-1: TLS ciphertext record output
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp1,
        rp_name: "RP-1",
        contract_ref: "§6 RP-1",
        symbol: "encrypt_tls13_record",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "TLS ciphertext record length & bytes (pt_len + 22)",
        shape: PolicyReleaseShape::DynamicSlice {
            ptr_reg: None,
            len_reg: Some(REG_RAX),
            stack_slot_ptr: Some(0x30),
            max_bytes: 16_406,
        },
    },
    // RP-2: decrypt metadata, non-secret TLS/HTTP bodies, ticket AEAD outcome, sanitized API bodies
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2",
        contract_ref: "§6 RP-2(a)",
        symbol: "decrypt_tls13_record_ct",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_bool",
        },
        expected_count: 2,
        what_released: "TLS 1.3 Option non-zero ContentType found bool (AES-GCM/ChaCha20)",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RCX,
            width: Width::W8,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2",
        contract_ref: "§6 RP-2(a)",
        symbol: "aes128_gcm_decrypt",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_bool",
        },
        expected_count: 1,
        what_released: "TLS 1.3 AES-128-GCM AEAD tag-verification bool",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RCX,
            width: Width::W8,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2",
        contract_ref: "§6 RP-2(a)",
        symbol: "chacha20_poly1305_decrypt",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_bool",
        },
        expected_count: 1,
        what_released: "TLS 1.3 ChaCha20-Poly1305 AEAD tag-verification bool",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RCX,
            width: Width::W8,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2",
        contract_ref: "§6 RP-2(a)",
        symbol: "decrypt_tls13_record_ct",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_usize",
        },
        expected_count: 1,
        what_released: "TLS 1.3 inner plaintext content_len (same usize as sret[16..24])",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RCX,
            width: Width::W64,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2",
        contract_ref: "§6 RP-2(a)",
        symbol: "decrypt_tls13_record_ct",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "TlsDecryptResult sret ok, ctype & len (24 B zero-padded; out_pt stays Secret)",
        shape: PolicyReleaseShape::FixedSlice { len: 24 },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2s",
        contract_ref: "§6 RP-2s",
        symbol: "process_rx_records",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_bool",
        },
        expected_count: 2,
        what_released: "TLS 1.3 close_notify / user_canceled alert validity bool",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RCX,
            width: Width::W8,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2s",
        contract_ref: "§6 RP-2s",
        symbol: "try_plan_buffered_http",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_usize",
        },
        expected_count: 1,
        what_released: "Complete HTTP/1.1 request header block length (<= 16384)",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RCX,
            width: Width::W64,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2s",
        contract_ref: "§6 RP-2s",
        symbol: "try_plan_buffered_http",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_slice",
        },
        expected_count: 1,
        what_released: "Redacted HTTP/1.1 request header block (X-Origin-Verify scrubbed)",
        shape: PolicyReleaseShape::DynamicSlice {
            ptr_reg: Some(REG_RCX),
            len_reg: Some(REG_RDX),
            stack_slot_ptr: None,
            max_bytes: 16_384,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2",
        contract_ref: "§6 RP-2(a)",
        symbol: "open_resumption_ticket",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "Session resumption ticket AEAD validity bool",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RAX,
            width: Width::W8,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp2,
        rp_name: "RP-2(b)",
        contract_ref: "§6 RP-2(b)",
        symbol: "http_plain_exchange",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_http_framing",
        },
        expected_count: 1,
        what_released: "Plaintext HTTP response framing header",
        shape: PolicyReleaseShape::FixedSlice { len: 552 },
    },
    // RP-3: PSK binder, Finished MAC, Origin-Verify token CT comparison booleans
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp3,
        rp_name: "RP-3",
        contract_ref: "§6 RP-3",
        symbol: "verify_psk_binder_ct",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "TLS 1.3 PSK binder constant-time match bool",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RAX,
            width: Width::W8,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp3,
        rp_name: "RP-3",
        contract_ref: "§6 RP-3",
        symbol: "ct_eq_32",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "32-byte Finished / transcript MAC CT match bool",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RAX,
            width: Width::W8,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp3,
        rp_name: "RP-3",
        contract_ref: "§6 RP-3",
        symbol: "verify_origin_token_64_ct",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "Origin verification 64-byte token CT match bool",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RAX,
            width: Width::W8,
        },
    },
    // RP-4: Ephemeral public keys & scalar zero checks
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp4,
        rp_name: "RP-4",
        contract_ref: "§6 RP-4",
        symbol: "ct_is_zero_32",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "32-byte scalar zero / RNG stuck-word check bool",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RAX,
            width: Width::W8,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp4,
        rp_name: "RP-4",
        contract_ref: "§6 RP-4",
        symbol: "set_x25519_priv_and_cache_pub",
        trigger: RpTriggerKind::X25519PubKeyCallFallthrough,
        expected_count: 1,
        what_released: "Server ephemeral X25519 public key share (32 B)",
        shape: PolicyReleaseShape::FixedSlice { len: 32 },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp4,
        rp_name: "RP-4",
        contract_ref: "§6 RP-4",
        symbol: "server_mlkem768_encaps_into",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_slice",
        },
        expected_count: 1,
        what_released: "Server ML-KEM-768 ciphertext share (1,088 B)",
        shape: PolicyReleaseShape::DynamicSlice {
            ptr_reg: Some(REG_RCX),
            len_reg: Some(REG_RDX),
            stack_slot_ptr: None,
            max_bytes: 1_088,
        },
    },
    // RP-5: ECDSA P-384 signatures (r, s)
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp5,
        rp_name: "RP-5",
        contract_ref: "§6 RP-5",
        symbol: "p384_ecdsa_sign_raw",
        trigger: RpTriggerKind::CalleeBeforeAddRsi { imm: 48 },
        expected_count: 1,
        what_released: "ECDSA P-384 public signature r (48 B)",
        shape: PolicyReleaseShape::FixedSlice { len: 48 },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp5,
        rp_name: "RP-5",
        contract_ref: "§6 RP-5",
        symbol: "p384_ecdsa_sign_raw",
        trigger: RpTriggerKind::CalleeBeforePopRsi,
        expected_count: 1,
        what_released: "ECDSA P-384 public signature s (48 B)",
        shape: PolicyReleaseShape::FixedSlice { len: 48 },
    },
    // RP-6: NewSessionTicket public ticket_age_add + ticket_nonce + sealed ticket
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp6,
        rp_name: "RP-6",
        contract_ref: "§6 RP-6",
        symbol: "verify_client_finished_and_issue_ticket_opt",
        trigger: RpTriggerKind::NstPrfCallFallthrough,
        expected_count: 1,
        what_released: "NewSessionTicket ticket_age_add[4] || ticket_nonce[8] (12 B)",
        shape: PolicyReleaseShape::FixedSlice { len: 12 },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp6,
        rp_name: "RP-6",
        contract_ref: "§6 RP-6",
        symbol: "verify_client_finished_and_issue_ticket_opt",
        trigger: RpTriggerKind::SealTicketCallFallthrough,
        expected_count: 1,
        what_released: "Sealed TLS 1.3 resumption ticket nonce||ct||tag (70 B)",
        shape: PolicyReleaseShape::FixedSlice { len: 70 },
    },
    // RP-7: TCP SYN cookie (IPv4 & IPv6)
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp7,
        rp_name: "RP-7",
        contract_ref: "§6 RP-7",
        symbol: "compute_syn_cookie",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "TCP ISN / SYN cookie u32 (4 B)",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RAX,
            width: Width::W32,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp7,
        rp_name: "RP-7",
        contract_ref: "§6 RP-7",
        symbol: "compute_syn_cookie_v6",
        trigger: RpTriggerKind::CalleeSingleRet,
        expected_count: 1,
        what_released: "TCPv6 ISN / SYN cookie u32 (4 B)",
        shape: PolicyReleaseShape::ScalarReg {
            reg: REG_RAX,
            width: Width::W32,
        },
    },
    // RP-8: Public nonces / randoms from hardware_entropy_32
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp8,
        rp_name: "RP-8",
        contract_ref: "§6 RP-8",
        symbol: "phase2_release_rho",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_slice",
        },
        expected_count: 1,
        what_released: "Public ML-KEM-768 matrix seed rho (32 B)",
        shape: PolicyReleaseShape::DynamicSlice {
            ptr_reg: Some(REG_RCX),
            len_reg: Some(REG_RDX),
            stack_slot_ptr: None,
            max_bytes: 32,
        },
    },
    ReleasePointPolicy {
        rp_id: ReleaseId::Rp8,
        rp_name: "RP-8",
        contract_ref: "§6 RP-8",
        symbol: "drbg_public_32",
        trigger: RpTriggerKind::BarrierCallSite {
            callee: "ct_release_slice",
        },
        expected_count: 1,
        what_released: "Public DRBG nonce output (uws-srnd ServerHello.random / HTTPCLNT TCP ISN & port, 32 B)",
        shape: PolicyReleaseShape::DynamicSlice {
            ptr_reg: Some(REG_RCX),
            len_reg: Some(REG_RDX),
            stack_slot_ptr: None,
            max_bytes: 32,
        },
    },
];

/// Resolved steady-state release point pairing the formal `ReleasePointSpec` with policy bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedReleasePoint {
    pub policy_idx: usize,
    pub spec: ReleasePointSpec,
    /// Declared/enforced byte bound for this release site (equals exact bytes for `ScalarReg` / `FixedSlice`,
    /// or buffer capacity / slice cap for `DynamicSlice`).
    pub max_bytes: u64,
    pub rp_name: &'static str,
    pub contract_ref: &'static str,
    pub symbol: &'static str,
    pub what_released: &'static str,
    pub entropy_tag: Option<String>,
}

// ============================================================================
// Symbol & Interval Helpers
// ============================================================================

/// True iff `mangled` equals `ident` or contains the Rust v0 length-prefixed symbol segment.
pub fn symbol_matches_ident(mangled: &str, ident: &str) -> bool {
    if mangled == ident {
        return true;
    }
    let seg = format!("{}{}", ident.len(), ident);
    mangled.contains(&seg)
}

fn find_symbol_for_rip(symbols: &[(u64, String)], rip: u64) -> Option<(u64, &str)> {
    let idx = symbols.partition_point(|&(a, _)| a <= rip);
    if idx == 0 {
        None
    } else {
        Some((symbols[idx - 1].0, symbols[idx - 1].1.as_str()))
    }
}

fn find_symbol_vma_exact_ident(symbols: &[(u64, String)], ident: &str) -> Result<u64, String> {
    let mut matches = symbols
        .iter()
        .filter(|(_, name)| symbol_matches_ident(name, ident))
        .map(|(vma, name)| (*vma, name.as_str()));
    let Some((first_vma, first_name)) = matches.next() else {
        return Err(format!("missing kernel map symbol `{ident}`"));
    };
    if let Some((_, dup_name)) = matches.next() {
        return Err(format!(
            "ambiguous kernel map symbol `{ident}` matched `{first_name}` and `{dup_name}`"
        ));
    }
    Ok(first_vma)
}

fn resolve_sink_base_len(
    symbols: &[(u64, String)],
    sink: &SinkRegionPolicy,
) -> Result<(u64, u64), String> {
    if sink.base_symbol == "MMIO_NOTIFY" {
        return Ok((uws_ct_dag::pe::MMIO_NOTIFY_BASE + sink.offset, sink.len));
    }
    if sink.base_symbol == "MMIO_LAPIC" {
        return Ok((uws_ct_dag::pe::MMIO_LAPIC_BASE + sink.offset, sink.len));
    }
    if sink.base_symbol == "CORE0_CTRL_WRITE" {
        return Ok((
            uws_ct_dag::pe::CORE0_CTRL_WRITE_BASE + sink.offset,
            sink.len,
        ));
    }
    if sink.base_symbol == "BUDDY_TX_PUB" {
        return Ok((uws_ct_dag::pe::BUDDY_TX_PUB_BASE + sink.offset, sink.len));
    }
    if sink.base_symbol == "BUDDY_TX_CT" {
        return Ok((uws_ct_dag::pe::BUDDY_TX_CT_BASE + sink.offset, sink.len));
    }
    let sym_vma = if let Some((module, sym_name)) = sink.base_symbol.split_once("::") {
        find_module_static_vma(symbols, module, sym_name)?
    } else {
        find_static_symbol_span(symbols, sink.base_symbol, sink.offset + sink.len)?.0
    };
    Ok((sym_vma + sink.offset, sink.len))
}

fn resolve_secret_parent_span(
    pe: &PeSections,
    symbols: &[(u64, String)],
    parent: &str,
) -> Result<(u64, u64), String> {
    let live_net_base = find_static_symbol_span(symbols, "8LIVE_NET", LIVE_NET_BYTES)?;
    match parent {
        "RAW_ORIGIN_VERIFY_TOKEN" => {
            let tok = find_origin_verify_token_vma(pe, symbols)?;
            Ok((tok, RAW_ORIGIN_VERIFY_TOKEN_BYTES))
        }
        "LIVE_TLS_CFG" => {
            let (base, span) =
                find_static_symbol_span(symbols, "12LIVE_TLS_CFG", LIVE_TLS_CFG_BYTES)?;
            if span < LIVE_TLS_CFG_BYTES {
                return Err(format!(
                    "LIVE_TLS_CFG span {span} < expected {LIVE_TLS_CFG_BYTES}"
                ));
            }
            Ok((base, LIVE_TLS_CFG_BYTES))
        }
        "LIVE_DRBG" => {
            let (base, span) = find_static_symbol_span(symbols, "9LIVE_DRBG", LIVE_DRBG_BYTES)?;
            if span < LIVE_DRBG_BYTES {
                return Err(format!(
                    "LIVE_DRBG span {span} < expected {LIVE_DRBG_BYTES}"
                ));
            }
            Ok((base, LIVE_DRBG_BYTES))
        }
        "LIVE_NET.head" => {
            if live_net_base.1 < LIVE_NET_BYTES {
                return Err(format!(
                    "LIVE_NET span {} < expected {LIVE_NET_BYTES}",
                    live_net_base.1
                ));
            }
            Ok((live_net_base.0, LIVE_NET_HEAD_BYTES))
        }
        "LIVE_NET.tls" => {
            if live_net_base.1 < LIVE_NET_BYTES {
                return Err(format!(
                    "LIVE_NET span {} < expected {LIVE_NET_BYTES}",
                    live_net_base.1
                ));
            }
            Ok((live_net_base.0 + LIVE_NET_HEAD_BYTES, LIVE_NET_TLS_BYTES))
        }
        "BUDDY_TX_SEC" => Ok((uws_ct_dag::pe::BUDDY_TX_SEC_BASE, BUDDY_TX_SEC_BYTES)),
        "BUDDY_RX_SEC" => Ok((uws_ct_dag::pe::BUDDY_RX_SEC_BASE, BUDDY_RX_SEC_BYTES)),
        other => Err(format!("unknown M3 secret parent `{other}`")),
    }
}

fn eval_const_u64(nodes: &[SymNode], node_idx: u16) -> Result<u64, String> {
    match nodes.get(node_idx as usize) {
        Some(SymNode::Const(v)) => Ok(*v),
        other => Err(format!(
            "expected SymNode::Const at node {node_idx}, got {other:?}"
        )),
    }
}

/// Canonicalize possibly overlapping or adjacent half-open byte intervals `[lo, hi)`.
pub fn coalesce_intervals(mut raw: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    raw.retain(|&(lo, hi)| lo < hi);
    raw.sort_unstable();
    let mut out: Vec<(u64, u64)> = Vec::new();
    for (lo, hi) in raw {
        if let Some(last) = out.last_mut()
            && lo <= last.1
        {
            if hi > last.1 {
                last.1 = hi;
            }
            continue;
        }
        out.push((lo, hi));
    }
    out
}

/// Subtract sorted disjoint sub-intervals (single bytes `[p, p+1)`) from `intervals`.
fn subtract_sorted_bytes(intervals: Vec<(u64, u64)>, sorted_bytes: &[u64]) -> Vec<(u64, u64)> {
    let mut cur = intervals;
    for &b in sorted_bytes {
        let mut next = Vec::with_capacity(cur.len() + 1);
        for (lo, hi) in cur {
            if b < lo || b >= hi {
                next.push((lo, hi));
            } else {
                if lo < b {
                    next.push((lo, b));
                }
                if b + 1 < hi {
                    next.push((b + 1, hi));
                }
            }
        }
        cur = next;
    }
    cur
}

fn count_interval_bytes(intervals: &[(u64, u64)]) -> u64 {
    intervals.iter().map(|&(lo, hi)| hi - lo).sum()
}

/// Expand the checked-in `M3_SECRET_FIELDS` table against kernel VMAs into canonical coalesced `[lo, hi)` intervals.
pub fn expected_secret_intervals(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<Vec<(u64, u64)>, String> {
    let mut spans_by_parent: HashMap<&'static str, (u64, u64)> = HashMap::new();
    let mut raw = Vec::new();
    for field in M3_SECRET_FIELDS {
        let (p_base, p_len) = match spans_by_parent.get(field.parent_region) {
            Some(&pair) => pair,
            None => {
                let pair = resolve_secret_parent_span(pe, symbols, field.parent_region)?;
                spans_by_parent.insert(field.parent_region, pair);
                pair
            }
        };
        let expected_parent_len = (field.stride as u64) * (field.instances as u64);
        if p_len != expected_parent_len {
            return Err(format!(
                "secret parent `{}` span {} != {} ({} * {})",
                field.parent_region, p_len, expected_parent_len, field.instances, field.stride
            ));
        }
        if (field.offset as u64) + (field.len as u64) > (field.stride as u64) {
            return Err(format!(
                "secret field `{}.{}` [{}..{}) exceeds stride {}",
                field.parent_region,
                field.field_name,
                field.offset,
                field.offset + field.len,
                field.stride
            ));
        }
        for inst in 0..field.instances {
            let lo = p_base + (inst as u64) * (field.stride as u64) + (field.offset as u64);
            let hi = lo + (field.len as u64);
            raw.push((lo, hi));
        }
    }
    let coalesced = coalesce_intervals(raw);
    let total = count_interval_bytes(&coalesced);
    if total != EXPECTED_TOTAL_SECRET_BYTES {
        return Err(format!(
            "internal policy bug: M3_SECRET_FIELDS total {total} != {EXPECTED_TOTAL_SECRET_BYTES}"
        ));
    }
    Ok(coalesced)
}

/// Compute the effective sorted, disjoint canonical initial secret byte intervals of `layout`
/// exactly matching `crates/x86-ct/src/cert_domain.rs::spec_mem_in_region`.
pub fn compute_layout_secret_intervals(
    layout: &OwnedSteadyStateLayout,
) -> Result<Vec<(u64, u64)>, String> {
    let mut default_sec = Vec::new();
    let mut pub_overrides: BTreeSet<u64> = BTreeSet::new();
    let mut sec_overrides: Vec<(u64, u64)> = Vec::new();

    // Organize overrides by `region_idx` -> sorted `(off, AbsByte)` list.
    let mut ov_by_region: HashMap<u8, BTreeMap<u32, AbsByte>> = HashMap::new();
    for ov in &layout.entry_overrides {
        let map = ov_by_region.entry(ov.region_idx).or_default();
        if map.insert(ov.off, ov.val).is_some() {
            return Err(format!(
                "duplicate entry_override at region {} off {:#x}",
                ov.region_idx, ov.off
            ));
        }
    }

    for (r_idx_usize, r) in layout.regions.iter().enumerate() {
        if !check_region_wf(*r, layout.func_nodes.len()) {
            return Err(format!(
                "region {r_idx_usize} fails check_region_wf ({r:?})"
            ));
        }
        let r_idx = u8::try_from(r_idx_usize)
            .map_err(|_| format!("region count exceeds u8::MAX: {r_idx_usize}"))?;
        let base = eval_const_u64(&layout.func_nodes, r.base_node)?;
        let len = eval_const_u64(&layout.func_nodes, r.len_node)?;
        let end = base
            .checked_add(len)
            .ok_or_else(|| format!("region {r_idx} address range wraps u64"))?;

        match r.kind {
            RegionKind::ImageRdata
            | RegionKind::PublicRo
            | RegionKind::StackRetAddr { .. }
            | RegionKind::StackFrame => {
                // Public concrete bytes per `spec_mem_in_region`, or root stack frame whose
                // `RegionDefault::Secret` invariant is enforced separately in `verify_secrets_policy`.
            }
            RegionKind::SecretRo => {
                default_sec.push((base, end));
            }
            RegionKind::StackArgRo | RegionKind::BufferRw => {
                match r.default_class {
                    RegionDefault::Secret => default_sec.push((base, end)),
                    RegionDefault::PubUnknown => {}
                    RegionDefault::StridedPubPrefix {
                        stride,
                        pub_prefix_len,
                    } => {
                        let s64 = stride as u64;
                        let p64 = pub_prefix_len as u64;
                        let mut cur = 0u64;
                        while cur < len {
                            let chunk_end = (cur + s64).min(len);
                            let sec_start = cur + p64;
                            if sec_start < chunk_end {
                                default_sec.push((base + sec_start, base + chunk_end));
                            }
                            cur += s64;
                        }
                    }
                    RegionDefault::StridedSecretRanges {
                        stride,
                        num_ranges,
                        ranges,
                    } => {
                        let table = [
                            ranges.r0, ranges.r1, ranges.r2, ranges.r3, ranges.r4, ranges.r5,
                            ranges.r6, ranges.r7,
                        ];
                        let s64 = stride as u64;
                        let mut cur = 0u64;
                        while cur < len {
                            let chunk_end = (cur + s64).min(len);
                            for sr in table.iter().take(num_ranges as usize) {
                                let lo = base + (cur + sr.start as u64).min(chunk_end);
                                let hi = base + (cur + sr.end as u64).min(chunk_end);
                                if lo < hi {
                                    default_sec.push((lo, hi));
                                }
                            }
                            cur += s64;
                        }
                    }
                }
                if let Some(ovs) = ov_by_region.get(&r_idx) {
                    for (&off, &ab) in ovs {
                        if (off as u64) >= len {
                            return Err(format!(
                                "entry_override offset {off} out of bounds for region {r_idx} (len {len})"
                            ));
                        }
                        let addr = base + (off as u64);
                        if ab == AbsByte::Secret {
                            sec_overrides.push((addr, addr + 1));
                        } else {
                            pub_overrides.insert(addr);
                        }
                    }
                }
            }
        }
    }

    let pub_vec: Vec<u64> = pub_overrides.into_iter().collect();
    let without_pub = subtract_sorted_bytes(coalesce_intervals(default_sec), &pub_vec);
    let mut combined = without_pub;
    combined.extend(sec_overrides);
    Ok(coalesce_intervals(combined))
}

fn verify_regions_disjoint_or_permitted(layout: &OwnedSteadyStateLayout) -> Result<(), String> {
    let mut spans = Vec::with_capacity(layout.regions.len());
    for (i, r) in layout.regions.iter().enumerate() {
        let base = eval_const_u64(&layout.func_nodes, r.base_node)?;
        let len = eval_const_u64(&layout.func_nodes, r.len_node)?;
        spans.push((i, r.kind, base, base + len));
    }
    for i in 0..spans.len() {
        for j in (i + 1)..spans.len() {
            let (idx_i, k_i, lo_i, hi_i) = spans[i];
            let (idx_j, k_j, lo_j, hi_j) = spans[j];
            if lo_i < hi_j && lo_j < hi_i && !regions_may_overlap_exec(k_i, k_j) {
                return Err(format!(
                    "disjointness violated: region {idx_i} ({k_i:?} {lo_i:#x}..{hi_i:#x}) overlaps region {idx_j} ({k_j:?} {lo_j:#x}..{hi_j:#x})"
                ));
            }
        }
    }
    Ok(())
}

// ============================================================================
// Step 2 Helper: Build M3 Steady-State Layout (`H-BOOT-1` + §4.1 + §5)
// ============================================================================

fn sec_range_table(slices: &[(u32, u32)]) -> (u8, SecRangeTable) {
    let mut t = [SecRange { start: 0, end: 0 }; 8];
    for (i, &(start, end)) in slices.iter().take(8).enumerate() {
        t[i] = SecRange { start, end };
    }
    (
        slices.len() as u8,
        SecRangeTable {
            r0: t[0],
            r1: t[1],
            r2: t[2],
            r3: t[3],
            r4: t[4],
            r5: t[5],
            r6: t[6],
            r7: t[7],
        },
    )
}

fn find_region_idx_by_base_len(
    layout: &OwnedSteadyStateLayout,
    base_vma: u64,
    len_bytes: u64,
) -> Result<usize, String> {
    for (idx, r) in layout.regions.iter().enumerate() {
        let b = eval_const_u64(&layout.func_nodes, r.base_node)?;
        let l = eval_const_u64(&layout.func_nodes, r.len_node)?;
        if b == base_vma && l == len_bytes {
            return Ok(idx);
        }
    }
    Err(format!(
        "missing layout region [{base_vma:#x}..{:#x}) (len {len_bytes})",
        base_vma + len_bytes
    ))
}

fn assert_region_idx_unreferenced(layout: &OwnedSteadyStateLayout, ridx: u8) -> Result<(), String> {
    if layout
        .entry_overrides
        .iter()
        .any(|ov| ov.region_idx == ridx)
    {
        return Err(format!(
            "internal error: M2 entry_overrides references region {ridx}"
        ));
    }
    for inv in &layout.region_invs {
        let target_refs = match inv.kind {
            uws_x86_ct::symbolic::domain::RegionValInvKind::PtrInRegion {
                target_region, ..
            } => target_region == ridx,
            _ => false,
        };
        if inv.region_idx == ridx || target_refs {
            return Err(format!(
                "internal error: M2 region_invs references region {ridx}"
            ));
        }
    }
    Ok(())
}

fn intern_const_u64(nodes: &mut Vec<SymNode>, v: u64) -> Result<u16, String> {
    if let Some((idx, _)) = nodes
        .iter()
        .enumerate()
        .find(|(_, n)| **n == SymNode::Const(v))
    {
        return u16::try_from(idx).map_err(|_| format!("SymNode index overflow: {idx}"));
    }
    let idx = u16::try_from(nodes.len())
        .map_err(|_| format!("SymNode table overflow at {}", nodes.len()))?;
    nodes.push(SymNode::Const(v));
    Ok(idx)
}

pub fn strided_secret_default_for_parent(
    parent_region: &str,
    stride: u32,
) -> Result<RegionDefault, String> {
    let mut intervals: Vec<(u64, u64)> = Vec::new();
    for field in M3_SECRET_FIELDS {
        if field.parent_region != parent_region {
            continue;
        }
        if field.stride != stride {
            return Err(format!(
                "M3_SECRET_FIELDS `{}`.`{}` stride {} != expected {stride}",
                field.parent_region, field.field_name, field.stride
            ));
        }
        intervals.push((
            field.offset as u64,
            (field.offset as u64) + (field.len as u64),
        ));
    }
    let coalesced = coalesce_intervals(intervals);
    if coalesced.len() > 8 {
        return Err(format!(
            "`{parent_region}` coalesced secret ranges ({}) exceed SecRangeTable capacity 8",
            coalesced.len()
        ));
    }
    let mut slices: Vec<(u32, u32)> = Vec::with_capacity(coalesced.len());
    for (lo, hi) in coalesced {
        let s = u32::try_from(lo).map_err(|_| format!("`{parent_region}` secret lo overflow"))?;
        let e = u32::try_from(hi).map_err(|_| format!("`{parent_region}` secret hi overflow"))?;
        slices.push((s, e));
    }
    let (num_ranges, ranges) = sec_range_table(&slices);
    Ok(RegionDefault::StridedSecretRanges {
        stride,
        num_ranges,
        ranges,
    })
}

/// Partition `.rdata` around `RAW_ORIGIN_VERIFY_TOKEN` (`SecretRo`, 64 B), deriving the exact
/// `RegionKind::ImageRdata` / `RegionKind::SecretRo` spans from `M3_SECRET_FIELDS`.
pub fn secrecy_rdata_region_specs(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<Vec<(RegionKind, u64, u64)>, String> {
    let tok_vma = find_origin_verify_token_vma(pe, symbols)?;
    let rdata_end = pe
        .rdata_base
        .checked_add(pe.rdata.len() as u64)
        .ok_or_else(|| ".rdata address overflow".to_string())?;
    if tok_vma < pe.rdata_base || tok_vma + RAW_ORIGIN_VERIFY_TOKEN_BYTES > rdata_end {
        return Err(format!(
            "RAW_ORIGIN_VERIFY_TOKEN {tok_vma:#x}..{:#x} outside .rdata {:#x}..{rdata_end:#x}",
            tok_vma + RAW_ORIGIN_VERIFY_TOKEN_BYTES,
            pe.rdata_base
        ));
    }
    let mut out = Vec::new();
    if tok_vma > pe.rdata_base {
        out.push((
            RegionKind::ImageRdata,
            pe.rdata_base,
            tok_vma - pe.rdata_base,
        ));
    }
    out.push((RegionKind::SecretRo, tok_vma, RAW_ORIGIN_VERIFY_TOKEN_BYTES));
    let suffix_start = tok_vma + RAW_ORIGIN_VERIFY_TOKEN_BYTES;
    if suffix_start < rdata_end {
        out.push((
            RegionKind::ImageRdata,
            suffix_start,
            rdata_end - suffix_start,
        ));
    }
    Ok(out)
}

/// One expanded steady-state M3 global region slice: `(base, len, default_class, is_sink, is_dma)`.
pub type GlobalRegionSpec = (u64, u64, RegionDefault, bool, bool);

/// Expand one M2 `StaticGlobalRegion` into one (or two for `LIVE_NET.tls`) M3 region specs
/// `(base, len, default_class, is_sink, is_dma)` directly from `M3_SECRET_FIELDS` & `M3_SINK_REGIONS`.
pub fn secrecy_global_region_specs(
    g: &StaticGlobalRegion,
) -> Result<Vec<GlobalRegionSpec>, String> {
    match g.name {
        "LIVE_TLS_CFG" => {
            if g.len != LIVE_TLS_CFG_BYTES {
                return Err(format!(
                    "LIVE_TLS_CFG map span {} != expected {LIVE_TLS_CFG_BYTES}",
                    g.len
                ));
            }
            let dc = strided_secret_default_for_parent("LIVE_TLS_CFG", LIVE_TLS_CFG_BYTES as u32)?;
            Ok(vec![(g.base, LIVE_TLS_CFG_BYTES, dc, false, false)])
        }
        "LIVE_DRBG" => {
            if g.len != LIVE_DRBG_BYTES {
                return Err(format!(
                    "LIVE_DRBG map span {} != expected {LIVE_DRBG_BYTES}",
                    g.len
                ));
            }
            let dc = strided_secret_default_for_parent("LIVE_DRBG", LIVE_DRBG_BYTES as u32)?;
            Ok(vec![(g.base, LIVE_DRBG_BYTES, dc, false, false)])
        }
        "LIVE_NET.tls" => {
            if g.len != LIVE_NET_HEAD_BYTES + LIVE_NET_TLS_BYTES {
                return Err(format!(
                    "M2 LIVE_NET.tls prefix span {} != {}",
                    g.len,
                    LIVE_NET_HEAD_BYTES + LIVE_NET_TLS_BYTES
                ));
            }
            let dc_head =
                strided_secret_default_for_parent("LIVE_NET.head", LIVE_NET_HEAD_BYTES as u32)?;
            let dc_pool =
                strided_secret_default_for_parent("LIVE_NET.tls", LIVE_NET_TLS_CONN_STRIDE)?;
            Ok(vec![
                (g.base, LIVE_NET_HEAD_BYTES, dc_head, false, false),
                (
                    g.base + LIVE_NET_HEAD_BYTES,
                    LIVE_NET_TLS_BYTES,
                    dc_pool,
                    false,
                    false,
                ),
            ])
        }
        "BUFFERS.tx" => Ok(vec![(
            g.base,
            g.len,
            RegionDefault::PubUnknown,
            true,
            false,
        )]),
        "TX_QUEUE_MEM" => Ok(vec![(g.base, g.len, RegionDefault::PubUnknown, true, true)]),
        "SG_TX_HDRS" => Ok(vec![(
            g.base,
            g.len,
            RegionDefault::PubUnknown,
            true,
            false,
        )]),
        _ => Ok(vec![(
            g.base,
            g.len,
            RegionDefault::PubUnknown,
            g.is_sink,
            g.is_dma,
        )]),
    }
}

/// Expand M2 `func_static_refs` keys/sets so split M3 globals (such as `LIVE_NET.tls` sub-region
/// separated from `LIVE_NET.head`) appear in every function's static ref set whenever the parent
/// M2 global base is referenced.
pub fn expand_secrecy_static_refs(
    base_refs: &HashMap<u64, HashSet<u64>>,
    globals: &[StaticGlobalRegion],
) -> Result<HashMap<u64, HashSet<u64>>, String> {
    let mut expansions: Vec<(u64, Vec<u64>)> = Vec::with_capacity(globals.len());
    for g in globals {
        let bases: Vec<u64> = secrecy_global_region_specs(g)?
            .into_iter()
            .map(|(b, _, _, _, _)| b)
            .collect();
        expansions.push((g.base, bases));
    }
    let mut out = base_refs.clone();
    for refs in out.values_mut() {
        for (parent_base, sub_bases) in &expansions {
            if refs.contains(parent_base) {
                for &sb in sub_bases {
                    refs.insert(sb);
                }
            }
        }
    }
    Ok(out)
}

/// Disassemble `run_network` linearly from `run_network_rip` to its `call serve_loop` (or tail
/// `jmp serve_loop`), returning `(rsp_delta, pushed_ret_rip)` so M3's `SteadyStateLayout` matches
/// the exact hardware `RSP` and return address at `serve_loop` entry.
fn extract_run_network_serve_loop_entry(
    pe: &PeSections,
    run_network_rip: u64,
    serve_loop_rip: u64,
    sentinel_rip: u64,
) -> Result<(u64, u64), String> {
    let mut rip = run_network_rip;
    // At `run_network` entry, `call run_network` in `kernel_post_ebs` pushed an 8-byte return address.
    let mut rsp_delta: u64 = 8;
    for _ in 0..128 {
        let (inst, len) = decode_at_rip(pe.code_base, &pe.code, rip)?;
        let next = rip.wrapping_add(len as u64);
        match inst {
            X86Inst::Push { .. } => {
                rsp_delta = rsp_delta
                    .checked_add(8)
                    .ok_or_else(|| "run_network RSP delta overflow on push".to_string())?;
                rip = next;
            }
            X86Inst::Pop { .. } => {
                rsp_delta = rsp_delta
                    .checked_sub(8)
                    .ok_or_else(|| "run_network RSP delta underflow on pop".to_string())?;
                rip = next;
            }
            X86Inst::AluBin {
                bin_op: AluOp::Sub,
                width: Width::W64,
                dst: RegOrMem::Reg(REG_RSP),
                src_op: Operand::Imm(imm),
                ..
            } => {
                rsp_delta = rsp_delta
                    .checked_add(imm)
                    .ok_or_else(|| "run_network RSP delta overflow on sub rsp".to_string())?;
                rip = next;
            }
            X86Inst::AluBin {
                bin_op: AluOp::Add,
                width: Width::W64,
                dst: RegOrMem::Reg(REG_RSP),
                src_op: Operand::Imm(imm),
                ..
            } => {
                rsp_delta = rsp_delta
                    .checked_sub(imm)
                    .ok_or_else(|| "run_network RSP delta underflow on add rsp".to_string())?;
                rip = next;
            }
            X86Inst::Call { target } if target == serve_loop_rip => {
                let entry_delta = rsp_delta.checked_add(8).ok_or_else(|| {
                    "run_network RSP delta overflow on call serve_loop".to_string()
                })?;
                return Ok((entry_delta, next));
            }
            X86Inst::Jmp { target } if target == serve_loop_rip => {
                return Ok((rsp_delta, sentinel_rip));
            }
            X86Inst::Call { .. } => {
                // `boot_phase` returns with `RSP` unchanged.
                rip = next;
            }
            X86Inst::Jmp { target } => {
                rip = target;
            }
            X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => {
                return Err(format!(
                    "run_network terminated at {rip:#x} before reaching serve_loop ({serve_loop_rip:#x})"
                ));
            }
            _ => {
                rip = next;
            }
        }
    }
    Err(format!(
        "run_network exceeded 128 instructions without reaching serve_loop ({serve_loop_rip:#x})"
    ))
}

/// Construct the Milestone M3 `OwnedSteadyStateLayout` for `run_network` from `BOOTX64.EFI` and `.map`.
///
/// Reuses `m2::build_steady_state_layout` while:
/// - Carving `RAW_ORIGIN_VERIFY_TOKEN` in `.rdata` as `RegionKind::SecretRo`;
/// - Marking `LIVE_TLS_CFG`, `LIVE_NET.head`, `LIVE_NET.tls[0..128]`, and `LIVE_RENEWAL`
///   with exact `RegionDefault::StridedSecretRanges` from `M3_SECRET_FIELDS`;
/// - Marking `BUFFERS.tx`, `TX_QUEUE_MEM`, and `MMIO_NOTIFY` as `is_sink = true` per `M3_SINK_REGIONS`.
pub fn build_secrecy_steady_state_layout(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    placement: SteadyStatePlacement,
) -> Result<OwnedSteadyStateLayout, String> {
    let (layout, _) =
        build_secrecy_steady_state_layout_with_ret(pe, symbols, sentinel_rip, placement)?;
    Ok(layout)
}

/// Same as `build_secrecy_steady_state_layout`, also returning `ret_addr_node`.
pub fn build_secrecy_steady_state_layout_with_ret(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    placement: SteadyStatePlacement,
) -> Result<(OwnedSteadyStateLayout, u16), String> {
    let globals = collect_steady_state_globals(symbols)?;
    let (mut layout, ret_addr_node) =
        build_steady_state_layout(pe, symbols, sentinel_rip, &globals, placement)?;
    if layout.regions.first().map(|r| r.kind) != Some(RegionKind::StackFrame) {
        return Err("expected region 0 to be RegionKind::StackFrame".to_string());
    }
    // Pin root StackFrame (region 0) to start `Secret` in M3 steady state.
    layout.regions[0].default_class = RegionDefault::Secret;

    let find_global = |name: &str| -> Result<&StaticGlobalRegion, String> {
        globals
            .iter()
            .find(|g| g.name == name)
            .ok_or_else(|| format!("missing M2 global `{name}`"))
    };

    // 1. Partition `.rdata` (region 2) around `RAW_ORIGIN_VERIFY_TOKEN` (`SecretRo`, 64 B).
    let rdata_parts = secrecy_rdata_region_specs(pe, symbols)?;
    if pe.rdata.is_empty() || layout.regions.len() <= 2 {
        return Err("missing .rdata region in M2 layout".to_string());
    }
    assert_region_idx_unreferenced(&layout, 2)?;
    let (first_kind, first_base, first_len) = rdata_parts[0];
    let fb = intern_const_u64(&mut layout.func_nodes, first_base)?;
    let fl = intern_const_u64(&mut layout.func_nodes, first_len)?;
    layout.regions[2] = MemRegionSpec {
        kind: first_kind,
        base_node: fb,
        len_node: fl,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    };
    for &(kind, base, len) in &rdata_parts[1..] {
        let bn = intern_const_u64(&mut layout.func_nodes, base)?;
        let ln = intern_const_u64(&mut layout.func_nodes, len)?;
        layout.regions.push(MemRegionSpec {
            kind,
            base_node: bn,
            len_node: ln,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        });
    }

    // 2. Annotate `LIVE_TLS_CFG` (`0x3000` B) and `LIVE_DRBG` (`48` B).
    let tls_cfg_g = find_global("LIVE_TLS_CFG")?;
    let tls_cfg_specs = secrecy_global_region_specs(tls_cfg_g)?;
    let tls_cfg_idx = find_region_idx_by_base_len(&layout, tls_cfg_g.base, tls_cfg_g.len)?;
    layout.regions[tls_cfg_idx].default_class = tls_cfg_specs[0].2;

    let drbg_g = find_global("LIVE_DRBG")?;
    let drbg_specs = secrecy_global_region_specs(drbg_g)?;
    let drbg_idx = find_region_idx_by_base_len(&layout, drbg_g.base, drbg_g.len)?;
    layout.regions[drbg_idx].default_class = drbg_specs[0].2;

    // 3. Split M2 `LIVE_NET.tls` (`0x15d468` B = head + pool) into `LIVE_NET.head` & `LIVE_NET.tls`.
    let m2_net_tls_g = find_global("LIVE_NET.tls")?;
    let net_tls_specs = secrecy_global_region_specs(m2_net_tls_g)?;
    let net_head_idx = find_region_idx_by_base_len(&layout, m2_net_tls_g.base, m2_net_tls_g.len)?;
    assert_region_idx_unreferenced(&layout, net_head_idx as u8)?;
    let head_len_n = intern_const_u64(&mut layout.func_nodes, net_tls_specs[0].1)?;
    layout.regions[net_head_idx].len_node = head_len_n;
    layout.regions[net_head_idx].default_class = net_tls_specs[0].2;

    let tls_pool_b = intern_const_u64(&mut layout.func_nodes, net_tls_specs[1].0)?;
    let tls_pool_l = intern_const_u64(&mut layout.func_nodes, net_tls_specs[1].1)?;
    layout.regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: tls_pool_b,
        len_node: tls_pool_l,
        default_class: net_tls_specs[1].2,
        is_sink: false,
        is_dma: false,
    });

    // 4. Mark attacker-visible memory sinks: `BUFFERS.tx` (`is_dma = false`) & `TX_QUEUE_MEM` (`is_dma = true`).
    let buf_tx_g = find_global("BUFFERS.tx")?;
    let buf_tx_specs = secrecy_global_region_specs(buf_tx_g)?;
    let tx_idx = find_region_idx_by_base_len(&layout, buf_tx_g.base, buf_tx_g.len)?;
    layout.regions[tx_idx].is_sink = buf_tx_specs[0].3;
    layout.regions[tx_idx].is_dma = buf_tx_specs[0].4;

    let txq_g = find_global("TX_QUEUE_MEM")?;
    let txq_specs = secrecy_global_region_specs(txq_g)?;
    let txq_idx = find_region_idx_by_base_len(&layout, txq_g.base, txq_g.len)?;
    layout.regions[txq_idx].is_sink = txq_specs[0].3;
    layout.regions[txq_idx].is_dma = txq_specs[0].4;

    let mmio_idx = find_region_idx_by_base_len(
        &layout,
        placement.mmio_notify_base,
        crate::steady_state::MMIO_NOTIFY_LEN,
    )?;
    layout.regions[mmio_idx].is_sink = true;
    layout.regions[mmio_idx].is_dma = false;

    let lapic_idx = find_region_idx_by_base_len(
        &layout,
        uws_ct_dag::pe::MMIO_LAPIC_BASE,
        crate::steady_state::MMIO_LAPIC_LEN,
    )?;
    layout.regions[lapic_idx].is_sink = true;
    layout.regions[lapic_idx].is_dma = true;

    let ctrl_r_idx = find_region_idx_by_base_len(
        &layout,
        uws_ct_dag::pe::CORE0_CTRL_READ_BASE,
        crate::steady_state::CORE0_CTRL_READ_LEN,
    )?;
    layout.regions[ctrl_r_idx].is_sink = false;
    layout.regions[ctrl_r_idx].is_dma = true;

    let ctrl_w_idx = find_region_idx_by_base_len(
        &layout,
        uws_ct_dag::pe::CORE0_CTRL_WRITE_BASE,
        crate::steady_state::CORE0_CTRL_WRITE_LEN,
    )?;
    layout.regions[ctrl_w_idx].is_sink = true;
    layout.regions[ctrl_w_idx].is_dma = false;

    if let Ok(sg_hdrs_g) = find_global("SG_TX_HDRS") {
        let sg_idx = find_region_idx_by_base_len(&layout, sg_hdrs_g.base, sg_hdrs_g.len)?;
        layout.regions[sg_idx].is_sink = true;
        layout.regions[sg_idx].is_dma = false;
    }

    for (base, len, def, is_sink, is_dma) in [
        (
            uws_ct_dag::pe::BUDDY_TX_PUB_BASE,
            crate::steady_state::BUDDY_TX_PUB_LEN,
            RegionDefault::PubUnknown,
            true,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_TX_SEC_BASE,
            crate::steady_state::BUDDY_TX_SEC_LEN,
            RegionDefault::Secret,
            false,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_TX_CT_BASE,
            crate::steady_state::BUDDY_TX_CT_LEN,
            RegionDefault::PubUnknown,
            true,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_PUB_BASE,
            crate::steady_state::BUDDY_RX_PUB_LEN,
            RegionDefault::PubUnknown,
            false,
            true,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_SEC_BASE,
            crate::steady_state::BUDDY_RX_SEC_LEN,
            RegionDefault::Secret,
            false,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_CT_BASE,
            crate::steady_state::BUDDY_RX_CT_LEN,
            RegionDefault::PubUnknown,
            false,
            true,
        ),
    ] {
        let r_idx = find_region_idx_by_base_len(&layout, base, len)?;
        layout.regions[r_idx].default_class = def;
        layout.regions[r_idx].is_sink = is_sink;
        layout.regions[r_idx].is_dma = is_dma;
    }

    // Switch M3 root to `serve_loop(nic, content, not_after_unix)` (`R8` = public `u64`),
    // matching `run_network`'s exact hardware `RSP` delta and pushed return RIP at `call serve_loop`.
    let run_network_rip = layout.run_network_rip;
    let serve_loop_rip = find_symbol_vma(symbols, "10serve_loop")?;
    let (serve_loop_rsp_delta, serve_loop_ret_rip) =
        extract_run_network_serve_loop_entry(pe, run_network_rip, serve_loop_rip, sentinel_rip)?;
    let non_isr_floor = placement.non_isr_stack_floor();
    if serve_loop_rsp_delta < 8
        || !serve_loop_rsp_delta.is_multiple_of(8)
        || placement.stack_top <= non_isr_floor + serve_loop_rsp_delta
    {
        return Err(format!(
            "invalid run_network -> serve_loop RSP delta {serve_loop_rsp_delta}"
        ));
    }
    let serve_loop_rsp = placement.stack_top - serve_loop_rsp_delta;
    let serve_loop_ret_node = intern_const_u64(&mut layout.func_nodes, serve_loop_ret_rip)?;
    let serve_loop_frame_len_node =
        intern_const_u64(&mut layout.func_nodes, serve_loop_rsp - non_isr_floor)?;
    let serve_loop_ret_slot_node = intern_const_u64(&mut layout.func_nodes, serve_loop_rsp)?;

    layout.regions[0].len_node = serve_loop_frame_len_node;
    layout.regions[1].kind = RegionKind::StackRetAddr {
        ret_node: serve_loop_ret_node,
    };
    layout.regions[1].base_node = serve_loop_ret_slot_node;
    // Cover `run_network`'s live caller frame (`[serve_loop_rsp + 8 .. stack_top)`), which includes
    // `serve_loop`'s Win64 32-byte caller home space `[rsp + 8 .. rsp + 40)`.
    if serve_loop_rsp_delta > 8 {
        let caller_frame_b = intern_const_u64(&mut layout.func_nodes, serve_loop_rsp + 8)?;
        let caller_frame_l = intern_const_u64(&mut layout.func_nodes, serve_loop_rsp_delta - 8)?;
        layout.regions.push(MemRegionSpec {
            kind: RegionKind::BufferRw,
            base_node: caller_frame_b,
            len_node: caller_frame_l,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        });
    }

    layout.run_network_rip = serve_loop_rip;
    layout.sentinel_rip = serve_loop_ret_rip;
    layout.entry_core.rip = serve_loop_rip;
    uws_ct_dag::dag::write_reg_local(
        &mut layout.entry_core.regs,
        REG_RSP,
        Width::W64,
        true,
        uws_ct_dag::dag::abs_word_const(serve_loop_rsp),
    );
    let not_after_var = layout.num_func_vars;
    layout.num_func_vars = not_after_var
        .checked_add(1)
        .ok_or_else(|| "func_vars overflow for serve_loop not_after_unix".to_string())?;
    let not_after_node = layout.func_nodes.len() as u16;
    layout.func_nodes.push(SymNode::Var(not_after_var));
    uws_ct_dag::dag::write_reg_local(
        &mut layout.entry_core.regs,
        uws_ct_dag::dag::REG_R8,
        Width::W64,
        true,
        uws_ct_dag::dag::abs_word_from_node(not_after_node),
    );

    for (i, r) in layout.regions.iter().enumerate() {
        if !check_region_wf(*r, layout.func_nodes.len()) {
            return Err(format!(
                "constructed M3 region {i} failed check_region_wf: {r:?}"
            ));
        }
    }
    verify_regions_disjoint_or_permitted(&layout)?;

    let _ = ret_addr_node;
    Ok((layout, serve_loop_ret_node))
}

/// Construct the Milestone M3 Root A (`--features pod-vault`) `OwnedSteadyStateLayout` for
/// `frontend_serve_loop(nic, content, not_after_unix)` with `LIVE_TLS_CFG` **strictly omitted**!
pub fn build_frontend_secrecy_layout_with_ret(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    placement: SteadyStatePlacement,
) -> Result<(OwnedSteadyStateLayout, u16), String> {
    let globals = crate::steady_state::collect_frontend_globals(symbols)?;
    let (mut layout, ret_addr_node) = crate::steady_state::build_frontend_serve_loop_safety_layout(
        pe,
        symbols,
        sentinel_rip,
        &globals,
        placement,
    )?;
    if layout.regions.first().map(|r| r.kind) != Some(RegionKind::StackFrame) {
        return Err("expected region 0 to be RegionKind::StackFrame".to_string());
    }
    layout.regions[0].default_class = RegionDefault::Secret;

    let find_global = |name: &str| -> Result<&StaticGlobalRegion, String> {
        globals
            .iter()
            .find(|g| g.name == name)
            .ok_or_else(|| format!("missing pod-vault Frontend global `{name}`"))
    };

    // 1. Partition `.rdata` (region 2) around `RAW_ORIGIN_VERIFY_TOKEN` (`SecretRo`, 64 B).
    let rdata_parts = secrecy_rdata_region_specs(pe, symbols)?;
    if pe.rdata.is_empty() || layout.regions.len() <= 2 {
        return Err("missing .rdata region in pod-vault Frontend layout".to_string());
    }
    assert_region_idx_unreferenced(&layout, 2)?;
    let (first_kind, first_base, first_len) = rdata_parts[0];
    let fb = intern_const_u64(&mut layout.func_nodes, first_base)?;
    let fl = intern_const_u64(&mut layout.func_nodes, first_len)?;
    layout.regions[2] = MemRegionSpec {
        kind: first_kind,
        base_node: fb,
        len_node: fl,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    };
    for &(kind, base, len) in &rdata_parts[1..] {
        let bn = intern_const_u64(&mut layout.func_nodes, base)?;
        let ln = intern_const_u64(&mut layout.func_nodes, len)?;
        layout.regions.push(MemRegionSpec {
            kind,
            base_node: bn,
            len_node: ln,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        });
    }

    // 2. Annotate `LIVE_DRBG` (NO `LIVE_TLS_CFG` on Frontend Core `2p`!).
    let drbg_g = find_global("LIVE_DRBG")?;
    let drbg_specs = secrecy_global_region_specs(drbg_g)?;
    let drbg_idx = find_region_idx_by_base_len(&layout, drbg_g.base, drbg_g.len)?;
    layout.regions[drbg_idx].default_class = drbg_specs[0].2;

    // 3. Split `LIVE_NET.tls` into `LIVE_NET.head` (`isn_secret`) & `LIVE_NET.tls` pool.
    let m2_net_tls_g = find_global("LIVE_NET.tls")?;
    let net_tls_specs = secrecy_global_region_specs(m2_net_tls_g)?;
    let net_head_idx = find_region_idx_by_base_len(&layout, m2_net_tls_g.base, m2_net_tls_g.len)?;
    assert_region_idx_unreferenced(&layout, net_head_idx as u8)?;
    let head_len_n = intern_const_u64(&mut layout.func_nodes, net_tls_specs[0].1)?;
    layout.regions[net_head_idx].len_node = head_len_n;
    layout.regions[net_head_idx].default_class = net_tls_specs[0].2;

    let tls_pool_b = intern_const_u64(&mut layout.func_nodes, net_tls_specs[1].0)?;
    let tls_pool_l = intern_const_u64(&mut layout.func_nodes, net_tls_specs[1].1)?;
    layout.regions.push(MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: tls_pool_b,
        len_node: tls_pool_l,
        default_class: net_tls_specs[1].2,
        is_sink: false,
        is_dma: false,
    });

    // 4. Mark Frontend sinks & buddy slabs.
    let buf_tx_g = find_global("BUFFERS.tx")?;
    let buf_tx_specs = secrecy_global_region_specs(buf_tx_g)?;
    let tx_idx = find_region_idx_by_base_len(&layout, buf_tx_g.base, buf_tx_g.len)?;
    layout.regions[tx_idx].is_sink = buf_tx_specs[0].3;
    layout.regions[tx_idx].is_dma = buf_tx_specs[0].4;

    let txq_g = find_global("TX_QUEUE_MEM")?;
    let txq_specs = secrecy_global_region_specs(txq_g)?;
    let txq_idx = find_region_idx_by_base_len(&layout, txq_g.base, txq_g.len)?;
    layout.regions[txq_idx].is_sink = txq_specs[0].3;
    layout.regions[txq_idx].is_dma = txq_specs[0].4;

    let mmio_idx = find_region_idx_by_base_len(
        &layout,
        placement.mmio_notify_base,
        crate::steady_state::MMIO_NOTIFY_LEN,
    )?;
    layout.regions[mmio_idx].is_sink = true;
    layout.regions[mmio_idx].is_dma = false;

    let lapic_idx = find_region_idx_by_base_len(
        &layout,
        uws_ct_dag::pe::MMIO_LAPIC_BASE,
        crate::steady_state::MMIO_LAPIC_LEN,
    )?;
    layout.regions[lapic_idx].is_sink = true;
    layout.regions[lapic_idx].is_dma = true;

    let ctrl_r_idx = find_region_idx_by_base_len(
        &layout,
        uws_ct_dag::pe::CORE0_CTRL_READ_BASE,
        crate::steady_state::CORE0_CTRL_READ_LEN,
    )?;
    layout.regions[ctrl_r_idx].is_sink = false;
    layout.regions[ctrl_r_idx].is_dma = true;

    let ctrl_w_idx = find_region_idx_by_base_len(
        &layout,
        uws_ct_dag::pe::CORE0_CTRL_WRITE_BASE,
        crate::steady_state::CORE0_CTRL_WRITE_LEN,
    )?;
    layout.regions[ctrl_w_idx].is_sink = true;
    layout.regions[ctrl_w_idx].is_dma = false;

    if let Ok(sg_hdrs_g) = find_global("SG_TX_HDRS") {
        let sg_idx = find_region_idx_by_base_len(&layout, sg_hdrs_g.base, sg_hdrs_g.len)?;
        layout.regions[sg_idx].is_sink = true;
        layout.regions[sg_idx].is_dma = false;
    }

    for (base, len, def, is_sink, is_dma) in [
        (
            uws_ct_dag::pe::BUDDY_TX_PUB_BASE,
            crate::steady_state::BUDDY_TX_PUB_LEN,
            RegionDefault::PubUnknown,
            true,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_TX_SEC_BASE,
            crate::steady_state::BUDDY_TX_SEC_LEN,
            RegionDefault::Secret,
            false,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_TX_CT_BASE,
            crate::steady_state::BUDDY_TX_CT_LEN,
            RegionDefault::PubUnknown,
            true,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_PUB_BASE,
            crate::steady_state::BUDDY_RX_PUB_LEN,
            RegionDefault::PubUnknown,
            false,
            true,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_SEC_BASE,
            crate::steady_state::BUDDY_RX_SEC_LEN,
            RegionDefault::Secret,
            false,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_CT_BASE,
            crate::steady_state::BUDDY_RX_CT_LEN,
            RegionDefault::PubUnknown,
            false,
            true,
        ),
    ] {
        let r_idx = find_region_idx_by_base_len(&layout, base, len)?;
        layout.regions[r_idx].default_class = def;
        layout.regions[r_idx].is_sink = is_sink;
        layout.regions[r_idx].is_dma = is_dma;
    }

    for (i, r) in layout.regions.iter().enumerate() {
        if !check_region_wf(*r, layout.func_nodes.len()) {
            return Err(format!(
                "constructed pod-vault Frontend M3 region {i} failed check_region_wf: {r:?}"
            ));
        }
    }
    verify_regions_disjoint_or_permitted(&layout)?;
    Ok((layout, ret_addr_node))
}

/// Construct the Milestone M3 Root B (`--features pod-vault`) `OwnedSteadyStateLayout` for
/// `pod_vault_worker_loop(content)` with NIC/MMIO/`LIVE_NET` **strictly omitted**!
pub fn build_pod_vault_secrecy_layout_with_ret(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    placement: SteadyStatePlacement,
) -> Result<(OwnedSteadyStateLayout, u16), String> {
    let globals = crate::steady_state::collect_pod_vault_globals(symbols)?;
    let (mut layout, ret_addr_node) = crate::steady_state::build_pod_vault_safety_layout(
        pe,
        symbols,
        sentinel_rip,
        &globals,
        placement,
    )?;
    if layout.regions.first().map(|r| r.kind) != Some(RegionKind::StackFrame) {
        return Err("expected region 0 to be RegionKind::StackFrame".to_string());
    }
    layout.regions[0].default_class = RegionDefault::Secret;

    let find_global = |name: &str| -> Result<&StaticGlobalRegion, String> {
        globals
            .iter()
            .find(|g| g.name == name)
            .ok_or_else(|| format!("missing pod-vault Vault global `{name}`"))
    };

    // 1. Partition `.rdata` (region 2) around `RAW_ORIGIN_VERIFY_TOKEN` (`SecretRo`, 64 B).
    let rdata_parts = secrecy_rdata_region_specs(pe, symbols)?;
    if pe.rdata.is_empty() || layout.regions.len() <= 2 {
        return Err("missing .rdata region in pod-vault Vault layout".to_string());
    }
    assert_region_idx_unreferenced(&layout, 2)?;
    let (first_kind, first_base, first_len) = rdata_parts[0];
    let fb = intern_const_u64(&mut layout.func_nodes, first_base)?;
    let fl = intern_const_u64(&mut layout.func_nodes, first_len)?;
    layout.regions[2] = MemRegionSpec {
        kind: first_kind,
        base_node: fb,
        len_node: fl,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    };
    for &(kind, base, len) in &rdata_parts[1..] {
        let bn = intern_const_u64(&mut layout.func_nodes, base)?;
        let ln = intern_const_u64(&mut layout.func_nodes, len)?;
        layout.regions.push(MemRegionSpec {
            kind,
            base_node: bn,
            len_node: ln,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        });
    }

    // 2. Annotate `LIVE_TLS_CFG` (`0x3000` B) and `LIVE_DRBG` (`48` B).
    let tls_cfg_g = find_global("LIVE_TLS_CFG")?;
    let tls_cfg_specs = secrecy_global_region_specs(tls_cfg_g)?;
    let tls_cfg_idx = find_region_idx_by_base_len(&layout, tls_cfg_g.base, tls_cfg_g.len)?;
    layout.regions[tls_cfg_idx].default_class = tls_cfg_specs[0].2;

    let drbg_g = find_global("LIVE_DRBG")?;
    let drbg_specs = secrecy_global_region_specs(drbg_g)?;
    let drbg_idx = find_region_idx_by_base_len(&layout, drbg_g.base, drbg_g.len)?;
    layout.regions[drbg_idx].default_class = drbg_specs[0].2;

    // 3. Mark Vault sinks (`MMIO_LAPIC`, `BUDDY_TX_PUB`, `BUDDY_TX_CT`) & buddy slabs.
    let lapic_idx = find_region_idx_by_base_len(
        &layout,
        uws_ct_dag::pe::MMIO_LAPIC_BASE,
        crate::steady_state::MMIO_LAPIC_LEN,
    )?;
    layout.regions[lapic_idx].is_sink = true;
    layout.regions[lapic_idx].is_dma = true;

    let ctrl_r_idx = find_region_idx_by_base_len(
        &layout,
        uws_ct_dag::pe::CORE0_CTRL_READ_BASE,
        crate::steady_state::CORE0_CTRL_READ_LEN,
    )?;
    layout.regions[ctrl_r_idx].is_sink = false;
    layout.regions[ctrl_r_idx].is_dma = true;

    for (base, len, def, is_sink, is_dma) in [
        (
            uws_ct_dag::pe::BUDDY_TX_PUB_BASE,
            crate::steady_state::BUDDY_TX_PUB_LEN,
            RegionDefault::PubUnknown,
            true,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_TX_SEC_BASE,
            crate::steady_state::BUDDY_TX_SEC_LEN,
            RegionDefault::Secret,
            false,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_TX_CT_BASE,
            crate::steady_state::BUDDY_TX_CT_LEN,
            RegionDefault::PubUnknown,
            true,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_PUB_BASE,
            crate::steady_state::BUDDY_RX_PUB_LEN,
            RegionDefault::PubUnknown,
            false,
            true,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_SEC_BASE,
            crate::steady_state::BUDDY_RX_SEC_LEN,
            RegionDefault::Secret,
            false,
            false,
        ),
        (
            uws_ct_dag::pe::BUDDY_RX_CT_BASE,
            crate::steady_state::BUDDY_RX_CT_LEN,
            RegionDefault::PubUnknown,
            false,
            true,
        ),
    ] {
        let r_idx = find_region_idx_by_base_len(&layout, base, len)?;
        layout.regions[r_idx].default_class = def;
        layout.regions[r_idx].is_sink = is_sink;
        layout.regions[r_idx].is_dma = is_dma;
    }

    for (i, r) in layout.regions.iter().enumerate() {
        if !check_region_wf(*r, layout.func_nodes.len()) {
            return Err(format!(
                "constructed pod-vault Vault M3 region {i} failed check_region_wf: {r:?}"
            ));
        }
    }
    verify_regions_disjoint_or_permitted(&layout)?;
    Ok((layout, ret_addr_node))
}

// ============================================================================
// Step 3: Steady-State RP-1..RP-8 Resolver & Binary Call-Graph Audit
// ============================================================================

type DecodedInsn = (u64, X86Inst, usize);

struct ReachableFunc {
    symbol: String,
    insns: Vec<DecodedInsn>,
}

fn collect_reachable_steady_state_funcs(
    pe: &PeSections,
    symbols: &[(u64, String)],
    root_rip: u64,
) -> Result<Vec<ReachableFunc>, String> {
    let mut queue: VecDeque<u64> = VecDeque::new();
    let mut seen: HashSet<u64> = HashSet::new();
    let mut funcs = Vec::new();
    queue.push_back(root_rip);
    seen.insert(root_rip);

    while let Some(f_rip) = queue.pop_front() {
        if is_dead_panic_symbol(symbols, f_rip) {
            continue;
        }
        let mut visited_insts: HashSet<u64> = HashSet::new();
        let mut work = vec![f_rip];
        let mut insns = Vec::new();

        while let Some(mut rip) = work.pop() {
            while visited_insts.insert(rip) {
                let (inst, len) = decode_at_rip(pe.code_base, &pe.code, rip)?;
                let next = rip.wrapping_add(len as u64);
                insns.push((rip, inst, len));
                match inst {
                    X86Inst::Jmp { target } => {
                        if !visited_insts.contains(&target) {
                            work.push(target);
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if !visited_insts.contains(&target) {
                            work.push(target);
                        }
                        rip = next;
                    }
                    X86Inst::Call { target } => {
                        if !is_dead_panic_symbol(symbols, target) && seen.insert(target) {
                            queue.push_back(target);
                        }
                        rip = next;
                    }
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => break,
                    X86Inst::Hlt => {
                        if !visited_insts.contains(&next) {
                            work.push(next);
                        }
                        break;
                    }
                    _ => rip = next,
                }
            }
        }
        insns.sort_unstable_by_key(|&(r, _, _)| r);
        let sym_name = find_symbol_for_rip(symbols, f_rip)
            .map(|(_, s)| s.to_string())
            .unwrap_or_else(|| format!("<unknown@{f_rip:#x}>"));
        funcs.push(ReachableFunc {
            symbol: sym_name,
            insns,
        });
    }
    Ok(funcs)
}

fn find_linear_window(
    insns: &[DecodedInsn],
    target_rip: u64,
    lookback: usize,
) -> Result<(usize, &[DecodedInsn]), String> {
    let idx = insns
        .binary_search_by_key(&target_rip, |&(r, _, _)| r)
        .map_err(|_| format!("RIP {target_rip:#x} not found in function insns"))?;
    let start = idx.saturating_sub(lookback);
    Ok((idx, &insns[start..=idx]))
}

fn dst_reg_written_by(inst: &X86Inst) -> Option<u8> {
    match *inst {
        X86Inst::Mov {
            dst: RegOrMem::Reg(r),
            ..
        }
        | X86Inst::AluBin {
            dst: RegOrMem::Reg(r),
            ..
        }
        | X86Inst::AluUnary {
            dst: RegOrMem::Reg(r),
            ..
        } => Some(r),
        X86Inst::Lea { dst_reg, .. }
        | X86Inst::Movzx { dst_reg, .. }
        | X86Inst::Movsx { dst_reg, .. }
        | X86Inst::Cmovcc { dst_reg, .. }
        | X86Inst::Pop { dst_reg } => Some(dst_reg),
        _ => None,
    }
}

fn is_win64_callee_saved(reg: u8) -> bool {
    matches!(
        reg,
        REG_RBX | REG_RBP | REG_RSI | REG_RDI | REG_R12 | REG_R13 | REG_R14 | REG_R15
    )
}

/// Extract stack-buffer pointer (`StackAddr` preferred, else non-clobbered callee-saved `Reg`)
/// passed in Win64 argument register `arg_reg` prior to a direct `Call`.
fn extract_stack_buf_arg(
    insns: &[(u64, X86Inst, usize)],
    call_rip: u64,
    arg_reg: u8,
) -> Result<ReleaseValSource, String> {
    let (_, win) = find_linear_window(insns, call_rip, 40)?;
    let mut tracked_reg = arg_reg;
    let mut tracked_is_callee_saved_copy = false;
    let mut clobbered_since_copy: HashSet<u8> = HashSet::new();

    for &(r_rip, inst, _) in win[..win.len() - 1].iter().rev() {
        match inst {
            X86Inst::Jmp { .. } | X86Inst::Jcc { .. } => break,
            X86Inst::Call { .. } => {
                if !is_win64_callee_saved(tracked_reg) {
                    break;
                }
            }
            X86Inst::Lea { dst_reg, addr, .. }
                if dst_reg == tracked_reg
                    && !addr.rip_rel
                    && addr.base == Some(REG_RSP)
                    && addr.index.is_none()
                    && addr.disp >= 0 =>
            {
                let disp = u32::try_from(addr.disp)
                    .map_err(|_| format!("LEA stack disp overflow at {r_rip:#x}: {}", addr.disp))?;
                return Ok(ReleaseValSource::StackAddr { disp });
            }
            X86Inst::Mov {
                width: Width::W64,
                dst: RegOrMem::Reg(d),
                src_op: Operand::Reg(src),
                ..
            } if d == tracked_reg => {
                tracked_reg = src;
                tracked_is_callee_saved_copy =
                    is_win64_callee_saved(src) && !clobbered_since_copy.contains(&src);
            }
            other => {
                if let Some(wr) = dst_reg_written_by(&other) {
                    if wr == REG_RSP {
                        break;
                    }
                    clobbered_since_copy.insert(wr);
                    if wr == tracked_reg {
                        break;
                    }
                }
            }
        }
    }

    if tracked_is_callee_saved_copy && !clobbered_since_copy.contains(&tracked_reg) {
        return Ok(ReleaseValSource::Reg {
            reg: tracked_reg,
            width: Width::W64,
        });
    }
    Err(format!(
        "could not resolve stack/callee-saved arg register {arg_reg} prior to call {call_rip:#x}"
    ))
}

/// Extract 8-byte ASCII domain tag loaded into `%rdx` prior to `call hardware_entropy_32`.
fn extract_entropy_tag(
    insns: &[(u64, X86Inst, usize)],
    call_rip: u64,
) -> Result<Option<[u8; 8]>, String> {
    let (_, win) = find_linear_window(insns, call_rip, 16)?;
    for &(_, inst, _) in win[..win.len() - 1].iter().rev() {
        match inst {
            X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } => break,
            X86Inst::Mov {
                width: Width::W64,
                dst: RegOrMem::Reg(REG_RDX),
                src_op: Operand::Imm(imm),
                ..
            } => return Ok(Some(imm.to_le_bytes())),
            other if dst_reg_written_by(&other) == Some(REG_RDX) => return Ok(None),
            _ => {}
        }
    }
    Ok(None)
}

fn resolve_decrypt_fallthrough(
    insns: &[(u64, X86Inst, usize)],
    call_rip: u64,
    expected_ptr_reg: u8,
    max_len: u64,
) -> Result<(u64, ReleaseWhat), String> {
    let (idx, win) = find_linear_window(insns, call_rip, 10)?;
    let mut store_info: Option<(usize, u8)> = None;
    for (wi, &(_, inst, _)) in win[..win.len() - 1].iter().enumerate().rev() {
        match inst {
            X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } => break,
            X86Inst::Mov {
                width: Width::W64,
                dst: RegOrMem::Mem(addr),
                src_op: Operand::Reg(reg),
                ..
            } if !addr.rip_rel
                && addr.base == Some(REG_RSP)
                && addr.index.is_none()
                && addr.disp == 0x28 =>
            {
                store_info = Some((wi, reg));
                break;
            }
            _ => {}
        }
    }
    let (store_idx, ptr_reg) = store_info.ok_or_else(|| {
        format!("decrypt_tls13_record caller at {call_rip:#x} missing [rsp+0x28] ptr store")
    })?;
    let mut stack_disp_opt: Option<u32> = None;
    for &(_, inst, _) in win[..store_idx].iter().rev() {
        match inst {
            X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } => break,
            X86Inst::Lea { dst_reg, addr, .. }
                if dst_reg == ptr_reg
                    && !addr.rip_rel
                    && addr.base == Some(REG_RSP)
                    && addr.index.is_none()
                    && addr.disp >= 0 =>
            {
                stack_disp_opt = Some(
                    u32::try_from(addr.disp)
                        .map_err(|_| format!("invalid stack addr disp {}", addr.disp))?,
                );
                break;
            }
            _ => {}
        }
    }
    let ptr_src = if let Some(disp) = stack_disp_opt {
        ReleaseValSource::StackAddr { disp }
    } else {
        let is_win64_nv = matches!(ptr_reg, 3 | 5 | 6 | 7 | 12 | 13 | 14 | 15);
        if ptr_reg != expected_ptr_reg && !is_win64_nv {
            return Err(format!(
                "decrypt_tls13_record caller at {call_rip:#x} stored volatile reg {ptr_reg} (expected {expected_ptr_reg} or Win64 NV)"
            ));
        }
        ReleaseValSource::Reg {
            reg: ptr_reg,
            width: Width::W64,
        }
    };
    // Look right after `call` for `cmp $[0|1], sret_disp(%rsp)` followed immediately by `Jcc` (`je`/`jne`).
    for k in (idx + 1)..insns.len().min(idx + 5) {
        if let X86Inst::AluBin {
            bin_op: AluOp::Cmp,
            dst: RegOrMem::Mem(addr),
            ..
        } = insns[k].1
            && !addr.rip_rel
            && addr.base == Some(REG_RSP)
            && addr.index.is_none()
            && addr.disp >= 0
            && let Some((j_rip, X86Inst::Jcc { .. }, j_len)) = insns.get(k + 1).copied()
        {
            let sret_tag_disp =
                u32::try_from(addr.disp).map_err(|_| format!("invalid sret disp {}", addr.disp))?;
            let fallthrough_rip = j_rip + (j_len as u64);
            let what = ReleaseWhat::MemSlice {
                ptr_src,
                len_src: ReleaseValSource::StackSlot {
                    disp: sret_tag_disp + 16,
                    width: Width::W64,
                },
                max_len,
            };
            return Ok((fallthrough_rip, what));
        }
    }
    Err(format!(
        "decrypt_tls13_record caller at {call_rip:#x} missing Option Some-check fallthrough"
    ))
}

fn find_single_ret_epilogue_before_pop_rsi(func: &ReachableFunc) -> Result<u64, String> {
    let rets: Vec<u64> = func
        .insns
        .iter()
        .filter_map(|&(r, inst, _)| matches!(inst, X86Inst::Ret).then_some(r))
        .collect();
    if rets.len() != 1 {
        return Err(format!(
            "{} expected 1 Ret, found {}",
            func.symbol,
            rets.len()
        ));
    }
    let ret_idx = func
        .insns
        .binary_search_by_key(&rets[0], |&(r, _, _)| r)
        .map_err(|_| "ret index missing".to_string())?;
    let mut k = ret_idx;
    let mut saw_pop_rsi = false;
    while k > 0 {
        k -= 1;
        match func.insns[k].1 {
            X86Inst::Pop { dst_reg } => {
                if dst_reg == REG_RSI {
                    saw_pop_rsi = true;
                }
            }
            X86Inst::AluBin {
                bin_op: AluOp::Add,
                width: Width::W64,
                dst: RegOrMem::Reg(REG_RSP),
                ..
            } if saw_pop_rsi => {
                return Ok(func.insns[k].0);
            }
            _ => break,
        }
    }
    Err(format!(
        "{} epilogue before `pop %rsi` not found near {:#x}",
        func.symbol, rets[0]
    ))
}

fn find_before_add_rsi_imm(func: &ReachableFunc, imm: u64) -> Result<u64, String> {
    let epilogue_rip = find_single_ret_epilogue_before_pop_rsi(func)?;
    let ep_idx = func
        .insns
        .binary_search_by_key(&epilogue_rip, |&(r, _, _)| r)
        .map_err(|_| "epilogue index missing".to_string())?;
    let start = ep_idx.saturating_sub(8);
    let mut matches = Vec::new();
    for &(rip, inst, _) in &func.insns[start..ep_idx] {
        if let X86Inst::AluBin {
            bin_op: AluOp::Add,
            width: Width::W64,
            dst: RegOrMem::Reg(REG_RSI),
            src_op: Operand::Imm(v),
            ..
        } = inst
            && v == imm
        {
            matches.push(rip);
        }
    }
    if matches.len() == 1 {
        Ok(matches[0])
    } else {
        Err(format!(
            "{} expected unique `add ${imm}, %rsi` in 8 insns before {epilogue_rip:#x}, found {}",
            func.symbol,
            matches.len()
        ))
    }
}

fn find_policy_index<F>(pred: F) -> Option<usize>
where
    F: Fn(&ReleasePointPolicy) -> bool,
{
    M3_RELEASE_POINTS.iter().position(pred)
}

fn make_resolved(
    policy_idx: usize,
    rip: u64,
    what: ReleaseWhat,
    entropy_tag: Option<String>,
) -> ResolvedReleasePoint {
    let pol = &M3_RELEASE_POINTS[policy_idx];
    ResolvedReleasePoint {
        policy_idx,
        spec: ReleasePointSpec {
            id: pol.rp_id,
            rip,
            what,
        },
        max_bytes: pol.shape.max_bytes(),
        rp_name: pol.rp_name,
        contract_ref: pol.contract_ref,
        symbol: pol.symbol,
        what_released: pol.what_released,
        entropy_tag,
    }
}

/// Resolve and audit every steady-state release point (`RP-1..RP-8`) on `BOOTX64.EFI`
/// (`RP-9`/`RP-10` cover `boot_phase` policy only).
/// Fails closed on any unaccounted `ct_release_*`, `decrypt_tls13_record`, `x25519_basepoint`,
/// `seal_resumption_ticket`, or `hardware_entropy_32` call reachable from `run_network`.
pub fn resolve_secrecy_release_points(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<Vec<ResolvedReleasePoint>, String> {
    let serve_loop_rip = find_symbol_vma(symbols, "10serve_loop")?;
    resolve_secrecy_release_points_for_roots(pe, symbols, &[serve_loop_rip])
}

/// Resolve and audit every steady-state release point (`RP-1..RP-8`) across the dual
/// `--features pod-vault` steady-state roots (`frontend_serve_loop` U `pod_vault_worker_loop`).
pub fn resolve_pod_vault_release_points(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<Vec<ResolvedReleasePoint>, String> {
    let frontend_rip = find_symbol_vma(symbols, "19frontend_serve_loop")?;
    let vault_rip = find_symbol_vma(symbols, "21pod_vault_worker_loop")?;
    resolve_secrecy_release_points_for_roots(pe, symbols, &[frontend_rip, vault_rip])
}

fn collect_reachable_funcs_multi(
    pe: &PeSections,
    symbols: &[(u64, String)],
    roots: &[u64],
) -> Result<Vec<ReachableFunc>, String> {
    let mut seen_entries: HashSet<u64> = HashSet::new();
    let mut out = Vec::new();
    for &root_rip in roots {
        for f in collect_reachable_steady_state_funcs(pe, symbols, root_rip)? {
            let entry = f.insns.first().map(|&(r, _, _)| r).unwrap_or(0);
            if seen_entries.insert(entry) {
                out.push(f);
            }
        }
    }
    Ok(out)
}

fn resolve_secrecy_release_points_for_roots(
    pe: &PeSections,
    symbols: &[(u64, String)],
    roots: &[u64],
) -> Result<Vec<ResolvedReleasePoint>, String> {
    let funcs = collect_reachable_funcs_multi(pe, symbols, roots)?;

    // Resolve key barrier/helper callee target addresses (optional only if not in map, though all exist in release).
    let vma_bool = find_symbol_vma_exact_ident(symbols, "ct_release_bool")?;
    let vma_usize = find_symbol_vma_exact_ident(symbols, "ct_release_usize")?;
    let vma_slice = find_symbol_vma_exact_ident(symbols, "ct_release_slice")?;
    let vma_http = find_symbol_vma_exact_ident(symbols, "ct_release_http_framing")?;
    let vma_dec = find_symbol_vma_exact_ident(symbols, "decrypt_tls13_record_ct")
        .or_else(|_| find_symbol_vma_exact_ident(symbols, "decrypt_tls13_record"))?;
    let vma_x25519 = find_symbol_vma_exact_ident(symbols, "x25519_basepoint")?;
    let vma_seal = find_symbol_vma_exact_ident(symbols, "seal_resumption_ticket")?;
    let vma_hmac = find_symbol_vma_exact_ident(symbols, "hmac_sha256")?;
    let vma_ent = find_symbol_vma_exact_ident(symbols, "hardware_entropy_32")?;

    let mut counts = vec![0usize; M3_RELEASE_POINTS.len()];
    let mut resolved = Vec::new();

    let sym_matches_policy = |mangled: &str, pol_sym: &str| -> bool {
        if pol_sym == "decrypt_tls13_record_ct" {
            symbol_matches_ident(mangled, "decrypt_tls13_record_ct")
                || symbol_matches_ident(mangled, "decrypt_tls13_record")
        } else if pol_sym == "process_rx_records" {
            symbol_matches_ident(mangled, "process_rx_records")
                || symbol_matches_ident(mangled, "process_rx_records_no_vault")
        } else if pol_sym == "http_plain_exchange" {
            symbol_matches_ident(mangled, "http_plain_exchange")
                || symbol_matches_ident(mangled, "http_plain_exchange_frontend")
        } else {
            symbol_matches_ident(mangled, pol_sym)
        }
    };

    // 1. Callee-side release points (`CalleeSingleRet`, `CalleeBeforePopRsi`).
    for (pidx, pol) in M3_RELEASE_POINTS.iter().enumerate() {
        match pol.trigger {
            RpTriggerKind::CalleeSingleRet => {
                let func = funcs
                    .iter()
                    .find(|f| sym_matches_policy(&f.symbol, pol.symbol))
                    .ok_or_else(|| {
                        format!(
                            "missing reachable steady-state function `{}` for {}",
                            pol.symbol, pol.rp_name
                        )
                    })?;
                let rets: Vec<u64> = func
                    .insns
                    .iter()
                    .filter_map(|&(r, inst, _)| matches!(inst, X86Inst::Ret).then_some(r))
                    .collect();
                if rets.len() != 1 {
                    return Err(format!(
                        "{} expected 1 Ret, got {} ({rets:#x?})",
                        func.symbol,
                        rets.len()
                    ));
                }
                let what = match pol.shape {
                    PolicyReleaseShape::ScalarReg { reg, width } => ReleaseWhat::Reg { reg, width },
                    PolicyReleaseShape::FixedSlice { len }
                        if pol.symbol == "decrypt_tls13_record_ct"
                            || pol.symbol == "decrypt_tls13_record" =>
                    {
                        ReleaseWhat::MemSlice {
                            ptr_src: ReleaseValSource::Reg {
                                reg: REG_RCX,
                                width: Width::W64,
                            },
                            len_src: ReleaseValSource::Const(len),
                            max_len: len,
                        }
                    }
                    PolicyReleaseShape::DynamicSlice {
                        len_reg: Some(lreg),
                        stack_slot_ptr: Some(disp),
                        max_bytes,
                        ..
                    } => ReleaseWhat::MemSlice {
                        ptr_src: ReleaseValSource::StackSlot {
                            disp,
                            width: Width::W64,
                        },
                        len_src: ReleaseValSource::Reg {
                            reg: lreg,
                            width: Width::W64,
                        },
                        max_len: max_bytes,
                    },
                    other => {
                        return Err(format!(
                            "unsupported CalleeSingleRet shape {other:?} for {}",
                            pol.symbol
                        ));
                    }
                };
                counts[pidx] += 1;
                resolved.push(make_resolved(pidx, rets[0], what, None));
            }
            RpTriggerKind::CalleeBeforePopRsi | RpTriggerKind::CalleeBeforeAddRsi { .. } => {
                let func = funcs
                    .iter()
                    .find(|f| symbol_matches_ident(&f.symbol, pol.symbol))
                    .ok_or_else(|| {
                        format!(
                            "missing reachable steady-state function `{}` for {}",
                            pol.symbol, pol.rp_name
                        )
                    })?;
                let rip = match pol.trigger {
                    RpTriggerKind::CalleeBeforeAddRsi { imm } => {
                        find_before_add_rsi_imm(func, imm)?
                    }
                    _ => find_single_ret_epilogue_before_pop_rsi(func)?,
                };
                let PolicyReleaseShape::FixedSlice { len } = pol.shape else {
                    return Err(format!("expected FixedSlice for {}", pol.symbol));
                };
                counts[pidx] += 1;
                resolved.push(make_resolved(
                    pidx,
                    rip,
                    ReleaseWhat::MemSlice {
                        ptr_src: ReleaseValSource::Reg {
                            reg: REG_RSI,
                            width: Width::W64,
                        },
                        len_src: ReleaseValSource::Const(len),
                        max_len: len,
                    },
                    None,
                ));
            }
            _ => {}
        }
    }

    // 2. Caller-side call & fallthrough release points across every reachable steady-state function.
    for func in &funcs {
        for &(c_rip, inst, c_len) in &func.insns {
            let X86Inst::Call { target } = inst else {
                continue;
            };
            let fallthrough = c_rip + (c_len as u64);

            if target == vma_bool
                || target == vma_usize
                || target == vma_slice
                || target == vma_http
            {
                let callee = if target == vma_bool {
                    "ct_release_bool"
                } else if target == vma_usize {
                    "ct_release_usize"
                } else if target == vma_slice {
                    "ct_release_slice"
                } else {
                    "ct_release_http_framing"
                };
                let pidx = M3_RELEASE_POINTS
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| {
                        matches!(p.trigger, RpTriggerKind::BarrierCallSite { callee: c } if c == callee)
                            && sym_matches_policy(&func.symbol, p.symbol)
                    })
                    .find(|&(i, p)| counts[i] < p.expected_count)
                    .map(|(i, _)| i)
                    .or_else(|| {
                        find_policy_index(|p| {
                            matches!(p.trigger, RpTriggerKind::BarrierCallSite { callee: c } if c == callee)
                                && sym_matches_policy(&func.symbol, p.symbol)
                        })
                    })
                .ok_or_else(|| {
                    format!(
                        "unmapped `{callee}` call at {c_rip:#x} inside steady-state `{}`",
                        func.symbol
                    )
                })?;
                let (rp_rip, what) = if callee == "ct_release_http_framing" {
                    let PolicyReleaseShape::FixedSlice { len } = M3_RELEASE_POINTS[pidx].shape
                    else {
                        return Err(format!(
                            "expected FixedSlice for ct_release_http_framing at {c_rip:#x}"
                        ));
                    };
                    (
                        fallthrough,
                        ReleaseWhat::MemSlice {
                            ptr_src: ReleaseValSource::Reg {
                                reg: REG_RAX,
                                width: Width::W64,
                            },
                            len_src: ReleaseValSource::Const(len),
                            max_len: len,
                        },
                    )
                } else {
                    let what = match M3_RELEASE_POINTS[pidx].shape {
                        PolicyReleaseShape::ScalarReg { reg, width } => {
                            ReleaseWhat::Reg { reg, width }
                        }
                        PolicyReleaseShape::FixedSlice { len } => ReleaseWhat::MemSlice {
                            ptr_src: ReleaseValSource::Reg {
                                reg: REG_RDX,
                                width: Width::W64,
                            },
                            len_src: ReleaseValSource::Const(len),
                            max_len: len,
                        },
                        PolicyReleaseShape::DynamicSlice {
                            ptr_reg: Some(preg),
                            len_reg: Some(lreg),
                            max_bytes,
                            ..
                        } => ReleaseWhat::MemSlice {
                            ptr_src: ReleaseValSource::Reg {
                                reg: preg,
                                width: Width::W64,
                            },
                            len_src: ReleaseValSource::Reg {
                                reg: lreg,
                                width: Width::W64,
                            },
                            max_len: max_bytes,
                        },
                        other => {
                            return Err(format!(
                                "unsupported barrier shape {other:?} at {c_rip:#x}"
                            ));
                        }
                    };
                    (c_rip, what)
                };
                counts[pidx] += 1;
                resolved.push(make_resolved(pidx, rp_rip, what, None));
            } else if target == vma_dec {
                if M3_SECRET_DECRYPT_CALLERS
                    .iter()
                    .any(|&s| symbol_matches_ident(&func.symbol, s))
                {
                    continue;
                }
                let pidx = find_policy_index(|p| {
                    matches!(p.trigger, RpTriggerKind::DecryptCallerFallthrough { .. })
                        && symbol_matches_ident(&func.symbol, p.symbol)
                })
                .ok_or_else(|| {
                    format!(
                        "unmapped `decrypt_tls13_record` caller at {c_rip:#x} inside `{}`",
                        func.symbol
                    )
                })?;
                let RpTriggerKind::DecryptCallerFallthrough { ptr_reg } =
                    M3_RELEASE_POINTS[pidx].trigger
                else {
                    unreachable!()
                };
                let (rp_rip, what) = resolve_decrypt_fallthrough(
                    &func.insns,
                    c_rip,
                    ptr_reg,
                    M3_RELEASE_POINTS[pidx].shape.max_bytes(),
                )?;
                counts[pidx] += 1;
                resolved.push(make_resolved(pidx, rp_rip, what, None));
            } else if target == vma_x25519 {
                let pidx = find_policy_index(|p| {
                    matches!(p.trigger, RpTriggerKind::X25519PubKeyCallFallthrough)
                        && symbol_matches_ident(&func.symbol, p.symbol)
                })
                .ok_or_else(|| {
                    format!(
                        "unmapped `x25519_basepoint` call at {c_rip:#x} inside `{}`",
                        func.symbol
                    )
                })?;
                let ptr_src = extract_stack_buf_arg(&func.insns, c_rip, REG_RCX)?;
                counts[pidx] += 1;
                resolved.push(make_resolved(
                    pidx,
                    fallthrough,
                    ReleaseWhat::MemSlice {
                        ptr_src,
                        len_src: ReleaseValSource::Const(32),
                        max_len: 32,
                    },
                    None,
                ));
            } else if target == vma_seal {
                let pidx = find_policy_index(|p| {
                    matches!(p.trigger, RpTriggerKind::SealTicketCallFallthrough)
                        && symbol_matches_ident(&func.symbol, p.symbol)
                })
                .ok_or_else(|| {
                    format!(
                        "unmapped `seal_resumption_ticket` call at {c_rip:#x} inside `{}`",
                        func.symbol
                    )
                })?;
                let ptr_src = extract_stack_buf_arg(&func.insns, c_rip, REG_R9)?;
                counts[pidx] += 1;
                resolved.push(make_resolved(
                    pidx,
                    fallthrough,
                    ReleaseWhat::MemSlice {
                        ptr_src,
                        len_src: ReleaseValSource::Const(70),
                        max_len: 70,
                    },
                    None,
                ));
            } else if target == vma_hmac
                && symbol_matches_ident(&func.symbol, "verify_client_finished_and_issue_ticket_opt")
            {
                let pidx = find_policy_index(|p| {
                    matches!(p.trigger, RpTriggerKind::NstPrfCallFallthrough)
                        && symbol_matches_ident(&func.symbol, p.symbol)
                })
                .ok_or("missing NstPrfCallFallthrough policy row")?;
                let ReleaseValSource::StackAddr { disp } =
                    extract_stack_buf_arg(&func.insns, c_rip, REG_RCX)?
                else {
                    return Err(format!(
                        "expected StackAddr for NST hmac_sha256 at {c_rip:#x}"
                    ));
                };
                counts[pidx] += 1;
                resolved.push(make_resolved(
                    pidx,
                    fallthrough,
                    ReleaseWhat::MemSlice {
                        ptr_src: ReleaseValSource::StackAddr { disp: disp + 12 },
                        len_src: ReleaseValSource::Const(12),
                        max_len: 12,
                    },
                    None,
                ));
            } else if target == vma_ent {
                if symbol_matches_ident(&func.symbol, M3_RP8_DYNAMIC_SECRET_CALLER) {
                    continue;
                }
                let tag = extract_entropy_tag(&func.insns, c_rip)?.ok_or_else(|| {
                    format!(
                        "un-audited dynamic tag in `hardware_entropy_32` call at {c_rip:#x} in `{}`",
                        func.symbol
                    )
                })?;
                let tag_str = std::str::from_utf8(&tag).map_err(|_| {
                    format!(
                        "non-ASCII `hardware_entropy_32` tag {tag:02x?} at {c_rip:#x} in `{}`",
                        func.symbol
                    )
                })?;
                if M3_RP8_SECRET_TAGS
                    .iter()
                    .any(|&(sym, t)| t == tag_str && symbol_matches_ident(&func.symbol, sym))
                {
                    continue;
                }
                let pidx = find_policy_index(|p| {
                    matches!(p.trigger, RpTriggerKind::EntropyPublicCallFallthrough { tag_ascii } if tag_ascii == tag_str)
                        && symbol_matches_ident(&func.symbol, p.symbol)
                })
                .ok_or_else(|| {
                    format!(
                        "unmapped `hardware_entropy_32` tag `{tag_str}` at {c_rip:#x} in `{}`",
                        func.symbol
                    )
                })?;
                let ptr_src = extract_stack_buf_arg(&func.insns, c_rip, REG_RCX)?;
                counts[pidx] += 1;
                resolved.push(make_resolved(
                    pidx,
                    fallthrough,
                    ReleaseWhat::MemSlice {
                        ptr_src,
                        len_src: ReleaseValSource::Const(32),
                        max_len: 32,
                    },
                    Some(tag_str.to_string()),
                ));
            }
        }
    }

    for (pidx, pol) in M3_RELEASE_POINTS.iter().enumerate() {
        if counts[pidx] != pol.expected_count {
            return Err(format!(
                "{} policy row `{}` (`{:?}`) matched {} sites, expected {}",
                pol.rp_name, pol.symbol, pol.trigger, counts[pidx], pol.expected_count
            ));
        }
    }

    resolved.sort_unstable_by_key(|r| (r.spec.id as u8, r.spec.rip));
    Ok(resolved)
}

// ============================================================================
// Step 4: Fail-Closed Widened Policy Gate (Secrets, Sinks, RP-1..RP-8, .reloc)
// ============================================================================

fn verify_secrets_policy(
    pe: &PeSections,
    symbols: &[(u64, String)],
    layout: &OwnedSteadyStateLayout,
) -> Result<(), String> {
    verify_regions_disjoint_or_permitted(layout)?;

    // Check that region 0 is `StackFrame` starting `RegionDefault::Secret`, non-sink, non-DMA,
    // and with zero public `entry_overrides`.
    let Some(stack_reg) = layout.regions.first() else {
        return Err("missing M3 layout regions".to_string());
    };
    if stack_reg.kind != RegionKind::StackFrame
        || stack_reg.default_class != RegionDefault::Secret
        || stack_reg.is_sink
        || stack_reg.is_dma
    {
        return Err(format!(
            "region 0 (`StackFrame`) must start RegionDefault::Secret with !is_sink and !is_dma (got {stack_reg:?})"
        ));
    }
    if layout.entry_overrides.iter().any(|ov| ov.region_idx == 0) {
        return Err("region 0 (`StackFrame`) must have zero entry_overrides in M3".to_string());
    }

    // Check that RAW_ORIGIN_VERIFY_TOKEN is the unique SecretRo region in layout.
    let tok_vma = find_origin_verify_token_vma(pe, symbols)?;
    let mut secret_ro_spans = Vec::new();
    for r in &layout.regions {
        if r.kind == RegionKind::SecretRo {
            let b = eval_const_u64(&layout.func_nodes, r.base_node)?;
            let l = eval_const_u64(&layout.func_nodes, r.len_node)?;
            secret_ro_spans.push((b, l));
        }
    }
    if secret_ro_spans != vec![(tok_vma, RAW_ORIGIN_VERIFY_TOKEN_BYTES)] {
        return Err(format!(
            "SecretRo regions {secret_ro_spans:#x?} != expected RAW_ORIGIN_VERIFY_TOKEN [({tok_vma:#x}, {RAW_ORIGIN_VERIFY_TOKEN_BYTES})]"
        ));
    }

    let expected = expected_secret_intervals(pe, symbols)?;
    let actual = compute_layout_secret_intervals(layout)?;
    if actual != expected {
        let exp_bytes = count_interval_bytes(&expected);
        let act_bytes = count_interval_bytes(&actual);
        return Err(format!(
            "secret byte-interval mismatch against hardware-contract.md §5: expected {} intervals ({exp_bytes} B), got {} intervals ({act_bytes} B)\n  first mismatch summary: expected[..4]={:#x?}, actual[..4]={:#x?}",
            expected.len(),
            actual.len(),
            &expected[..expected.len().min(4)],
            &actual[..actual.len().min(4)],
        ));
    }
    Ok(())
}

fn verify_sinks_policy(
    symbols: &[(u64, String)],
    layout: &OwnedSteadyStateLayout,
) -> Result<(), String> {
    let mut actual_sinks: Vec<(usize, u64, u64, &MemRegionSpec)> = Vec::new();
    for (idx, r) in layout.regions.iter().enumerate() {
        if r.is_sink {
            let b = eval_const_u64(&layout.func_nodes, r.base_node)?;
            let l = eval_const_u64(&layout.func_nodes, r.len_node)?;
            if r.kind != RegionKind::BufferRw {
                return Err(format!(
                    "sink region {idx} must be BufferRw, got {:?}",
                    r.kind
                ));
            }
            if r.default_class != RegionDefault::PubUnknown {
                return Err(format!(
                    "sink region {idx} must start PubUnknown, got {:?}",
                    r.default_class
                ));
            }
            if layout
                .entry_overrides
                .iter()
                .any(|ov| (ov.region_idx as usize) == idx && ov.val == AbsByte::Secret)
            {
                return Err(format!("sink region {idx} has Secret entry_override"));
            }
            actual_sinks.push((idx, b, l, r));
        }
    }
    if actual_sinks.len() != M3_SINK_REGIONS.len() {
        return Err(format!(
            "sink region count {} != expected {} (extra or missing sink region)",
            actual_sinks.len(),
            M3_SINK_REGIONS.len()
        ));
    }
    for exp in M3_SINK_REGIONS {
        let (exp_base, exp_len) = resolve_sink_base_len(symbols, exp)?;
        let Some(&(_, _, _, r)) = actual_sinks
            .iter()
            .find(|&&(_, b, l, _)| b == exp_base && l == exp_len)
        else {
            return Err(format!(
                "missing or wrong-span sink `{}` [{exp_base:#x}..{:#x}) (len {exp_len})",
                exp.name,
                exp_base + exp_len
            ));
        };
        if r.is_dma != exp.is_dma {
            return Err(format!(
                "sink `{}` is_dma={} != expected {}",
                exp.name, r.is_dma, exp.is_dma
            ));
        }
    }
    Ok(())
}

fn verify_release_points_policy(
    pe: &PeSections,
    symbols: &[(u64, String)],
    rps: &[ResolvedReleasePoint],
) -> Result<(), String> {
    let expected = resolve_secrecy_release_points(pe, symbols)?;
    if rps.len() != expected.len() {
        return Err(format!(
            "release point count {} != expected {} (extra or missing release point)",
            rps.len(),
            expected.len()
        ));
    }

    // Reject duplicate (id, rip) pairs before matching.
    let mut seen_rips = HashSet::new();
    for rp in rps {
        if !seen_rips.insert((rp.spec.id as u8, rp.spec.rip)) {
            return Err(format!(
                "duplicate release point ({}, {:#x})",
                rp.rp_name, rp.spec.rip
            ));
        }
    }

    // Match 1-to-1 against expected resolved sites.
    for exp in &expected {
        let pol = &M3_RELEASE_POINTS[exp.policy_idx];
        let Some(act) = rps.iter().find(|r| r.spec.rip == exp.spec.rip) else {
            return Err(format!(
                "missing expected release point {} `{}` @ {:#x}",
                pol.rp_name, pol.symbol, exp.spec.rip
            ));
        };
        if act.spec.id != exp.spec.id {
            return Err(format!(
                "release point @ {:#x} (`{}`) has id {:?} != expected {:?}",
                act.spec.rip, pol.symbol, act.spec.id, exp.spec.id
            ));
        }
        if act.contract_ref != pol.contract_ref {
            return Err(format!(
                "{} `{}` @ {:#x}: contract_ref `{}` != expected `{}`",
                pol.rp_name, pol.symbol, act.spec.rip, act.contract_ref, pol.contract_ref
            ));
        }
        match (pol.shape, exp.spec.what, act.spec.what) {
            (
                PolicyReleaseShape::ScalarReg { reg: er, width: ew },
                _,
                ReleaseWhat::Reg { reg: ar, width: aw },
            ) => {
                if ar != er {
                    return Err(format!(
                        "{} `{}` @ {:#x}: scalar reg {ar} != expected {er}",
                        pol.rp_name, pol.symbol, act.spec.rip
                    ));
                }
                if aw.byte_len() > ew.byte_len() || aw != ew {
                    return Err(format!(
                        "{} `{}` @ {:#x}: scalar width {:?} ({} B) != expected {:?} ({} B)",
                        pol.rp_name,
                        pol.symbol,
                        act.spec.rip,
                        aw,
                        aw.byte_len(),
                        ew,
                        ew.byte_len()
                    ));
                }
                if act.max_bytes > (ew.byte_len() as u64) {
                    return Err(format!(
                        "{} `{}` @ {:#x}: declared max_bytes {} > scalar width {}",
                        pol.rp_name,
                        pol.symbol,
                        act.spec.rip,
                        act.max_bytes,
                        ew.byte_len()
                    ));
                }
            }
            (
                PolicyReleaseShape::FixedSlice { len: exp_len },
                ReleaseWhat::MemSlice {
                    ptr_src: exp_ptr, ..
                },
                ReleaseWhat::MemSlice {
                    ptr_src: act_ptr,
                    len_src: act_len_src,
                    max_len: act_max_len,
                },
            ) => {
                if act_ptr != exp_ptr {
                    return Err(format!(
                        "{} `{}` @ {:#x}: ptr_src {act_ptr:?} != expected {exp_ptr:?}",
                        pol.rp_name, pol.symbol, act.spec.rip
                    ));
                }
                let ReleaseValSource::Const(act_len) = act_len_src else {
                    return Err(format!(
                        "{} `{}` @ {:#x}: expected FixedSlice Const({exp_len}), got dynamic len_src {act_len_src:?}",
                        pol.rp_name, pol.symbol, act.spec.rip
                    ));
                };
                if act_len != exp_len {
                    return Err(format!(
                        "{} `{}` @ {:#x}: FixedSlice len {act_len} != expected {exp_len}",
                        pol.rp_name, pol.symbol, act.spec.rip
                    ));
                }
                if act_max_len > exp_len {
                    return Err(format!(
                        "{} `{}` @ {:#x}: MemSlice max_len {act_max_len} > fixed len {exp_len}",
                        pol.rp_name, pol.symbol, act.spec.rip
                    ));
                }
                if act.max_bytes > exp_len {
                    return Err(format!(
                        "{} `{}` @ {:#x}: max_bytes {} > fixed len {exp_len}",
                        pol.rp_name, pol.symbol, act.spec.rip, act.max_bytes
                    ));
                }
            }
            (
                PolicyReleaseShape::DynamicSlice { max_bytes: cap, .. },
                ReleaseWhat::MemSlice {
                    ptr_src: exp_ptr,
                    len_src: exp_len_src,
                    ..
                },
                ReleaseWhat::MemSlice {
                    ptr_src: act_ptr,
                    len_src: act_len_src,
                    max_len: act_max_len,
                },
            ) => {
                if act_ptr != exp_ptr || act_len_src != exp_len_src {
                    return Err(format!(
                        "{} `{}` @ {:#x}: DynamicSlice ({act_ptr:?}, {act_len_src:?}) != expected ({exp_ptr:?}, {exp_len_src:?})",
                        pol.rp_name, pol.symbol, act.spec.rip
                    ));
                }
                if let ReleaseValSource::Const(n) = act_len_src
                    && n > cap
                {
                    return Err(format!(
                        "{} `{}` @ {:#x}: slice len {n} > cap {cap}",
                        pol.rp_name, pol.symbol, act.spec.rip
                    ));
                }
                if act_max_len > cap {
                    return Err(format!(
                        "{} `{}` @ {:#x}: MemSlice max_len {act_max_len} exceeds policy ceiling {cap}",
                        pol.rp_name, pol.symbol, act.spec.rip
                    ));
                }
                if act.max_bytes > cap {
                    return Err(format!(
                        "{} `{}` @ {:#x}: max_bytes {} exceeds policy ceiling {cap}",
                        pol.rp_name, pol.symbol, act.spec.rip, act.max_bytes
                    ));
                }
            }
            (shape, _, act_what) => {
                return Err(format!(
                    "{} `{}` @ {:#x}: release shape {act_what:?} incompatible with policy {shape:?}",
                    pol.rp_name, pol.symbol, act.spec.rip
                ));
            }
        }
    }
    Ok(())
}

/// Fail closed if any PE base relocation overlaps `.text` or `RAW_ORIGIN_VERIFY_TOKEN` (`SecretRo`).
pub fn verify_secrecy_relocs(pe: &PeSections, symbols: &[(u64, String)]) -> Result<(), String> {
    if pe.reloc_ranges.is_empty() {
        return Ok(());
    }
    let code_start = pe.code_base;
    let code_end = pe.code_base + (pe.code.len() as u64);
    let tok_start = find_origin_verify_token_vma(pe, symbols)?;
    let tok_end = tok_start + RAW_ORIGIN_VERIFY_TOKEN_BYTES;

    for &(rvma, rlen) in &pe.reloc_ranges {
        let rend = rvma + (rlen as u64);
        if rvma < code_end && code_start < rend {
            return Err(format!(
                ".reloc gate `m3`: base relocation {rvma:#x}..{rend:#x} overlaps .text [{code_start:#x}, {code_end:#x})"
            ));
        }
        if rvma < tok_end && tok_start < rend {
            return Err(format!(
                ".reloc gate `m3`: base relocation {rvma:#x}..{rend:#x} overlaps RAW_ORIGIN_VERIFY_TOKEN [{tok_start:#x}, {tok_end:#x})"
            ));
        }
    }
    Ok(())
}

/// Verify that every steady-state `CALL` targeting any `ct_release_*` symbol is registered
/// in `M3_RELEASE_POINTS` (and present in `rps`), and that every steady-state `ReleaseId`
/// (`Rp1..=Rp8`) is exercised by at least one resolved release point.
pub fn verify_all_ct_release_calls_registered(
    pe: &PeSections,
    symbols: &[(u64, String)],
    rps: &[ResolvedReleasePoint],
) -> Result<(), String> {
    let serve_loop_rip = find_symbol_vma(symbols, "10serve_loop")?;
    let funcs = collect_reachable_steady_state_funcs(pe, symbols, serve_loop_rip)?;
    let sym_matches_policy = |mangled: &str, pol_sym: &str| -> bool {
        if pol_sym == "decrypt_tls13_record_ct" {
            symbol_matches_ident(mangled, "decrypt_tls13_record_ct")
                || symbol_matches_ident(mangled, "decrypt_tls13_record")
        } else {
            symbol_matches_ident(mangled, pol_sym)
        }
    };

    for func in &funcs {
        for &(c_rip, inst, c_len) in &func.insns {
            let X86Inst::Call { target } = inst else {
                continue;
            };
            let Some((sym_vma, target_name)) = find_symbol_for_rip(symbols, target) else {
                continue;
            };
            if sym_vma != target || !target_name.contains("ct_release_") {
                continue;
            }
            let registered = M3_RELEASE_POINTS.iter().any(|p| {
                matches!(p.trigger, RpTriggerKind::BarrierCallSite { callee } if symbol_matches_ident(target_name, callee))
                    && sym_matches_policy(&func.symbol, p.symbol)
            });
            if !registered {
                return Err(format!(
                    "unregistered `ct_release_*` call to `{target_name}` @ {c_rip:#x} inside steady-state `{}`",
                    func.symbol
                ));
            }
            let fallthrough = c_rip + (c_len as u64);
            let rp_present = rps
                .iter()
                .any(|r| r.spec.rip == c_rip || r.spec.rip == fallthrough);
            if !rp_present {
                return Err(format!(
                    "`ct_release_*` call to `{target_name}` @ {c_rip:#x} inside `{}` missing from resolved release points",
                    func.symbol
                ));
            }
        }
    }

    for id in [
        ReleaseId::Rp1,
        ReleaseId::Rp2,
        ReleaseId::Rp3,
        ReleaseId::Rp4,
        ReleaseId::Rp5,
        ReleaseId::Rp6,
        ReleaseId::Rp7,
        ReleaseId::Rp8,
    ] {
        if !rps.iter().any(|r| r.spec.id == id) {
            return Err(format!(
                "steady-state ReleaseId {id:?} is not exercised by any resolved release point"
            ));
        }
    }
    Ok(())
}

/// Enforce the full M3-B policy gate for `--features pod-vault` across BOTH steady-state roots:
/// - Root A (`frontend_serve_loop`): strictly omits `LIVE_TLS_CFG`, enforces Frontend secrets/sinks.
/// - Root B (`pod_vault_worker_loop`): strictly omits NIC/MMIO/`LIVE_NET`, enforces Vault secrets/sinks.
/// - Union of Root A + Root B secret intervals covers 100% of `M3_SECRET_FIELDS`.
/// - Union of Root A + Root B release points covers 100% of `RP-1..RP-8` with zero unregistered
///   `ct_release_*` calls, clean `.reloc`, and audited `boot_phase` handoff.
pub fn enforce_pod_vault_secrecy_policy_gate(
    pe: &PeSections,
    symbols: &[(u64, String)],
    frontend_layout: &OwnedSteadyStateLayout,
    vault_layout: &OwnedSteadyStateLayout,
    rps: &[ResolvedReleasePoint],
) -> Result<(), String> {
    verify_regions_disjoint_or_permitted(frontend_layout)?;
    verify_regions_disjoint_or_permitted(vault_layout)?;

    let (tls_cfg_base, tls_cfg_len) =
        find_static_symbol_span(symbols, "LIVE_TLS_CFG", LIVE_TLS_CFG_BYTES)?;
    let (live_net_base, _) = find_static_symbol_span(symbols, "LIVE_NET", LIVE_NET_BYTES)?;

    // Root A must NOT contain `LIVE_TLS_CFG`.
    for r in &frontend_layout.regions {
        let b = eval_const_u64(&frontend_layout.func_nodes, r.base_node)?;
        let l = eval_const_u64(&frontend_layout.func_nodes, r.len_node)?;
        if b < tls_cfg_base + tls_cfg_len && tls_cfg_base < b + l {
            return Err(format!(
                "pod-vault Root A policy violation: frontend_layout maps LIVE_TLS_CFG [{b:#x}..{:#x})",
                b + l
            ));
        }
    }
    // Root B must NOT contain `LIVE_NET` or `MMIO_NOTIFY_BASE` / `MMIO_ISR_BASE`.
    for r in &vault_layout.regions {
        let b = eval_const_u64(&vault_layout.func_nodes, r.base_node)?;
        let l = eval_const_u64(&vault_layout.func_nodes, r.len_node)?;
        if b < live_net_base + LIVE_NET_BYTES && live_net_base < b + l {
            return Err(format!(
                "pod-vault Root B policy violation: vault_layout maps LIVE_NET [{b:#x}..{:#x})",
                b + l
            ));
        }
        if b == uws_ct_dag::pe::MMIO_NOTIFY_BASE || b == uws_ct_dag::pe::MMIO_ISR_BASE {
            return Err(format!(
                "pod-vault Root B policy violation: vault_layout maps NIC MMIO @ {b:#x}"
            ));
        }
    }

    // Union of Root A + Root B secret intervals must equal `expected_secret_intervals`.
    let expected = expected_secret_intervals(pe, symbols)?;
    let mut union_actual = compute_layout_secret_intervals(frontend_layout)?;
    union_actual.extend(compute_layout_secret_intervals(vault_layout)?);
    union_actual.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for (s, e) in union_actual {
        if let Some(last) = merged.last_mut()
            && s <= last.1
        {
            last.1 = last.1.max(e);
        } else {
            merged.push((s, e));
        }
    }
    if merged != expected {
        return Err(format!(
            "pod-vault secret union mismatch: expected {} B, got {} B",
            count_interval_bytes(&expected),
            count_interval_bytes(&merged),
        ));
    }

    // Verify Root A sinks match all 8 `M3_SINK_REGIONS`, and Root B sinks are strictly
    // `{MMIO_LAPIC, BUDDY_TX_PUB, BUDDY_TX_CT}`.
    verify_sinks_policy(symbols, frontend_layout)?;
    let mut vault_sinks: Vec<(u64, u64)> = Vec::new();
    for r in &vault_layout.regions {
        if r.is_sink {
            let b = eval_const_u64(&vault_layout.func_nodes, r.base_node)?;
            let l = eval_const_u64(&vault_layout.func_nodes, r.len_node)?;
            vault_sinks.push((b, l));
        }
    }
    vault_sinks.sort_unstable();
    let mut expected_vault_sinks = vec![
        (
            uws_ct_dag::pe::MMIO_LAPIC_BASE,
            crate::steady_state::MMIO_LAPIC_LEN,
        ),
        (
            uws_ct_dag::pe::BUDDY_TX_PUB_BASE,
            crate::steady_state::BUDDY_TX_PUB_LEN,
        ),
        (
            uws_ct_dag::pe::BUDDY_TX_CT_BASE,
            crate::steady_state::BUDDY_TX_CT_LEN,
        ),
    ];
    expected_vault_sinks.sort_unstable();
    if vault_sinks != expected_vault_sinks {
        return Err(format!(
            "pod-vault Root B sink mismatch: got {vault_sinks:#x?}, expected {expected_vault_sinks:#x?}"
        ));
    }

    // Verify all `ct_release_*` calls across BOTH roots are registered and all `RP-1..RP-8` covered.
    let frontend_rip = find_symbol_vma(symbols, "19frontend_serve_loop")?;
    let vault_rip = find_symbol_vma(symbols, "21pod_vault_worker_loop")?;
    let funcs = collect_reachable_funcs_multi(pe, symbols, &[frontend_rip, vault_rip])?;
    let sym_matches_policy = |mangled: &str, pol_sym: &str| -> bool {
        if pol_sym == "decrypt_tls13_record_ct" {
            symbol_matches_ident(mangled, "decrypt_tls13_record_ct")
                || symbol_matches_ident(mangled, "decrypt_tls13_record")
        } else if pol_sym == "process_rx_records" {
            symbol_matches_ident(mangled, "process_rx_records")
                || symbol_matches_ident(mangled, "process_rx_records_no_vault")
        } else if pol_sym == "http_plain_exchange" {
            symbol_matches_ident(mangled, "http_plain_exchange")
                || symbol_matches_ident(mangled, "http_plain_exchange_frontend")
        } else {
            symbol_matches_ident(mangled, pol_sym)
        }
    };
    for func in &funcs {
        for &(c_rip, inst, c_len) in &func.insns {
            let X86Inst::Call { target } = inst else {
                continue;
            };
            let Some((sym_vma, target_name)) = find_symbol_for_rip(symbols, target) else {
                continue;
            };
            if sym_vma != target || !target_name.contains("ct_release_") {
                continue;
            }
            let registered = M3_RELEASE_POINTS.iter().any(|p| {
                matches!(p.trigger, RpTriggerKind::BarrierCallSite { callee } if symbol_matches_ident(target_name, callee))
                    && sym_matches_policy(&func.symbol, p.symbol)
            });
            if !registered {
                return Err(format!(
                    "pod-vault unregistered `ct_release_*` call to `{target_name}` @ {c_rip:#x} inside `{}`",
                    func.symbol
                ));
            }
            let fallthrough = c_rip + (c_len as u64);
            if !rps
                .iter()
                .any(|r| r.spec.rip == c_rip || r.spec.rip == fallthrough)
            {
                return Err(format!(
                    "pod-vault `ct_release_*` call `{target_name}` @ {c_rip:#x} missing from rps"
                ));
            }
        }
    }
    for id in [
        ReleaseId::Rp1,
        ReleaseId::Rp2,
        ReleaseId::Rp3,
        ReleaseId::Rp4,
        ReleaseId::Rp5,
        ReleaseId::Rp6,
        ReleaseId::Rp7,
        ReleaseId::Rp8,
    ] {
        if !rps.iter().any(|r| r.spec.id == id) {
            return Err(format!(
                "pod-vault steady-state ReleaseId {id:?} not exercised across Root A + Root B"
            ));
        }
    }
    verify_secrecy_relocs(pe, symbols)?;
    verify_boot_to_serve_handoff(pe, symbols)?;
    Ok(())
}

/// Enforce the full M3-B policy gate across secrets (§5), sinks (§4.1), release points (§6),
/// `.reloc`, boot-phase writable-globals handoff, and the Verus-verified
/// `check_boot_to_serve_layout_compatibility` bridge between M2 (`run_network`) and M3 (`serve_loop`).
pub fn enforce_secrecy_policy_gate(
    pe: &PeSections,
    symbols: &[(u64, String)],
    layout: &OwnedSteadyStateLayout,
    rps: &[ResolvedReleasePoint],
) -> Result<(), String> {
    verify_secrets_policy(pe, symbols, layout)?;
    verify_sinks_policy(symbols, layout)?;
    verify_release_points_policy(pe, symbols, rps)?;
    verify_all_ct_release_calls_registered(pe, symbols, rps)?;
    verify_secrecy_relocs(pe, symbols)?;
    verify_boot_to_serve_handoff(pe, symbols)?;
    verify_boot_to_serve_layout_compat(pe, symbols, layout)?;
    Ok(())
}

/// Invoke the Verus-verified `uws_x86_ct::symbolic::theorems::handoff::check_boot_to_serve_layout_compatibility`
/// checker on the actual M2 (`run_network`) and M3 (`serve_loop`) layouts derived from `BOOTX64.EFI`.
pub fn verify_boot_to_serve_layout_compat(
    pe: &PeSections,
    symbols: &[(u64, String)],
    m3_layout: &OwnedSteadyStateLayout,
) -> Result<(), String> {
    use uws_x86_ct::symbolic::bundle::SteadyStateLayoutExec;
    use uws_x86_ct::symbolic::theorems::handoff::{
        HandoffSecretRange, check_boot_to_serve_layout_compatibility,
    };

    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    let globals = collect_steady_state_globals(symbols)?;
    let (m2_layout, _) =
        build_steady_state_layout(pe, symbols, m3_layout.sentinel_rip, &globals, placement)?;

    let mut secret_ranges: Vec<HandoffSecretRange> = Vec::new();
    for f in M3_SECRET_FIELDS {
        let (parent_base, _) = resolve_secret_parent_span(pe, symbols, f.parent_region)?;
        for inst in 0..f.instances {
            let base = parent_base
                .checked_add((inst as u64).saturating_mul(f.stride as u64))
                .and_then(|v| v.checked_add(f.offset as u64))
                .ok_or_else(|| {
                    format!(
                        "secret field `{}.{}` instance {inst} overflows u64",
                        f.parent_region, f.field_name
                    )
                })?;
            secret_ranges.push(HandoffSecretRange {
                base,
                len: f.len as u64,
            });
        }
    }
    if let Some(frame) = m3_layout.regions.first()
        && let (Some(&SymNode::Const(base)), Some(&SymNode::Const(len))) = (
            m3_layout.func_nodes.get(frame.base_node as usize),
            m3_layout.func_nodes.get(frame.len_node as usize),
        )
    {
        secret_ranges.push(HandoffSecretRange { base, len });
    }

    let m2_exec = SteadyStateLayoutExec {
        stack_top: m2_layout.stack_top,
        run_network_rip: m2_layout.run_network_rip,
        isr_entry_rip: m2_layout.isr_entry_rip,
        sentinel_rip: m2_layout.sentinel_rip,
        num_func_vars: m2_layout.num_func_vars,
        func_nodes: &m2_layout.func_nodes,
        preconditions: &m2_layout.preconditions,
        regions: &m2_layout.regions,
        region_invs: &m2_layout.region_invs,
        entry_core: m2_layout.entry_core,
        entry_overrides: &m2_layout.entry_overrides,
    };
    let m3_exec = SteadyStateLayoutExec {
        stack_top: m3_layout.stack_top,
        run_network_rip: m3_layout.run_network_rip,
        isr_entry_rip: m3_layout.isr_entry_rip,
        sentinel_rip: m3_layout.sentinel_rip,
        num_func_vars: m3_layout.num_func_vars,
        func_nodes: &m3_layout.func_nodes,
        preconditions: &m3_layout.preconditions,
        regions: &m3_layout.regions,
        region_invs: &m3_layout.region_invs,
        entry_core: m3_layout.entry_core,
        entry_overrides: &m3_layout.entry_overrides,
    };

    if !check_boot_to_serve_layout_compatibility(
        &m2_exec,
        &m3_exec,
        pe.rdata_base,
        pe.rdata.len() as u64,
        &secret_ranges,
    ) {
        return Err(
            "boot-to-serve layout compatibility gate failed (Verus `check_boot_to_serve_layout_compatibility` rejected M2->M3 handoff)"
                .to_string(),
        );
    }
    Ok(())
}

// ============================================================================
// Step 4b: Boot-to-Serve Handoff Soundness Check (A4)
// ============================================================================

/// Classification of every writable static (`.data`/`.bss`) reachable during `boot_phase`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootGlobalHandoffClass {
    /// Secret fields are explicitly tracked in `M3_SECRET_FIELDS` at `serve_loop` entry.
    InM3SecretFields,
    /// Zeroized / scrubbed before `serve_loop` starts.
    ZeroizedBeforeServeLoop,
    /// DMA RX ring scrubbed per-pop in `pop_rx_frame` (modeled `is_dma = true, PubUnknown` in M3;
    /// unconsumed late RX packets are not scrubbed before `serve_loop` entry) paired with
    /// outbound `BUFFERS.tx` sink (`is_sink = true`, holding public or TLS-encrypted frames only).
    DmaRxScrubbedOnPopAndTxSink,
    /// Contains only public-by-design state (queue rings, RTC timestamp, RNG counters, NIC/content handles).
    PublicByDesign,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BootHandoffGlobalPolicy {
    pub symbol_name: &'static str,
    pub class: BootGlobalHandoffClass,
    pub justification: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BootHandoffObserved {
    pub symbol_name: String,
    pub vma: u64,
    pub class: BootGlobalHandoffClass,
    pub justification: &'static str,
}

/// Exhaustive policy table of writable `.data`/`.bss` globals reachable from `boot_phase`.
/// Any new writable static referenced by `boot_phase` must be classified here or `verify_boot_to_serve_handoff` fails closed.
pub const BOOT_HANDOFF_GLOBALS: &[BootHandoffGlobalPolicy] = &[
    BootHandoffGlobalPolicy {
        symbol_name: "LIVE_TLS_CFG",
        class: BootGlobalHandoffClass::InM3SecretFields,
        justification: "Holds P-384 cert_priv, X25519 priv, ticket keys, origin_verify_token; all secret fields in M3_SECRET_FIELDS.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "LIVE_DRBG",
        class: BootGlobalHandoffClass::InM3SecretFields,
        justification: "Holds 32-byte ChaCha20 fast-key-erasure DRBG key tracked in M3_SECRET_FIELDS (`§5.2 #9`); reseeded from hardware entropy at boot and handoff.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "LIVE_NET",
        class: BootGlobalHandoffClass::InM3SecretFields,
        justification: "Holds isn_secret and 128-slot TlsTcpConn secret fields in M3_SECRET_FIELDS; boot_phase may process inbound :443 frames under the ephemeral boot CN=uws.test cert, and scrub_live_tls_slots_before_serve scrubs all 128 LIVE_NET.tls slots (alongside STEK rotation) prior to serve_loop (H-HANDOFF-1).",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "BUFFERS",
        class: BootGlobalHandoffClass::DmaRxScrubbedOnPopAndTxSink,
        justification: "BUFFERS.rx (256 x 2048 B) is bulk-scrubbed once in scrub_live_tls_slots_before_serve prior to serve_loop (unconsumed late DMA packets are modeled is_dma=true/PubUnknown in M3); BUFFERS.tx (128 x 16384 B) is an M3 sink (is_sink=true) carrying only public or TLS-encrypted frames.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "RX_QUEUE_MEM",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Virtio-net RX descriptor/avail/used rings (DMA pointers and lengths only).",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "TX_QUEUE_MEM",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Virtio-net TX descriptor/avail/used rings (DMA pointers and lengths only).",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "LAST_UNIX_SECS",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Monotonic CMOS RTC Unix timestamp (public wall-clock time).",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "CPU_RNG_CAPS",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Cached CPUID RDRAND/RDSEED capability flags probed once at boot.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "CPU_SIMD_CAPS",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Cached CPUID BMI2/ADX/AES-NI/PCLMULQDQ/AVX2 capability flags probed once at boot.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "TLS_SIMD_CAPS",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Optional cached TLS SIMD dispatch capability mask mirrored from CPU_SIMD_CAPS once at boot.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "LAPIC_ACTIVE",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Public boolean indicating Priority-Class-3 LAPIC timer/EOI mode is active.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "CORE0_CTRL_ACTIVE",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Public boolean indicating Core0CtrlPage fixed VMAs are mapped.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "BUDDY_SLABS_ACTIVE",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Public boolean indicating Stage 2 Buddy-Pod fixed VMAs are mapped.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "SG_TX_HDRS",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Stage 2 SG-2 Virtio+L2-L4 TX header staging slots (public metadata, M3 sink).",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "LIVE_BUDDY_STATE",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Per-core strictly public buddy slot/generation tracking metadata (0 secret bytes).",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "POD_VAULT_SCRUB_ROLE",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Per-core public role tag (0=boot, 1=Frontend, 2=Vault) selecting role-safe scrub_live_secrets under --features pod-vault.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "OUTBOUND_RNG_SEQ",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Monotonic public domain-separation counter for outbound RNG.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "EPHEMERAL_RNG_COUNTER",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Monotonic public domain-separation counter for ephemeral key rotation.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "LAST_TLS_HANDSHAKES_STARTED",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Public diagnostic counter of TLS handshakes started.",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "LIVE_NIC",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "VirtioNet PCI/MMIO device handle and MAC address (public).",
    },
    BootHandoffGlobalPolicy {
        symbol_name: "LIVE_CONTENT",
        class: BootGlobalHandoffClass::PublicByDesign,
        justification: "Static public HTTP content table descriptor.",
    },
];

fn short_static_name(sym: &str) -> &str {
    sym.rsplit("::").next().unwrap_or(sym)
}

fn match_boot_handoff_policy(full_name: &str) -> Option<&'static BootHandoffGlobalPolicy> {
    let base = full_name.split('.').next().unwrap_or(full_name);
    BOOT_HANDOFF_GLOBALS.iter().find(|p| {
        let s = p.symbol_name;
        if base == s || base.ends_with(&format!("::{s}")) {
            return true;
        }
        if base.starts_with("_R") {
            let tag = format!("{}{s}", s.len());
            if let Some(pos) = base.len().checked_sub(tag.len())
                && base.is_char_boundary(pos)
                && &base[pos..] == tag
            {
                // Guard against mangled length suffix collisions (e.g., `17BUFFERS` vs `7BUFFERS`).
                return pos == 0 || !base.as_bytes()[pos - 1].is_ascii_digit();
            }
        }
        false
    })
}

/// Walk `boot_phase`'s direct call graph exhaustively over every `X86Inst` variant,
/// collect every writable `.data`/`.bss` global referenced via RIP-relative addressing,
/// and fail closed if any observed writable global is unclassified, any instruction is
/// unmodeled (including indirect `CALL`/`JMP`), or any classification disagrees with
/// `M3_SECRET_FIELDS` / `M3_SINK_REGIONS`.
///
/// Reachability note: `x86_64-unknown-uefi` compiles code PIC/RIP-relative, so direct
/// global accesses use RIP-relative `MemAddr` or `Lea`; `verify_secrecy_relocs` audits
/// `.reloc` pointers in data. The two pointer arguments passed from `kernel_post_ebs`
/// (`nic: &mut VirtioNet` and `content: &Content<'static>`) reference only `RX_QUEUE_MEM`,
/// `TX_QUEUE_MEM`, the `MMIO_NOTIFY` BAR, and read-only `.rdata` `CONTENT`.
pub fn verify_boot_to_serve_handoff(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<Vec<BootHandoffObserved>, String> {
    use uws_x86_ct::isa::model::{MemAddr, MulForm};

    if pe.rw_ranges.is_empty() {
        return Err(
            "boot-to-serve handoff gate failed: PE has no writable sections (`rw_ranges` is empty)"
                .to_string(),
        );
    }
    let boot_rip = find_symbol_vma(symbols, "boot_phase")?;
    let mut func_queue: VecDeque<u64> = VecDeque::new();
    let mut seen_funcs: HashSet<u64> = HashSet::new();
    let mut observed_sym_vmas: BTreeMap<u64, String> = BTreeMap::new();

    func_queue.push_back(boot_rip);
    seen_funcs.insert(boot_rip);

    let is_rw_ea = |ea: u64| -> bool {
        pe.rw_ranges
            .iter()
            .any(|&(base, len)| ea >= base && ea < base + len)
    };

    let mut record_ea = |addr: MemAddr, fallthrough: u64| -> Result<(), String> {
        if !addr.rip_rel {
            return Ok(());
        }
        let ea = fallthrough.wrapping_add(addr.disp as u64);
        if !is_rw_ea(ea) {
            return Ok(());
        }
        let idx = symbols.partition_point(|&(a, _)| a <= ea);
        if idx == 0 {
            return Err(format!(
                "boot_phase references writable address {ea:#x} before any known symbol"
            ));
        }
        let (sym_vma, ref sym_name) = symbols[idx - 1];
        observed_sym_vmas
            .entry(sym_vma)
            .or_insert_with(|| sym_name.clone());
        Ok(())
    };

    while let Some(f_rip) = func_queue.pop_front() {
        let mut visited_insts: HashSet<u64> = HashSet::new();
        let mut work: Vec<u64> = vec![f_rip];

        while let Some(mut rip) = work.pop() {
            while visited_insts.insert(rip) {
                let (inst, len) = decode_at_rip(pe.code_base, &pe.code, rip)?;
                let next = rip.wrapping_add(len as u64);
                // Exhaustive match (no wildcard) across all `X86Inst` variants so any newly
                // modeled instruction forces an explicit RIP-relative operand audit here.
                match inst {
                    X86Inst::Mov { dst, src_op, .. } | X86Inst::AluBin { dst, src_op, .. } => {
                        if let RegOrMem::Mem(a) = dst {
                            record_ea(a, next)?;
                        }
                        if let Operand::Mem(a) = src_op {
                            record_ea(a, next)?;
                        }
                    }
                    X86Inst::Lea { addr, .. } => record_ea(addr, next)?,
                    X86Inst::Movzx { src, .. }
                    | X86Inst::Movsx { src, .. }
                    | X86Inst::Cmovcc { src, .. }
                    | X86Inst::Div { src, .. }
                    | X86Inst::Mulx { src, .. }
                    | X86Inst::Adcx { src, .. }
                    | X86Inst::Adox { src, .. } => {
                        if let RegOrMem::Mem(a) = src {
                            record_ea(a, next)?;
                        }
                    }
                    X86Inst::Simd(si) => {
                        use uws_x86_ct::isa::simd::SimdInst;
                        match si {
                            SimdInst::VmovdquLoad { src: a, .. }
                            | SimdInst::VmovdqaLoad { src: a, .. }
                            | SimdInst::Vbroadcasti128 { src: a, .. }
                            | SimdInst::VmovdquStore { dst: a, .. }
                            | SimdInst::VmovdqaStore { dst: a, .. } => record_ea(a, next)?,
                            SimdInst::Vextracti128 {
                                dst_is_mem: true,
                                dst_mem: a,
                                ..
                            }
                            | SimdInst::Vpbroadcast {
                                src_is_mem: true,
                                src_mem: a,
                                ..
                            }
                            | SimdInst::SimdBin {
                                src2_is_mem: true,
                                src2_mem: a,
                                ..
                            }
                            | SimdInst::SimdShuffleImm {
                                src_is_mem: true,
                                src_mem: a,
                                ..
                            }
                            | SimdInst::SimdBinImm {
                                src2_is_mem: true,
                                src2_mem: a,
                                ..
                            } => record_ea(a, next)?,
                            SimdInst::VmovdToXmm {
                                src: RegOrMem::Mem(a),
                                ..
                            }
                            | SimdInst::VmovqToXmm {
                                src: RegOrMem::Mem(a),
                                ..
                            }
                            | SimdInst::VmovdFromXmm {
                                dst: RegOrMem::Mem(a),
                                ..
                            }
                            | SimdInst::VmovqFromXmm {
                                dst: RegOrMem::Mem(a),
                                ..
                            } => record_ea(a, next)?,
                            _ => {}
                        }
                    }
                    X86Inst::Mul { form, .. } => {
                        let src = match form {
                            MulForm::OneOp { src }
                            | MulForm::TwoOp { src, .. }
                            | MulForm::ThreeOp { src, .. } => src,
                        };
                        if let RegOrMem::Mem(a) = src {
                            record_ea(a, next)?;
                        }
                    }
                    X86Inst::AluUnary { dst, .. }
                    | X86Inst::Shift { dst, .. }
                    | X86Inst::DoubleShift { dst, .. }
                    | X86Inst::Setcc { dst, .. }
                    | X86Inst::Xadd { dst, .. }
                    | X86Inst::Cmpxchg { dst, .. } => {
                        if let RegOrMem::Mem(a) = dst {
                            record_ea(a, next)?;
                        }
                    }
                    X86Inst::BitTest { base, bit_off, .. } => {
                        if let RegOrMem::Mem(a) = base {
                            record_ea(a, next)?;
                        }
                        if let Operand::Mem(a) = bit_off {
                            record_ea(a, next)?;
                        }
                    }
                    X86Inst::Push { src_op } => {
                        if let Operand::Mem(a) = src_op {
                            record_ea(a, next)?;
                        }
                    }
                    X86Inst::Xchg { rm, .. } => {
                        if let RegOrMem::Mem(a) = rm {
                            record_ea(a, next)?;
                        }
                    }
                    X86Inst::Nop
                    | X86Inst::Lfence
                    | X86Inst::Cld
                    | X86Inst::Std
                    | X86Inst::Cdqe { .. }
                    | X86Inst::Cqo { .. }
                    | X86Inst::Bswap { .. }
                    | X86Inst::Pop { .. }
                    | X86Inst::Leave
                    | X86Inst::Jmp { .. }
                    | X86Inst::Jcc { .. }
                    | X86Inst::Call { .. }
                    | X86Inst::Ret
                    | X86Inst::RepMovs { .. }
                    | X86Inst::RepStos { .. }
                    | X86Inst::PortIn { .. }
                    | X86Inst::PortOut { .. }
                    | X86Inst::Rdrand { .. }
                    | X86Inst::Rdseed { .. }
                    | X86Inst::Cpuid
                    | X86Inst::Rdtsc
                    | X86Inst::Sti
                    | X86Inst::Cli
                    | X86Inst::Hlt
                    | X86Inst::Iretq
                    | X86Inst::Ud2 => {}
                }

                // Exhaustive control-flow match (no wildcard).
                match inst {
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => break,
                    X86Inst::Hlt => {
                        // Execution may resume after an interrupt at `next` (matching `compute_transitive_static_refs`).
                        if !visited_insts.contains(&next) {
                            work.push(next);
                        }
                        break;
                    }
                    X86Inst::Jmp { target } => {
                        if !is_dead_panic_symbol(symbols, target) {
                            rip = target;
                            continue;
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if !is_dead_panic_symbol(symbols, target) {
                            work.push(target);
                        }
                        rip = next;
                    }
                    X86Inst::Call { target } => {
                        if !is_dead_panic_symbol(symbols, target) && seen_funcs.insert(target) {
                            func_queue.push_back(target);
                        }
                        rip = next;
                    }
                    X86Inst::Nop
                    | X86Inst::Lfence
                    | X86Inst::Cld
                    | X86Inst::Std
                    | X86Inst::Mulx { .. }
                    | X86Inst::Adcx { .. }
                    | X86Inst::Adox { .. }
                    | X86Inst::Simd(_)
                    | X86Inst::Mov { .. }
                    | X86Inst::Movzx { .. }
                    | X86Inst::Movsx { .. }
                    | X86Inst::Cdqe { .. }
                    | X86Inst::Cqo { .. }
                    | X86Inst::Lea { .. }
                    | X86Inst::AluBin { .. }
                    | X86Inst::AluUnary { .. }
                    | X86Inst::Shift { .. }
                    | X86Inst::DoubleShift { .. }
                    | X86Inst::BitTest { .. }
                    | X86Inst::Mul { .. }
                    | X86Inst::Div { .. }
                    | X86Inst::Bswap { .. }
                    | X86Inst::Setcc { .. }
                    | X86Inst::Cmovcc { .. }
                    | X86Inst::Push { .. }
                    | X86Inst::Pop { .. }
                    | X86Inst::Leave
                    | X86Inst::RepMovs { .. }
                    | X86Inst::RepStos { .. }
                    | X86Inst::PortIn { .. }
                    | X86Inst::PortOut { .. }
                    | X86Inst::Rdrand { .. }
                    | X86Inst::Rdseed { .. }
                    | X86Inst::Xchg { .. }
                    | X86Inst::Xadd { .. }
                    | X86Inst::Cmpxchg { .. }
                    | X86Inst::Cpuid
                    | X86Inst::Rdtsc
                    | X86Inst::Sti
                    | X86Inst::Cli => {
                        rip = next;
                    }
                }
            }
        }
    }

    let mut out = Vec::with_capacity(observed_sym_vmas.len());
    for (vma, full_name) in observed_sym_vmas {
        let Some(pol) = match_boot_handoff_policy(&full_name) else {
            let short = short_static_name(&full_name);
            return Err(format!(
                "boot-to-serve handoff gate failed: unclassified writable global `{full_name}` (short `{short}`) @ {vma:#x} referenced by `boot_phase`"
            ));
        };
        let short = pol.symbol_name;
        if pol.class == BootGlobalHandoffClass::InM3SecretFields
            && !M3_SECRET_FIELDS.iter().any(|f| {
                f.parent_region == short || f.parent_region.starts_with(&format!("{short}."))
            })
        {
            return Err(format!(
                "boot-to-serve handoff gate failed: `{short}` classified InM3SecretFields but absent from M3_SECRET_FIELDS"
            ));
        }
        if pol.class == BootGlobalHandoffClass::DmaRxScrubbedOnPopAndTxSink
            && !M3_SINK_REGIONS
                .iter()
                .any(|s| s.base_symbol == short || s.base_symbol.ends_with(&format!("::{short}")))
        {
            return Err(format!(
                "boot-to-serve handoff gate failed: `{short}` classified DmaRxScrubbedOnPopAndTxSink but absent from M3_SINK_REGIONS"
            ));
        }
        out.push(BootHandoffObserved {
            symbol_name: full_name,
            vma,
            class: pol.class,
            justification: pol.justification,
        });
    }
    Ok(out)
}

// ============================================================================
// Step 5: Human-Readable Table Printer for `cargo xtask verify-m3`
// ============================================================================

/// Print all three M3 policy tables (Secrets, Sinks, steady-state RP-1..RP-8) mapped to `docs/hardware-contract.md`.
pub fn print_secrecy_policy_tables(
    pe: &PeSections,
    symbols: &[(u64, String)],
    layout: &OwnedSteadyStateLayout,
    rps: &[ResolvedReleasePoint],
) -> Result<(), String> {
    println!(
        "=== M3 Table 1: Static Initial Secret Byte Ranges (docs/hardware-contract.md §5) ==="
    );
    println!(
        "{:<8} {:<24} {:<38} {:<8} {:<18} {:<7} {:<8} Offset..End (Bytes)",
        "Ref", "Parent Region", "Field", "Kind", "Parent VMA", "Count", "Stride"
    );
    for f in M3_SECRET_FIELDS {
        let (base, _) = resolve_secret_parent_span(pe, symbols, f.parent_region)?;
        let kind_s = match f.kind {
            RegionKind::SecretRo => "SecretRo",
            _ => "BufferRw",
        };
        println!(
            "{:<8} {:<24} {:<38} {:<8} {:#018x} {:<7} {:#06x}   {:#06x}..{:#06x} ({} B total)",
            f.contract_ref,
            f.parent_region,
            f.field_name,
            kind_s,
            base,
            f.instances,
            f.stride,
            f.offset,
            f.offset + f.len,
            f.total_bytes()
        );
    }
    let effective = compute_layout_secret_intervals(layout)?;
    let stack_ovs = layout
        .entry_overrides
        .iter()
        .filter(|ov| ov.region_idx == 0)
        .count();
    let stack_default = layout
        .regions
        .first()
        .map(|r| r.default_class)
        .unwrap_or(RegionDefault::PubUnknown);
    println!(
        "Total static Secret bytes: {} B across {} coalesced intervals | StackFrame (region 0): RegionDefault::{stack_default:?} ({stack_ovs} entry overrides); StackArgRo starts PubUnknown; dynamic taint per SA-1/SA-2\n",
        count_interval_bytes(&effective),
        effective.len()
    );

    println!("=== M3 Table 2: Attacker-Visible Sink Regions (docs/hardware-contract.md §4.1) ===");
    println!(
        "{:<6} {:<16} {:<18} {:<10} {:<7} Notes",
        "Ref", "Region", "Base VMA", "Size", "DMA?"
    );
    for s in M3_SINK_REGIONS {
        let (b, l) = resolve_sink_base_len(symbols, s)?;
        println!(
            "{:<6} {:<16} {:#018x} {:<10} {:<7} {}",
            s.contract_ref, s.name, b, l, s.is_dma, s.notes
        );
    }
    println!(
        "Note: Serial port COM1 (0x3f8..=0x3fd) and MMIO/port instructions are observed automatically via `SpecObs::PortOut`.\n"
    );

    println!(
        "=== M3 Table 3: Allowed Release Points RP-1..RP-8 (docs/hardware-contract.md §6; {} steady-state sites) ===",
        rps.len()
    );
    println!(
        "{:<6} {:<13} {:<40} {:<18} {:<12} {:<9} What Is Released",
        "ID", "Contract Ref", "Symbol", "RIP", "Shape", "MaxBytes"
    );
    for rp in rps {
        let shape_str = match rp.spec.what {
            ReleaseWhat::Reg { .. } => "ScalarReg",
            ReleaseWhat::MemSlice {
                len_src: ReleaseValSource::Const(_),
                ..
            } => "FixedSlice",
            ReleaseWhat::MemSlice { .. } => "DynamicSlice",
        };
        let extra = rp
            .entropy_tag
            .as_ref()
            .map(|t| format!(" [tag={t}]"))
            .unwrap_or_default();
        println!(
            "{:<6} {:<13} {:<40} {:#018x} {:<12} {:<9} {}{}",
            rp.rp_name,
            rp.contract_ref,
            rp.symbol,
            rp.spec.rip,
            shape_str,
            rp.max_bytes,
            rp.what_released,
            extra
        );
    }
    println!(
        "Audited 0-RP sites: `drain_tls13_app_records` (secret HTTPS body) and {} static secret-tag `hardware_entropy_32` calls + `{}`\n",
        M3_RP8_SECRET_TAGS.len(),
        M3_RP8_DYNAMIC_SECRET_CALLER
    );
    let handoff = verify_boot_to_serve_handoff(pe, symbols)?;
    println!(
        "=== M3 Table 4: Boot-to-Serve Handoff Writable Globals ({} observed in `boot_phase`) ===",
        handoff.len()
    );
    for h in &handoff {
        println!(
            "  {:#018x}  {:<24}  {:?}  ({})",
            h.vma,
            short_static_name(&h.symbol_name),
            h.class,
            h.justification
        );
    }
    println!();
    Ok(())
}
