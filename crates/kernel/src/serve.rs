//! Steady-state network serving, DHCP/ARP boot phase, and live secret lifecycle.
#![allow(
    clippy::doc_lazy_continuation,
    clippy::manual_map,
    clippy::manual_range_contains
)]

use core::mem::MaybeUninit;
use core::ptr::addr_of_mut;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering, compiler_fence};

use uws_content_format::Content;
use uws_net::{
    BUDDY_ACK_FREE_SEQ_OFF, BUDDY_CH_WIRE_CAP, BUDDY_CT_SLOT_BYTES, BUDDY_HS_SLOTS,
    BUDDY_PUB_HS_CH_WIRE_OFF, BUDDY_PUB_IN_ACKS_OFF, BUDDY_PUB_OUT_REQS_OFF,
    BUDDY_PUB_OUT_RESPS_OFF, BUDDY_PUB_TX_IDLE_HINT_OFF, BUDDY_PUB_TX_LOAD_BUSY_OFF,
    BUDDY_REQ_SEQ_OFF, BUDDY_RESP_DONE_SEQ_OFF, BUDDY_SEC_AEAD_KEYS_OFF, BUDDY_SEC_HS_SECRETS_OFF,
    BUDDY_SLOTS, BUDDY_STATUS_ERR_BAD_REQ, BUDDY_STATUS_ERR_HS, BUDDY_STATUS_OK, BuddyAckPub,
    BuddyAeadKeyIv, BuddyHsResult, BuddyHsSecrets, BuddyReqPub, BuddyRespPub, IPV6_PHASE_BOUND,
    MIN_TX_BUF_LEN, NetState, PHASE_BOUND, REQ_KIND_SEAL_APP_RECORD, REQ_KIND_TLS13_HS,
    TLS_APP_RECORD_MAX_ENC, TLS_HS_CAP, TLS_POOL_SIZE, TX_OFFLOAD_CSUM, TX_OFFLOAD_TSO4,
    TX_OFFLOAD_TSO6, TlsServerConfig, TxMeta, buddy_process_tls13_client_hello,
    buddy_seal_app_record_raw,
};
#[cfg(feature = "pod-vault")]
use uws_net::{
    BUDDY_SEC_NST_SECRETS_OFF, BuddyNstReqSecrets, REQ_KIND_NONE, REQ_KIND_SEAL_NST,
    buddy_verify_client_finished_and_seal_nst,
};

const fn parse_ipv6_prefix_len() -> u8 {
    match option_env!("UWS_IPV6_PREFIX_LEN") {
        None => 128,
        Some(s) => {
            let b = s.as_bytes();
            if b.is_empty() {
                return 128;
            }
            let mut val: u16 = 0;
            let mut i = 0;
            while i < b.len() {
                let c = b[i];
                assert!(
                    c >= b'0' && c <= b'9',
                    "UWS_IPV6_PREFIX_LEN must contain ASCII digits only"
                );
                val = val * 10 + (c - b'0') as u16;
                assert!(val <= 128, "UWS_IPV6_PREFIX_LEN must be in 64..=128");
                i += 1;
            }
            assert!(val >= 64, "UWS_IPV6_PREFIX_LEN must be in 64..=128");
            val as u8
        }
    }
}

const IPV6_PREFIX_LEN: u8 = parse_ipv6_prefix_len();

use crate::arch;
use crate::client;
use crate::println;
use crate::serial;
use crate::virtio_net::VirtioNet;

/// 4 KiB-aligned, page-padded wrapper around `NetState` (`0x521000 B` == `1313` pages) so
/// `--features pod-vault` can unmap `LIVE_NET` cleanly on Vault Cores `2p + 1` without
/// touching adjacent `.bss` statics, while keeping `offset_of!(AlignedLiveNet, inner) == 0`.
const LIVE_NET_PAGE_PAD: usize =
    uws_mmu::PAGE_SIZE - (core::mem::size_of::<NetState>() % uws_mmu::PAGE_SIZE);

#[repr(C, align(4096))]
pub(crate) struct AlignedLiveNet {
    pub(crate) inner: NetState,
    _page_pad: [u8; LIVE_NET_PAGE_PAD],
}

impl AlignedLiveNet {
    const fn zeroed() -> Self {
        Self {
            inner: NetState::zeroed(),
            _page_pad: [0u8; LIVE_NET_PAGE_PAD],
        }
    }
}

/// Live server TLS configuration and TCP/TLS connection pool in `.bss` so
/// CPU exception handlers (`0..31`) and `panic!` can deterministically scrub
/// all private keys, session traffic keys, and origin tokens before resetting.
static mut LIVE_TLS_CFG: MaybeUninit<TlsServerConfig> = MaybeUninit::zeroed();
pub(crate) static mut LIVE_NET: AlignedLiveNet = AlignedLiveNet::zeroed();
pub(crate) static mut LIVE_DRBG: uws_tls::drbg::FastKeyErasureDrbg =
    uws_tls::drbg::FastKeyErasureDrbg::zeroed();
static LAST_TLS_HANDSHAKES_STARTED: AtomicU64 = AtomicU64::new(0);
static EPHEMERAL_RNG_COUNTER: AtomicU64 = AtomicU64::new(5);
static CORE0_CTRL_ACTIVE: AtomicBool = AtomicBool::new(false);
static BUDDY_SLABS_ACTIVE: AtomicBool = AtomicBool::new(false);

/// Per-core scrub role for `--features pod-vault`:
/// - `0`: pre-split boot core (both `LIVE_NET` and `LIVE_TLS_CFG` mapped)
/// - `1`: Frontend Core `2p` (`LIVE_TLS_CFG + 0x2000` UNMAPPED!)
/// - `2`: Vault Core `2p + 1` (`LIVE_NET` UNMAPPED!)
#[cfg(feature = "pod-vault")]
static POD_VAULT_SCRUB_ROLE: AtomicU64 = AtomicU64::new(0);

#[cfg(feature = "pod-vault")]
pub(crate) const POD_VAULT_ROLE_FRONTEND: u64 = 1;
#[cfg(feature = "pod-vault")]
pub(crate) const POD_VAULT_ROLE_VAULT: u64 = 2;

#[cfg(feature = "pod-vault")]
pub(crate) fn set_pod_vault_scrub_role(role: u64) {
    POD_VAULT_SCRUB_ROLE.store(role, Ordering::SeqCst);
}

#[cfg(feature = "pod-vault")]
pub(crate) fn pod_vault_scrub_role_vma() -> u64 {
    core::ptr::addr_of!(POD_VAULT_SCRUB_ROLE) as u64
}

/// Return `(start_vma, num_pages)` of 4 KiB-aligned `LIVE_NET` (`1313` pages = `0x521000` B).
#[cfg(feature = "pod-vault")]
pub(crate) fn live_net_vma_and_pages() -> (u64, usize) {
    (
        core::ptr::addr_of!(LIVE_NET) as u64,
        core::mem::size_of::<AlignedLiveNet>() / uws_mmu::PAGE_SIZE,
    )
}

/// Return the 4 KiB-aligned virtual address of `LIVE_TLS_CFG.vault` (`LIVE_TLS_CFG + 0x2000`).
#[cfg(feature = "pod-vault")]
pub(crate) fn live_tls_cfg_vault_page_vma() -> u64 {
    (core::ptr::addr_of!(LIVE_TLS_CFG) as u64) + 0x2000
}

/// Volatile-zero Core 0's local `[LIVE_TLS_CFG + 0x2000 .. +0x3000)` page right before
/// unmapping it from `CR3[0]` during `--features pod-vault` lock-down.
#[cfg(feature = "pod-vault")]
pub(crate) fn scrub_core0_vault_page_before_unmap() {
    // SAFETY: called once on single-threaded Core 0 after Vault APs have cloned `LIVE_TLS_CFG`
    // and right before `CR3[0]` unmaps `[LIVE_TLS_CFG + 0x2000 .. +0x3000)`.
    unsafe {
        let ptr = live_tls_cfg_vault_page_vma() as *mut u8;
        let mut i = 0usize;
        while i < uws_mmu::PAGE_SIZE {
            core::ptr::write_volatile(ptr.add(i), 0);
            i += 1;
        }
    }
    compiler_fence(Ordering::SeqCst);
}

const BUDDY_SLOT_FREE: u8 = 0;
const BUDDY_SLOT_IN_FLIGHT: u8 = 1;
const BUDDY_SLOT_READY: u8 = 2;
const BUDDY_SLOT_DMA_PINNED: u8 = 3;
const BUDDY_NO_HINT: u8 = 0xff;

/// Strictly public per-core buddy requester/worker tracking state in `.bss` (**0 secret bytes**).
/// Keeps `size_of::<TrafficKeys>() == 46` and `size_of::<TlsTcpConn>() == 0xa2e8` unchanged.
#[repr(C)]
struct BuddyRuntimeState {
    tx_slot_state: [u8; BUDDY_SLOTS],
    tx_slot_conn: [u16; BUDDY_SLOTS],
    tx_slot_gen: [u16; BUDDY_SLOTS],
    tx_slot_rec_idx: [u32; BUDDY_SLOTS],
    tx_slot_seq: [u64; BUDDY_SLOTS],
    tx_slot_out_len: [u32; BUDDY_SLOTS],
    tx_slot_status: [u32; BUDDY_SLOTS],
    rx_last_req_seq: [u64; BUDDY_SLOTS],
    next_req_seq: u64,
    conn_gen: [u16; TLS_POOL_SIZE],
    conn_last_tx_sent: [u32; TLS_POOL_SIZE],
    conn_last_seq_base: [u64; TLS_POOL_SIZE],
    conn_last_state: [u8; TLS_POOL_SIZE],
    conn_next_hint: [u8; TLS_POOL_SIZE],
    /// Strictly public scratch buffer for framing L2/L3/L4 headers (0 secret bytes).
    pub_hdr_scratch: [u8; 128],
    tx_slot_t_total_bytes: [u64; BUDDY_SLOTS],
    tx_slot_t_buf_len: [u32; BUDDY_SLOTS],
    tx_slot_ch_len: [u16; BUDDY_SLOTS],
    tx_slot_cipher_suite: [u16; BUDDY_SLOTS],
    tx_slot_kind: [u8; BUDDY_SLOTS],
    tx_slot_hs_slot: [u8; BUDDY_SLOTS],
    tx_slot_resumed: [u8; BUDDY_SLOTS],
    tx_hs_slot_owner: [u8; BUDDY_HS_SLOTS],
    conn_hs_pending: [u8; TLS_POOL_SIZE],
    /// Strictly public scratch buffer for snapshotting inbound `ClientHello` wire bytes (0 secrets).
    rx_ch_scratch: [u8; 4352],
    /// Strictly public scratch buffer for post-`RP-1..RP-5` TLS 1.3 server handshake flights (0 secrets).
    hs_flight_scratch: [u8; TLS_HS_CAP],
    /// Strictly public scratch metadata for `buddy_process_tls13_client_hello` (0 secrets).
    hs_res_scratch: BuddyHsResult,
}

impl BuddyRuntimeState {
    const fn zeroed() -> Self {
        Self {
            tx_slot_state: [BUDDY_SLOT_FREE; BUDDY_SLOTS],
            tx_slot_conn: [0u16; BUDDY_SLOTS],
            tx_slot_gen: [0u16; BUDDY_SLOTS],
            tx_slot_rec_idx: [0u32; BUDDY_SLOTS],
            tx_slot_seq: [0u64; BUDDY_SLOTS],
            tx_slot_out_len: [0u32; BUDDY_SLOTS],
            tx_slot_status: [0u32; BUDDY_SLOTS],
            rx_last_req_seq: [0u64; BUDDY_SLOTS],
            next_req_seq: 1,
            conn_gen: [0u16; TLS_POOL_SIZE],
            conn_last_tx_sent: [0u32; TLS_POOL_SIZE],
            conn_last_seq_base: [0u64; TLS_POOL_SIZE],
            conn_last_state: [0u8; TLS_POOL_SIZE],
            conn_next_hint: [BUDDY_NO_HINT; TLS_POOL_SIZE],
            pub_hdr_scratch: [0u8; 128],
            tx_slot_t_total_bytes: [0u64; BUDDY_SLOTS],
            tx_slot_t_buf_len: [0u32; BUDDY_SLOTS],
            tx_slot_ch_len: [0u16; BUDDY_SLOTS],
            tx_slot_cipher_suite: [0u16; BUDDY_SLOTS],
            tx_slot_kind: [REQ_KIND_SEAL_APP_RECORD as u8; BUDDY_SLOTS],
            tx_slot_hs_slot: [0u8; BUDDY_SLOTS],
            tx_slot_resumed: [0u8; BUDDY_SLOTS],
            tx_hs_slot_owner: [BUDDY_NO_HINT; BUDDY_HS_SLOTS],
            conn_hs_pending: [BUDDY_NO_HINT; TLS_POOL_SIZE],
            rx_ch_scratch: [0u8; 4352],
            hs_flight_scratch: [0u8; TLS_HS_CAP],
            hs_res_scratch: BuddyHsResult::zeroed(),
        }
    }
}

static mut LIVE_BUDDY_STATE: BuddyRuntimeState = BuddyRuntimeState::zeroed();
const _: () = assert!(core::mem::size_of::<BuddyRuntimeState>() == 15_208);

pub(crate) fn set_core0_ctrl_active(active: bool) {
    CORE0_CTRL_ACTIVE.store(active, Ordering::Relaxed);
}

pub(crate) fn set_buddy_slabs_active(active: bool) {
    BUDDY_SLABS_ACTIVE.store(active, Ordering::Relaxed);
}

#[inline(always)]
fn buddy_slabs_active() -> bool {
    BUDDY_SLABS_ACTIVE.load(Ordering::Relaxed)
}

#[inline(always)]
unsafe fn buddy_atomic_load_acquire(addr: usize) -> u64 {
    // SAFETY: caller guarantees `addr` is 8-byte aligned inside a mapped `BUDDY_RX_PUB` page.
    // On x86-64 TSO, `Acquire` emits a plain `mov` (0 `LOCK`, 0 `fence(SeqCst)`).
    unsafe { (*(addr as *const AtomicU64)).load(Ordering::Acquire) }
}

#[inline(always)]
unsafe fn buddy_atomic_store_release(addr: usize, val: u64) {
    // SAFETY: caller guarantees `addr` is 8-byte aligned inside a mapped `BUDDY_TX_PUB` page.
    // On x86-64 TSO, `Release` emits a plain `mov` (0 `LOCK`, 0 `fence(SeqCst)`).
    unsafe { (*(addr as *const AtomicU64)).store(val, Ordering::Release) }
}

#[inline(never)]
fn buddy_publish_net_tx_load(net: &NetState, idle_hint: u32) {
    if !buddy_slabs_active() {
        return;
    }
    let busy = net.count_tx_pending_conns();
    buddy_publish_tx_load(busy, idle_hint);
}

#[inline(never)]
fn buddy_publish_tx_load(busy_conns: u32, idle_hint: u32) {
    if !buddy_slabs_active() {
        return;
    }
    // SAFETY: `BUDDY_TX_PUB_VMA` is mapped `RW- | NX` on this core.
    unsafe {
        core::ptr::write_volatile(
            (uws_mmu::BUDDY_TX_PUB_VMA + BUDDY_PUB_TX_LOAD_BUSY_OFF) as *mut u32,
            busy_conns,
        );
        core::ptr::write_volatile(
            (uws_mmu::BUDDY_TX_PUB_VMA + BUDDY_PUB_TX_IDLE_HINT_OFF) as *mut u32,
            idle_hint,
        );
    }
}

#[inline(always)]
fn buddy_release_free_seq(slot: usize, gen_seq: u64) {
    if slot >= BUDDY_SLOTS {
        return;
    }
    let addr = uws_mmu::BUDDY_TX_PUB_VMA
        + BUDDY_PUB_IN_ACKS_OFF
        + slot * size_of::<BuddyAckPub>()
        + BUDDY_ACK_FREE_SEQ_OFF;
    // SAFETY: `slot < BUDDY_SLOTS` inside mapped `RW- | NX` `BUDDY_TX_PUB`.
    unsafe { buddy_atomic_store_release(addr, gen_seq) };
}

#[inline(never)]
fn buddy_sync_conn_gen(bs: &mut BuddyRuntimeState, net: &NetState, conn_idx: usize) -> u16 {
    let idx = conn_idx & (TLS_POOL_SIZE - 1);
    let (state, tx_sent, seq_base) = net.slot_conn_snapshot(idx);
    if state == uws_net::TCP_CLOSED
        || state != bs.conn_last_state[idx]
        || seq_base != bs.conn_last_seq_base[idx]
        || tx_sent < bs.conn_last_tx_sent[idx]
    {
        bs.conn_gen[idx] = bs.conn_gen[idx].wrapping_add(1);
        bs.conn_next_hint[idx] = BUDDY_NO_HINT;
    }
    bs.conn_last_state[idx] = state;
    bs.conn_last_tx_sent[idx] = tx_sent;
    bs.conn_last_seq_base[idx] = seq_base;
    bs.conn_gen[idx]
}

#[cfg(not(feature = "pod-vault"))]
#[inline(always)]
fn buddy_read_peer_idle_hint() -> u32 {
    if !buddy_slabs_active() {
        return 0;
    }
    // SAFETY: `BUDDY_RX_PUB_VMA` is mapped `R-- | NX` on this core.
    unsafe {
        core::ptr::read_volatile(
            (uws_mmu::BUDDY_RX_PUB_VMA + BUDDY_PUB_TX_IDLE_HINT_OFF) as *const u32,
        )
    }
}

#[inline(always)]
fn pack_mac_u64(mac: &[u8; 6]) -> u64 {
    (mac[0] as u64)
        | ((mac[1] as u64) << 8)
        | ((mac[2] as u64) << 16)
        | ((mac[3] as u64) << 24)
        | ((mac[4] as u64) << 32)
        | ((mac[5] as u64) << 40)
}

#[inline(always)]
fn unpack_mac_u64(v: u64) -> [u8; 6] {
    [
        (v & 0xff) as u8,
        ((v >> 8) & 0xff) as u8,
        ((v >> 16) & 0xff) as u8,
        ((v >> 24) & 0xff) as u8,
        ((v >> 32) & 0xff) as u8,
        ((v >> 40) & 0xff) as u8,
    ]
}

#[inline(never)]
fn buddy_rotate_ephemerals(mac: &[u8; 6], tls_cfg: &mut TlsServerConfig) {
    let mut x25519_priv = drbg_secret_32(b"uws-x255", mac);
    tls_cfg.set_x25519_priv_and_cache_pub(uws_tls::Secret::new(x25519_priv));
    uws_tls::aead::zeroize_32(&mut x25519_priv);
    let mut server_random = drbg_public_32(b"uws-srnd", mac);
    tls_cfg.server_random = server_random;
    uws_tls::aead::zeroize_32(&mut server_random);
    let mut mlkem_encaps_m = drbg_secret_32(b"uws-mlkm", mac);
    tls_cfg.set_mlkem_encaps_m(mlkem_encaps_m);
    uws_tls::aead::zeroize_32(&mut mlkem_encaps_m);
}

/// Buddy worker handler for `REQ_KIND_TLS13_HS`: reads raw `ClientHello` from
/// `BUDDY_RX_PUB.hs_client_hello_wire[hs_slot]`, executes Verus-verified
/// `buddy_process_tls13_client_hello` into a stack-local flight buffer (firing existing
/// `RP-1..RP-5` unchanged!) and `BUDDY_TX_SEC.out_hs_secrets[hs_slot]`, copies public flight
/// bytes into `BUDDY_TX_CT.ct_slots[s]`, writes public metadata into `BUDDY_TX_PUB.out_resps[s]`,
/// publishes `done_seq` via `Release` store, and rotates this core's ephemeral keys.
/// @ct_contract(name = "BuddyHandleHsSlot", m3, layer = L0, range(s = 0..=15, hs_slot = 0..=1, ch_len = 0..=2048), globals(LIVE_TLS_CFG, LIVE_DRBG, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[inline(never)]
fn buddy_handle_hs_slot(
    s: usize,
    hs_slot: usize,
    ch_len: usize,
    now_unix: u64,
    req_seq: u64,
    mac_packed: u64,
) {
    let s = core::hint::black_box(s);
    let hs_slot = core::hint::black_box(hs_slot);
    let ch_len = core::hint::black_box(ch_len);
    if s >= BUDDY_SLOTS {
        return;
    }
    let mut status = BUDDY_STATUS_ERR_BAD_REQ;
    let mut resumed: u8 = 0;
    let mut has_origin_verify: u8 = 0;
    let mut cipher_suite: u16 = 0;
    let mut out_len: u32 = 0;
    let mut transcript_buf_len: u32 = 0;
    let mut transcript_total_bytes: u64 = 0;
    let mut did_hs = false;
    if hs_slot < BUDDY_HS_SLOTS && ch_len >= 5 && ch_len <= BUDDY_CH_WIRE_CAP {
        // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE` (`PubUnknown`, 0 secret bytes).
        let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
        let src_off = core::hint::black_box(BUDDY_PUB_HS_CH_WIRE_OFF + hs_slot * BUDDY_CH_WIRE_CAP);
        if src_off > BUDDY_PUB_HS_CH_WIRE_OFF + (BUDDY_HS_SLOTS - 1) * BUDDY_CH_WIRE_CAP {
            return;
        }
        let src_base = (uws_mmu::BUDDY_RX_PUB_VMA as *const u8).wrapping_add(src_off) as usize;
        // SAFETY: `hs_slot < BUDDY_HS_SLOTS` and `ch_len <= BUDDY_CH_WIRE_CAP` inside `R-- | NX` `BUDDY_RX_PUB`.
        unsafe {
            let src = src_base as *const u8;
            let mut i = 0usize;
            while i < ch_len {
                let idx = core::hint::black_box(i);
                if idx >= ch_len || idx >= BUDDY_CH_WIRE_CAP {
                    break;
                }
                bs.rx_ch_scratch[idx] = core::ptr::read_volatile(src.add(idx));
                i += 1;
            }
        }
        let ticket_epoch_secs = (((now_unix >> 6) & 0x03ff_ffff) << 6) as u32;
        // SAFETY: `LIVE_TLS_CFG` is initialized before `serve_loop`; `hs_slot in 0..2` selects
        // one of two constant 320-byte `BuddyHsSecrets` slots inside `RW- | NX` `BUDDY_TX_SEC`.
        let hs_ok = unsafe {
            let tls_cfg = (*addr_of_mut!(LIVE_TLS_CFG)).assume_init_ref();
            if hs_slot == 0 {
                let out_sec = &mut *((uws_mmu::BUDDY_TX_SEC_VMA + BUDDY_SEC_HS_SECRETS_OFF)
                    as *mut BuddyHsSecrets);
                buddy_process_tls13_client_hello(
                    tls_cfg,
                    &bs.rx_ch_scratch,
                    ch_len,
                    ticket_epoch_secs,
                    &mut bs.hs_flight_scratch,
                    out_sec,
                    &mut bs.hs_res_scratch,
                )
            } else {
                let out_sec = &mut *((uws_mmu::BUDDY_TX_SEC_VMA
                    + BUDDY_SEC_HS_SECRETS_OFF
                    + size_of::<BuddyHsSecrets>())
                    as *mut BuddyHsSecrets);
                buddy_process_tls13_client_hello(
                    tls_cfg,
                    &bs.rx_ch_scratch,
                    ch_len,
                    ticket_epoch_secs,
                    &mut bs.hs_flight_scratch,
                    out_sec,
                    &mut bs.hs_res_scratch,
                )
            }
        };
        did_hs = true;
        let hr = bs.hs_res_scratch;
        if hs_ok && hr.out_len >= 7 && hr.out_len <= TLS_HS_CAP {
            let dst_off = core::hint::black_box(s * BUDDY_CT_SLOT_BYTES);
            if dst_off > (BUDDY_SLOTS - 1) * BUDDY_CT_SLOT_BYTES {
                return;
            }
            let dst_base = (uws_mmu::BUDDY_TX_CT_VMA as *mut u8).wrapping_add(dst_off) as usize;
            // SAFETY: `s < BUDDY_SLOTS` and `hr.out_len <= TLS_HS_CAP < BUDDY_CT_SLOT_BYTES`.
            unsafe {
                let dst = dst_base as *mut u8;
                let mut i = 0usize;
                while i < hr.out_len {
                    let idx = core::hint::black_box(i);
                    if idx >= hr.out_len || idx >= TLS_HS_CAP || idx >= BUDDY_CT_SLOT_BYTES {
                        break;
                    }
                    core::ptr::write_volatile(dst.add(idx), bs.hs_flight_scratch[idx]);
                    i += 1;
                }
            }
            status = BUDDY_STATUS_OK;
            resumed = hr.resumed;
            has_origin_verify = hr.has_origin_verify;
            cipher_suite = hr.cipher_suite;
            out_len = hr.out_len as u32;
            transcript_buf_len = hr.transcript_buf_len;
            transcript_total_bytes = hr.transcript_total_bytes;
        } else {
            status = BUDDY_STATUS_ERR_HS;
        }
    }
    let resp_off = core::hint::black_box(BUDDY_PUB_OUT_RESPS_OFF + s * size_of::<BuddyRespPub>());
    if resp_off > BUDDY_PUB_OUT_RESPS_OFF + (BUDDY_SLOTS - 1) * size_of::<BuddyRespPub>() {
        return;
    }
    let resp_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(resp_off) as usize;
    // SAFETY: `s < BUDDY_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB`.
    unsafe {
        let rp = resp_base as *mut BuddyRespPub;
        core::ptr::write_volatile(&raw mut (*rp).status, status);
        core::ptr::write_volatile(&raw mut (*rp).resumed, resumed);
        core::ptr::write_volatile(&raw mut (*rp).cipher_suite, cipher_suite);
        core::ptr::write_volatile(&raw mut (*rp).out_len, out_len);
        core::ptr::write_volatile(&raw mut (*rp).transcript_buf_len, transcript_buf_len);
        core::ptr::write_volatile(
            &raw mut (*rp).transcript_total_bytes,
            transcript_total_bytes,
        );
        core::ptr::write_volatile(&raw mut (*rp).hs_slot, hs_slot as u8);
        core::ptr::write_volatile(&raw mut (*rp).has_origin_verify, has_origin_verify);
        buddy_atomic_store_release(resp_base + BUDDY_RESP_DONE_SEQ_OFF, req_seq);
        (*addr_of_mut!(LIVE_BUDDY_STATE)).rx_last_req_seq[s] = req_seq;
    }
    if did_hs {
        let mac = unpack_mac_u64(mac_packed);
        // SAFETY: per-core private `.bss` `LIVE_TLS_CFG`.
        unsafe {
            let tls_cfg = (*addr_of_mut!(LIVE_TLS_CFG)).assume_init_mut();
            buddy_rotate_ephemerals(&mac, tls_cfg);
        }
    }
}

/// Handle one pending inbound buddy request slot in straight-line code (keeping `content`
/// out of loop-carried register spills so M2/M3 preserve `&LIVE_CONTENT` into `copy_range`).
/// @ct_contract(name = "BuddyHandleSlot", m3, layer = L0, content, range(s = 0..=15), globals(BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[inline(never)]
fn buddy_handle_inbound_slot(content: &Content<'static>, s: usize, req_seq: u64) {
    if s >= BUDDY_SLOTS {
        return;
    }
    let req_base =
        uws_mmu::BUDDY_RX_PUB_VMA + BUDDY_PUB_OUT_REQS_OFF + s * size_of::<BuddyReqPub>();
    // Copy request fields into 8-byte-aligned stack locals via volatile reads
    // (avoids `align(64)` stack realignment `and rsp, -64` rejected by M2/M3).
    // SAFETY: `req_base` is 64-byte aligned inside `R-- | NX` `BUDDY_RX_PUB`.
    let (req_kind, cipher_suite, max_pt, pt_off, record_seq, resp) = unsafe {
        let p = req_base as *const BuddyReqPub;
        (
            core::ptr::read_volatile(&raw const (*p).req_kind),
            core::ptr::read_volatile(&raw const (*p).cipher_suite),
            core::ptr::read_volatile(&raw const (*p).max_pt),
            core::ptr::read_volatile(&raw const (*p).pt_off),
            core::ptr::read_volatile(&raw const (*p).record_seq),
            core::ptr::read_volatile(&raw const (*p).resp),
        )
    };
    let mut status = BUDDY_STATUS_ERR_BAD_REQ;
    let mut out_len = 0u32;
    if req_kind == REQ_KIND_SEAL_APP_RECORD {
        // Read pure-secret AEAD key/IV into plain stack locals from `BUDDY_RX_SEC`.
        let key_base =
            uws_mmu::BUDDY_RX_SEC_VMA + BUDDY_SEC_AEAD_KEYS_OFF + s * size_of::<BuddyAeadKeyIv>();
        let mut key = [0u8; 32];
        let mut iv = [0u8; 12];
        // SAFETY: `s < BUDDY_SLOTS` inside `R-- | NX` `BUDDY_RX_SEC`.
        unsafe {
            let src = key_base as *const u8;
            let mut i = 0usize;
            while i < 32 {
                key[i] = core::ptr::read_volatile(src.add(i));
                i += 1;
            }
            let mut j = 0usize;
            while j < 12 {
                iv[j] = core::ptr::read_volatile(src.add(32 + j));
                j += 1;
            }
        }
        // Stack-local ciphertext output fires `RP-1` unchanged at `Ret` (zero `RP-1`/`is_sink` collision).
        let mut rec_out = [0u8; BUDDY_CT_SLOT_BYTES];
        let res = buddy_seal_app_record_raw(
            content,
            req_kind,
            cipher_suite,
            max_pt,
            pt_off,
            record_seq,
            &resp,
            &key,
            &iv,
            &mut rec_out,
        );
        arch::zeroize_bytes(&mut key);
        arch::zeroize_bytes(&mut iv);
        if let Some(rec_n) = res
            && rec_n >= 23
            && rec_n <= TLS_APP_RECORD_MAX_ENC
        {
            // Copy released public ciphertext into `BUDDY_TX_CT.ct_slots[s]`.
            let dst_off = core::hint::black_box(s * BUDDY_CT_SLOT_BYTES);
            if dst_off > (BUDDY_SLOTS - 1) * BUDDY_CT_SLOT_BYTES {
                return;
            }
            let dst_base = (uws_mmu::BUDDY_TX_CT_VMA as *mut u8).wrapping_add(dst_off) as usize;
            // SAFETY: `s < BUDDY_SLOTS` and `rec_n <= TLS_APP_RECORD_MAX_ENC < BUDDY_CT_SLOT_BYTES`.
            unsafe {
                let dst = dst_base as *mut u8;
                let mut i = 0usize;
                while i < rec_n {
                    let idx = core::hint::black_box(i);
                    if idx >= rec_n || idx >= BUDDY_CT_SLOT_BYTES {
                        break;
                    }
                    core::ptr::write_volatile(dst.add(idx), rec_out[idx]);
                    i += 1;
                }
            }
            out_len = rec_n as u32;
            status = BUDDY_STATUS_OK;
        }
    }
    let resp_off = core::hint::black_box(BUDDY_PUB_OUT_RESPS_OFF + s * size_of::<BuddyRespPub>());
    if resp_off > BUDDY_PUB_OUT_RESPS_OFF + (BUDDY_SLOTS - 1) * size_of::<BuddyRespPub>() {
        return;
    }
    let resp_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(resp_off) as usize;
    // SAFETY: `s < BUDDY_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB`.
    unsafe {
        let rp = resp_base as *mut BuddyRespPub;
        core::ptr::write_volatile(&raw mut (*rp).status, status);
        core::ptr::write_volatile(&raw mut (*rp).resumed, 0);
        core::ptr::write_volatile(&raw mut (*rp).cipher_suite, 0);
        core::ptr::write_volatile(&raw mut (*rp).out_len, out_len);
        buddy_atomic_store_release(resp_base + BUDDY_RESP_DONE_SEQ_OFF, req_seq);
        (*addr_of_mut!(LIVE_BUDDY_STATE)).rx_last_req_seq[s] = req_seq;
    }
}

/// Buddy worker path: scan `BUDDY_RX_PUB.out_reqs[0..16]` via `Acquire` load of `req_seq`,
/// seal `REQ_KIND_SEAL_APP_RECORD` into a stack-local buffer via Verus-verified
/// `buddy_seal_app_record` (firing `RP-1` unchanged before copying public ciphertext into
/// `BUDDY_TX_CT`), zeroize stack-local key/IV, and publish `done_seq` via `Release` store.
/// @ct_contract(name = "BuddyPollInbound", m3, layer = L1, content, globals(LIVE_TLS_CFG, LIVE_DRBG, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE), ret = u64_m3)
#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn poll_buddy_inbound_reqs(content: &Content<'static>, mac_packed: u64) -> usize {
    if !buddy_slabs_active() {
        return 0;
    }
    let mut handled = 0usize;
    let mut s = 0usize;
    while s < BUDDY_SLOTS {
        let req_base =
            uws_mmu::BUDDY_RX_PUB_VMA + BUDDY_PUB_OUT_REQS_OFF + s * size_of::<BuddyReqPub>();
        // SAFETY: `s < BUDDY_SLOTS` inside `R-- | NX` `BUDDY_RX_PUB`.
        let req_seq = unsafe { buddy_atomic_load_acquire(req_base + BUDDY_REQ_SEQ_OFF) };
        let last_seq = unsafe { (*addr_of_mut!(LIVE_BUDDY_STATE)).rx_last_req_seq[s] };
        let ack_addr = uws_mmu::BUDDY_RX_PUB_VMA
            + BUDDY_PUB_IN_ACKS_OFF
            + s * size_of::<BuddyAckPub>()
            + BUDDY_ACK_FREE_SEQ_OFF;
        // SAFETY: `s < BUDDY_SLOTS` inside `R-- | NX` `BUDDY_RX_PUB`.
        let peer_free_seq = unsafe { buddy_atomic_load_acquire(ack_addr) };
        if req_seq != 0 && req_seq != last_seq && (last_seq == 0 || peer_free_seq >= last_seq) {
            let (req_kind, hs_slot, ch_len, now_unix) = unsafe {
                let p = req_base as *const BuddyReqPub;
                (
                    core::ptr::read_volatile(&raw const (*p).req_kind),
                    core::ptr::read_volatile(&raw const (*p).hs_slot),
                    core::ptr::read_volatile(&raw const (*p).ch_len),
                    core::ptr::read_volatile(&raw const (*p).now_unix),
                )
            };
            if req_kind == REQ_KIND_TLS13_HS {
                let hs_arg = hs_slot as usize;
                let ch_arg = ch_len as usize;
                if hs_arg < BUDDY_HS_SLOTS && ch_arg <= BUDDY_CH_WIRE_CAP {
                    buddy_handle_hs_slot(s, hs_arg, ch_arg, now_unix, req_seq, mac_packed);
                } else {
                    buddy_handle_hs_slot(s, 0, 0, now_unix, req_seq, mac_packed);
                }
            } else {
                buddy_handle_inbound_slot(content, s, req_seq);
            }
            handled += 1;
        }
        s += 1;
    }
    handled
}

#[inline(never)]
fn buddy_harvest_inflight_slot(bs: &mut BuddyRuntimeState, net: &NetState, s: usize) {
    if s >= BUDDY_SLOTS {
        return;
    }
    if bs.tx_slot_state[s] == BUDDY_SLOT_READY
        && bs.tx_slot_kind[s] == REQ_KIND_SEAL_APP_RECORD as u8
    {
        let cidx = (bs.tx_slot_conn[s] as usize) & (TLS_POOL_SIZE - 1);
        let cur_gen = buddy_sync_conn_gen(bs, net, cidx);
        if bs.tx_slot_gen[s] != cur_gen || bs.conn_next_hint[cidx] != s as u8 {
            let seq = bs.tx_slot_seq[s];
            if bs.conn_next_hint[cidx] == s as u8 {
                bs.conn_next_hint[cidx] = BUDDY_NO_HINT;
            }
            bs.tx_slot_state[s] = BUDDY_SLOT_FREE;
            buddy_release_free_seq(s, seq);
        }
        return;
    }
    if bs.tx_slot_state[s] != BUDDY_SLOT_IN_FLIGHT {
        return;
    }
    let resp_base =
        uws_mmu::BUDDY_RX_PUB_VMA + BUDDY_PUB_OUT_RESPS_OFF + s * size_of::<BuddyRespPub>();
    // SAFETY: `s < BUDDY_SLOTS` inside `R-- | NX` `BUDDY_RX_PUB`.
    let done_seq = unsafe { buddy_atomic_load_acquire(resp_base + BUDDY_RESP_DONE_SEQ_OFF) };
    let want_seq = bs.tx_slot_seq[s];
    if done_seq != want_seq {
        return;
    }
    // SAFETY: `resp_base` is mapped `R-- | NX` inside `BUDDY_RX_PUB`.
    let (
        resp_status,
        resp_resumed,
        resp_has_ov,
        resp_suite,
        resp_out_len,
        resp_t_buf_len,
        resp_t_total,
    ) = unsafe {
        let rp = resp_base as *const BuddyRespPub;
        (
            core::ptr::read_volatile(&raw const (*rp).status),
            core::ptr::read_volatile(&raw const (*rp).resumed),
            core::ptr::read_volatile(&raw const (*rp).has_origin_verify),
            core::ptr::read_volatile(&raw const (*rp).cipher_suite),
            core::ptr::read_volatile(&raw const (*rp).out_len),
            core::ptr::read_volatile(&raw const (*rp).transcript_buf_len),
            core::ptr::read_volatile(&raw const (*rp).transcript_total_bytes),
        )
    };
    let cidx = (bs.tx_slot_conn[s] as usize) & (TLS_POOL_SIZE - 1);
    let cur_gen = buddy_sync_conn_gen(bs, net, cidx);
    if bs.tx_slot_kind[s] == REQ_KIND_TLS13_HS as u8 {
        #[cfg(feature = "pod-vault")]
        let accept = bs.tx_slot_gen[s] == cur_gen && bs.conn_hs_pending[cidx] == s as u8;
        #[cfg(not(feature = "pod-vault"))]
        let accept = resp_status == BUDDY_STATUS_OK
            && resp_out_len >= 7
            && (resp_out_len as usize) <= TLS_HS_CAP
            && resp_t_buf_len < 64
            && bs.tx_slot_gen[s] == cur_gen
            && bs.conn_hs_pending[cidx] == s as u8;
        if accept {
            bs.tx_slot_out_len[s] = resp_out_len;
            bs.tx_slot_status[s] = resp_status;
            bs.tx_slot_resumed[s] = (resp_resumed & 1u8) | ((resp_has_ov & 1u8) << 1);
            bs.tx_slot_cipher_suite[s] = resp_suite;
            bs.tx_slot_t_buf_len[s] = resp_t_buf_len;
            bs.tx_slot_t_total_bytes[s] = resp_t_total;
            bs.tx_slot_state[s] = BUDDY_SLOT_READY;
        } else {
            let hs_slot = bs.tx_slot_hs_slot[s] as usize;
            if hs_slot < BUDDY_HS_SLOTS && bs.tx_hs_slot_owner[hs_slot] == s as u8 {
                bs.tx_hs_slot_owner[hs_slot] = BUDDY_NO_HINT;
            }
            if bs.conn_hs_pending[cidx] == s as u8 {
                bs.conn_hs_pending[cidx] = BUDDY_NO_HINT;
            }
            bs.tx_slot_state[s] = BUDDY_SLOT_FREE;
            buddy_release_free_seq(s, want_seq);
        }
        return;
    }
    #[cfg(feature = "pod-vault")]
    if bs.tx_slot_kind[s] == REQ_KIND_SEAL_NST as u8 {
        if bs.tx_slot_gen[s] == cur_gen && bs.conn_hs_pending[cidx] == s as u8 {
            bs.tx_slot_out_len[s] = resp_out_len;
            bs.tx_slot_status[s] = resp_status;
            bs.tx_slot_state[s] = BUDDY_SLOT_READY;
        } else {
            let hs_slot = bs.tx_slot_hs_slot[s] as usize;
            if hs_slot < BUDDY_HS_SLOTS && bs.tx_hs_slot_owner[hs_slot] == s as u8 {
                bs.tx_hs_slot_owner[hs_slot] = BUDDY_NO_HINT;
            }
            if bs.conn_hs_pending[cidx] == s as u8 {
                bs.conn_hs_pending[cidx] = BUDDY_NO_HINT;
            }
            bs.tx_slot_state[s] = BUDDY_SLOT_FREE;
            buddy_release_free_seq(s, want_seq);
        }
        return;
    }
    if resp_status == BUDDY_STATUS_OK
        && resp_out_len >= 23
        && (resp_out_len as usize) <= TLS_APP_RECORD_MAX_ENC
        && bs.tx_slot_gen[s] == cur_gen
        && bs.conn_next_hint[cidx] == s as u8
    {
        bs.tx_slot_out_len[s] = resp_out_len;
        bs.tx_slot_status[s] = resp_status;
        bs.tx_slot_state[s] = BUDDY_SLOT_READY;
    } else {
        if bs.conn_next_hint[cidx] == s as u8 {
            bs.conn_next_hint[cidx] = BUDDY_NO_HINT;
        }
        bs.tx_slot_state[s] = BUDDY_SLOT_FREE;
        buddy_release_free_seq(s, want_seq);
    }
}

/// Harvest reclaimed `SG-2` Virtio TX descriptors (`TxDmaPinned -> Free` + `Release free_seq`)
/// and completed buddy responses (`InFlightOnBuddy -> Ready` or discard stale/`Free`).
/// @ct_contract(name = "BuddyHarvestTx", m3, layer = L0, nic, dae(net), globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[inline(never)]
fn harvest_buddy_tx_completions(nic: &mut VirtioNet, net: &NetState) {
    if !buddy_slabs_active() {
        return;
    }
    let reclaimed = nic.drain_sg2_reclaimed();
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    if reclaimed != 0 {
        let mut s = 0usize;
        while s < BUDDY_SLOTS {
            if (reclaimed & (1u16 << (s as u32))) != 0
                && bs.tx_slot_state[s] == BUDDY_SLOT_DMA_PINNED
            {
                let seq = bs.tx_slot_seq[s];
                let cidx = (bs.tx_slot_conn[s] as usize) & (TLS_POOL_SIZE - 1);
                if bs.conn_next_hint[cidx] == s as u8 {
                    bs.conn_next_hint[cidx] = BUDDY_NO_HINT;
                }
                bs.tx_slot_state[s] = BUDDY_SLOT_FREE;
                buddy_release_free_seq(s, seq);
            }
            s += 1;
        }
    }
    let mut s = 0usize;
    while s < BUDDY_SLOTS {
        buddy_harvest_inflight_slot(bs, net, s);
        s += 1;
    }
}

#[inline(never)]
fn buddy_write_dispatch_slot(
    net: &NetState,
    conn_idx: usize,
    target_rec_idx: usize,
    cur_gen: u16,
    seq: u64,
    free_slot: usize,
) -> bool {
    if conn_idx >= TLS_POOL_SIZE || free_slot >= BUDDY_SLOTS {
        return false;
    }
    // Write public request metadata directly into `BUDDY_TX_PUB` (avoiding `align(64)` stack temp
    // and `and rsp, -64` dynamic stack realignment), then write pure-secret key/IV into
    // `BUDDY_TX_SEC`, and finally publish `req_seq` via `Release` store.
    // Index via `BUDDY_TX_PUB_VMA` + `BUDDY_PUB_OUT_REQS_OFF` + `free_slot * size_of::<BuddyReqPub>()`.
    let req_off = BUDDY_PUB_OUT_REQS_OFF + free_slot * size_of::<BuddyReqPub>();
    let key_off = BUDDY_SEC_AEAD_KEYS_OFF + free_slot * size_of::<BuddyAeadKeyIv>();
    let req_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(req_off) as usize;
    let key_base = (uws_mmu::BUDDY_TX_SEC_VMA as *mut u8).wrapping_add(key_off) as usize;
    // SAFETY: `free_slot < BUDDY_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB` and `BUDDY_TX_SEC`.
    let req_ok = unsafe {
        net.fill_buddy_app_req(
            conn_idx,
            target_rec_idx,
            cur_gen,
            seq,
            &mut *(req_base as *mut BuddyReqPub),
        )
    };
    if !req_ok {
        return false;
    }
    let key_ok =
        unsafe { net.copy_slot_s_ap_key_iv(conn_idx, &mut *(key_base as *mut BuddyAeadKeyIv)) };
    if !key_ok {
        return false;
    }
    // SAFETY: `free_slot < BUDDY_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB`.
    unsafe {
        buddy_atomic_store_release(req_base + BUDDY_REQ_SEQ_OFF, seq);
    }
    true
}

/// @ct_contract(name = "BuddyTryDispatch", m3, layer = L0, dae(net), range(conn_idx = 0..=127), globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE), ret = bool_u8_m3)
#[inline(never)]
fn try_dispatch_next_app_rec(net: &NetState, conn_idx: usize, target_rec_idx: usize) -> bool {
    if !buddy_slabs_active() || conn_idx >= TLS_POOL_SIZE {
        return false;
    }
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    let cur_gen = buddy_sync_conn_gen(bs, net, conn_idx);
    // Avoid duplicating an already queued/ready prefetch for `(conn_idx, cur_gen, target_rec_idx)`.
    let hint = bs.conn_next_hint[conn_idx];
    if (hint as usize) < BUDDY_SLOTS {
        let hs = hint as usize;
        if bs.tx_slot_conn[hs] == conn_idx as u16
            && bs.tx_slot_gen[hs] == cur_gen
            && bs.tx_slot_rec_idx[hs] == target_rec_idx as u32
            && (bs.tx_slot_state[hs] == BUDDY_SLOT_IN_FLIGHT
                || bs.tx_slot_state[hs] == BUDDY_SLOT_READY)
        {
            return false;
        }
    }
    let free_slot = buddy_find_free_slot(bs);
    if free_slot >= BUDDY_SLOTS {
        return false;
    }
    let seq = bs.next_req_seq;
    if !buddy_write_dispatch_slot(net, conn_idx, target_rec_idx, cur_gen, seq, free_slot) {
        return false;
    }
    bs.next_req_seq = seq.wrapping_add(1).max(1);
    bs.tx_slot_state[free_slot] = BUDDY_SLOT_IN_FLIGHT;
    bs.tx_slot_conn[free_slot] = conn_idx as u16;
    bs.tx_slot_gen[free_slot] = cur_gen;
    bs.tx_slot_rec_idx[free_slot] = target_rec_idx as u32;
    bs.tx_slot_seq[free_slot] = seq;
    bs.tx_slot_out_len[free_slot] = 0;
    bs.tx_slot_status[free_slot] = 0;
    bs.tx_slot_kind[free_slot] = REQ_KIND_SEAL_APP_RECORD as u8;
    bs.conn_next_hint[conn_idx] = free_slot as u8;
    true
}

/// Find a free requester-side buddy slot `s in 0..BUDDY_SLOTS`.
/// Every transition back to `BUDDY_SLOT_FREE` occurs only after `done_seq == seq`
/// was harvested, any CPU copy or `SG-2` Virtio DMA read of `BUDDY_RX_CT.ct_slots[s]`
/// completed, and `buddy_release_free_seq(s, seq)` published `in_acks[s].free_seq`
/// to the worker core.
#[inline(never)]
fn buddy_find_free_slot(bs: &BuddyRuntimeState) -> usize {
    let mut s = 0usize;
    while s < BUDDY_SLOTS {
        if bs.tx_slot_state[s] == BUDDY_SLOT_FREE {
            return s;
        }
        s += 1;
    }
    BUDDY_SLOTS
}

/// Requester-side idle-buddy TLS 1.3 handshake offload:
/// - Skips duplicate packets for a connection with a pending buddy handshake (`ret = 2`).
/// - When `has_buddy` AND (`peer_idle_hint == 1` OR local bulk flows active) AND free
///   `(hs_slot, buddy_slot)` exist AND the inbound `ClientHello` record fits `<= 2048 B`,
///   copies the wire record into `BUDDY_TX_PUB.hs_client_hello_wire[hs_slot]`, publishes
///   `REQ_KIND_TLS13_HS` via `Release req_seq`, and emits the TCP ACK (`ret = 1`).
/// - Otherwise returns `0` so the caller falls back seamlessly to local `handle_frame_https`.
/// @ct_contract(name = "BuddyTryOffloadHs", m3, layer = L1, nic, len(rx = 0..=2048), dae(net), globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE), ret = u64_m3)
#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn buddy_try_offload_rx_ch(nic: &mut VirtioNet, rx: &[u8], net: &mut NetState) -> u64 {
    if !buddy_slabs_active() || rx.len() < 54 || rx.len() > uws_net::VIRTIO_BUF_CAPACITY {
        return 0;
    }
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    if let Some((cidx, tcp_flags)) = net.peek_tls_frame_conn_slot(rx) {
        let cidx = cidx & (TLS_POOL_SIZE - 1);
        if bs.conn_hs_pending[cidx] != BUDDY_NO_HINT {
            if (tcp_flags & (uws_net::TCP_RST | uws_net::TCP_FIN)) != 0 {
                // Allow reset/fin through; stale buddy reply will be discarded via `conn_gen`.
                bs.conn_hs_pending[cidx] = BUDDY_NO_HINT;
                return 0;
            }
            return 2;
        }
    }
    if buddy_read_peer_idle_hint() == 0 && net.count_tx_pending_conns() == 0 {
        return 0;
    }
    let mut hs_slot = BUDDY_HS_SLOTS;
    let mut hi = 0usize;
    while hi < BUDDY_HS_SLOTS {
        if bs.tx_hs_slot_owner[hi] == BUDDY_NO_HINT {
            hs_slot = hi;
            break;
        }
        hi += 1;
    }
    if hs_slot >= BUDDY_HS_SLOTS {
        return 0;
    }
    let free_slot = buddy_find_free_slot(bs);
    if free_slot >= BUDDY_SLOTS {
        return 0;
    }
    if !nic.ensure_free_tx_slots(MIN_TX_SLOTS_FOR_OP) {
        return 0;
    }
    let Some(tx_slot) = nic.acquire_tx_slot() else {
        return 0;
    };
    let ch_off = BUDDY_PUB_HS_CH_WIRE_OFF + hs_slot * BUDDY_CH_WIRE_CAP;
    let ch_dst_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(ch_off) as usize;
    // SAFETY: `hs_slot < BUDDY_HS_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB`; `tx_slot` is free.
    let staged = unsafe {
        let ch_dst = &mut *(ch_dst_base as *mut [u8; BUDDY_CH_WIRE_CAP]);
        let tx_slice = &mut nic.tx_slot_payload_mut(tx_slot)[..uws_net::MIN_TX_BUF_LEN];
        net.try_stage_buddy_ch_from_rx(rx, ch_dst, tx_slice)
    };
    let Some((conn_idx, ch_rec_len, ack_opt)) = staged else {
        return 0;
    };
    if let Some(an) = ack_opt
        && an <= uws_net::VIRTIO_TX_BUF_CAPACITY
    {
        let meta = net.last_tx_meta;
        nic.commit_tx_slot(tx_slot, an, meta);
    }
    let conn_idx = conn_idx & (TLS_POOL_SIZE - 1);
    let cur_gen = buddy_sync_conn_gen(bs, net, conn_idx);
    let seq = bs.next_req_seq;
    let req_off =
        core::hint::black_box(BUDDY_PUB_OUT_REQS_OFF + free_slot * size_of::<BuddyReqPub>());
    if req_off > BUDDY_PUB_OUT_REQS_OFF + (BUDDY_SLOTS - 1) * size_of::<BuddyReqPub>() {
        return 0;
    }
    let req_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(req_off) as usize;
    let now_unix = (net.syn_cookie_epoch as u64) << 6;
    // SAFETY: `free_slot < BUDDY_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB`.
    unsafe {
        let rp = req_base as *mut BuddyReqPub;
        core::ptr::write_volatile(&raw mut (*rp).req_kind, REQ_KIND_TLS13_HS);
        core::ptr::write_volatile(&raw mut (*rp).cipher_suite, 0);
        core::ptr::write_volatile(&raw mut (*rp).hs_slot, hs_slot as u8);
        core::ptr::write_volatile(&raw mut (*rp).max_pt, 0);
        core::ptr::write_volatile(&raw mut (*rp).pt_off, 0);
        core::ptr::write_volatile(&raw mut (*rp).record_seq, 0);
        core::ptr::write_volatile(&raw mut (*rp).now_unix, now_unix);
        core::ptr::write_volatile(&raw mut (*rp).conn_slot, conn_idx as u16);
        core::ptr::write_volatile(&raw mut (*rp).conn_gen, cur_gen);
        core::ptr::write_volatile(&raw mut (*rp).ch_len, ch_rec_len as u16);
        buddy_atomic_store_release(req_base + BUDDY_REQ_SEQ_OFF, seq);
    }
    bs.next_req_seq = seq.wrapping_add(1).max(1);
    bs.tx_slot_state[free_slot] = BUDDY_SLOT_IN_FLIGHT;
    bs.tx_slot_kind[free_slot] = REQ_KIND_TLS13_HS as u8;
    bs.tx_slot_conn[free_slot] = conn_idx as u16;
    bs.tx_slot_gen[free_slot] = cur_gen;
    bs.tx_slot_hs_slot[free_slot] = hs_slot as u8;
    bs.tx_slot_ch_len[free_slot] = ch_rec_len as u16;
    bs.tx_slot_seq[free_slot] = seq;
    bs.tx_slot_out_len[free_slot] = 0;
    bs.tx_slot_status[free_slot] = 0;
    bs.tx_hs_slot_owner[hs_slot] = free_slot as u8;
    bs.conn_hs_pending[conn_idx] = free_slot as u8;
    1
}

/// @ct_contract(name = "BuddyInstallHsSlot", m3, layer = L0, range(s = 0..=15), dae(net), globals(LIVE_NET, LIVE_TLS_CFG, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn buddy_install_hs_slot(s: usize, net: &mut NetState) {
    let s = core::hint::black_box(s);
    if s >= BUDDY_SLOTS {
        return;
    }
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    if bs.tx_slot_state[s] != BUDDY_SLOT_READY || bs.tx_slot_kind[s] != REQ_KIND_TLS13_HS as u8 {
        return;
    }
    let cidx = (bs.tx_slot_conn[s] as usize) & (TLS_POOL_SIZE - 1);
    let hs_slot = core::hint::black_box(bs.tx_slot_hs_slot[s] as usize);
    let ch_len = bs.tx_slot_ch_len[s] as usize;
    let out_len = core::hint::black_box(bs.tx_slot_out_len[s] as usize);
    let seq = bs.tx_slot_seq[s];
    let cur_gen = buddy_sync_conn_gen(bs, net, cidx);
    if hs_slot < BUDDY_HS_SLOTS
        && out_len >= 7
        && out_len <= TLS_HS_CAP
        && bs.tx_slot_gen[s] == cur_gen
        && bs.conn_hs_pending[cidx] == s as u8
    {
        let ct_base = uws_mmu::BUDDY_RX_CT_VMA + s * BUDDY_CT_SLOT_BYTES;
        let sec_base = uws_mmu::BUDDY_RX_SEC_VMA
            + BUDDY_SEC_HS_SECRETS_OFF
            + hs_slot * size_of::<BuddyHsSecrets>();
        // SAFETY: `s < BUDDY_SLOTS`, `out_len <= TLS_HS_CAP < BUDDY_CT_SLOT_BYTES`,
        // `hs_slot < BUDDY_HS_SLOTS` inside `R-- | NX` `BUDDY_RX_{CT,SEC}`, and
        // `LIVE_TLS_CFG` is initialized before `serve_loop`.
        let installed = unsafe {
            let tls_cfg = (*addr_of_mut!(LIVE_TLS_CFG)).assume_init_ref();
            let flight_slice = core::slice::from_raw_parts(ct_base as *const u8, out_len);
            let sec_ref = &*(sec_base as *const BuddyHsSecrets);
            net.install_buddy_hs_result(
                cidx,
                tls_cfg,
                ch_len,
                out_len,
                flight_slice,
                bs.tx_slot_cipher_suite[s],
                bs.tx_slot_t_buf_len[s] as usize,
                bs.tx_slot_t_total_bytes[s],
                (bs.tx_slot_resumed[s] & 1u8) != 0,
                sec_ref,
            )
        };
        if installed {
            let (_, new_tx_sent, new_seq_base) = net.slot_conn_snapshot(cidx);
            bs.conn_last_tx_sent[cidx] = new_tx_sent;
            bs.conn_last_seq_base[cidx] = new_seq_base;
        }
    }
    if hs_slot < BUDDY_HS_SLOTS && bs.tx_hs_slot_owner[hs_slot] == s as u8 {
        bs.tx_hs_slot_owner[hs_slot] = BUDDY_NO_HINT;
    }
    if bs.conn_hs_pending[cidx] == s as u8 {
        bs.conn_hs_pending[cidx] = BUDDY_NO_HINT;
    }
    bs.tx_slot_kind[s] = REQ_KIND_SEAL_APP_RECORD as u8;
    bs.tx_slot_state[s] = BUDDY_SLOT_FREE;
    buddy_release_free_seq(s, seq);
}

/// Install any completed idle-buddy TLS 1.3 handshake slots into `LIVE_NET.tls`, validating
/// `conn_gen`, copying public flight bytes from `BUDDY_RX_CT` and pure secret session keys from
/// `BUDDY_RX_SEC`, and releasing both `hs_slot` and `free_seq`.
/// @ct_contract(name = "BuddyInstallHs", m3, layer = L1, nic, dae(net), globals(LIVE_NET, LIVE_TLS_CFG, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn buddy_install_ready_hs(nic: &mut VirtioNet, net: &mut NetState) {
    if !buddy_slabs_active() {
        return;
    }
    harvest_buddy_tx_completions(nic, net);
    let mut s = 0usize;
    while s < BUDDY_SLOTS {
        buddy_install_hs_slot(s, net);
        s += 1;
    }
}

#[inline(never)]
fn copy_hdr_bytes_volatile(dst: &mut [u8], src: &[u8; 128], hdr_n: usize) {
    let lim = hdr_n.min(128).min(dst.len());
    let dst_base = dst.as_mut_ptr();
    let dst_len = dst.len();
    let mut h = 0usize;
    while h < lim {
        let idx = core::hint::black_box(h);
        if idx >= 128 || idx >= dst_len {
            break;
        }
        let b = core::hint::black_box(src[idx]);
        // SAFETY: `idx < dst_len` and `idx < 128`.
        unsafe { core::ptr::write_volatile(dst_base.add(idx), b) };
        h += 1;
    }
}

/// @ct_contract(name = "BuddyEmitSg2", m3, layer = L0, nic, dae(net), range(conn_idx = 0..=127, ready_slot = 0..=15), globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE), ret = bool_u8_m3)
#[inline(never)]
fn emit_striped_sg2(
    nic: &mut VirtioNet,
    net: &mut NetState,
    conn_idx: usize,
    ready_slot: usize,
) -> bool {
    if conn_idx >= TLS_POOL_SIZE || ready_slot >= BUDDY_SLOTS {
        return false;
    }
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    let rec_idx = bs.tx_slot_rec_idx[ready_slot] as usize;
    let rec_n = bs.tx_slot_out_len[ready_slot] as usize;
    let hw_offloads = nic.tx_offload_flags();
    let mut tx_meta = TxMeta::plain();
    let mut hdr_local = [0u8; 128];
    let hdr_n_opt = net.commit_presealed_app_record_hdr(
        conn_idx,
        rec_idx,
        rec_n,
        hw_offloads,
        &mut hdr_local,
        &mut tx_meta,
    );
    let Some(net_hdr_len) = hdr_n_opt else {
        return false;
    };
    if net_hdr_len > 128 {
        return false;
    }
    // SAFETY: `ready_slot < BUDDY_SLOTS` is `Ready` (not `TxDmaPinned`).
    unsafe {
        let hdr_slice = nic.sg2_hdr_payload_mut(ready_slot);
        copy_hdr_bytes_volatile(hdr_slice, &hdr_local, net_hdr_len);
    }
    if !nic.submit_tx_sg2(ready_slot, net_hdr_len, rec_n, tx_meta, hw_offloads) {
        return false;
    }
    bs.tx_slot_state[ready_slot] = BUDDY_SLOT_DMA_PINNED;
    if bs.conn_next_hint[conn_idx] == ready_slot as u8 {
        bs.conn_next_hint[conn_idx] = BUDDY_NO_HINT;
    }
    let (_, new_tx_sent, new_seq_base) = net.slot_conn_snapshot(conn_idx);
    bs.conn_last_tx_sent[conn_idx] = new_tx_sent;
    bs.conn_last_seq_base[conn_idx] = new_seq_base;
    true
}

#[inline(never)]
fn buddy_free_and_release_slot(conn_idx: usize, ready_slot: usize) {
    if conn_idx >= TLS_POOL_SIZE || ready_slot >= BUDDY_SLOTS {
        return;
    }
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    let seq = bs.tx_slot_seq[ready_slot];
    bs.tx_slot_state[ready_slot] = BUDDY_SLOT_FREE;
    if bs.conn_next_hint[conn_idx] == ready_slot as u8 {
        bs.conn_next_hint[conn_idx] = BUDDY_NO_HINT;
    }
    buddy_release_free_seq(ready_slot, seq);
}

/// @ct_contract(name = "BuddyEmitSw", m3, layer = L0, nic, dae(net), range(conn_idx = 0..=127, ready_slot = 0..=15), globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE), ret = bool_u8_m3)
#[inline(never)]
fn emit_striped_sw_fallback(
    nic: &mut VirtioNet,
    net: &mut NetState,
    conn_idx: usize,
    ready_slot: usize,
) -> bool {
    if conn_idx >= TLS_POOL_SIZE || ready_slot >= BUDDY_SLOTS {
        return false;
    }
    let Some(meta_info) = net.peek_app_tx_meta(conn_idx) else {
        return false;
    };
    let is_ipv6 = meta_info.is_ipv6;
    let hw_offloads = nic.tx_offload_flags();
    let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
    let hw_tso = hw_csum
        && if is_ipv6 {
            (hw_offloads & TX_OFFLOAD_TSO6) != 0
        } else {
            (hw_offloads & TX_OFFLOAD_TSO4) != 0
        };
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    let rec_idx = bs.tx_slot_rec_idx[ready_slot] as usize;
    let rec_n = bs.tx_slot_out_len[ready_slot] as usize;
    if !nic.ensure_free_tx_slots(MIN_TX_SLOTS_FOR_OP) {
        return false;
    }
    let mut tx_meta = TxMeta::plain();
    // Write header into `bs.pub_hdr_scratch` (per-core public `.bss`, 0 secret bytes) so
    // `commit_presealed_app_record_copy` gets a `Const(128)` `BufferRw(PubUnknown)` region and
    // `stage_buddy_ct_to_tx_slot` does not see an IPv4/IPv6-merged `StackFrame` slot widened to
    // `Secret`.
    let hdr_info = net.commit_presealed_app_record_copy(
        conn_idx,
        rec_idx,
        rec_n.min(TLS_APP_RECORD_MAX_ENC),
        &mut bs.pub_hdr_scratch,
        uws_net::MAX_TX_FRAME_LEN,
        &mut tx_meta,
    );
    let mut committed = false;
    if let Some((hdr_n, in_rec, send_len)) = hdr_info
        && hdr_n <= 128
        && hdr_n + send_len <= uws_net::MAX_TX_FRAME_LEN
        && in_rec + send_len <= TLS_APP_RECORD_MAX_ENC
        && let Some(tx_slot) = nic.acquire_tx_slot()
    {
        // SAFETY: `ready_slot < BUDDY_SLOTS` is `Ready`; `tx_slot` is free from `acquire_tx_slot()`.
        let tcp_off = if is_ipv6 { 54usize } else { 34usize };
        let (ok_h, acc_h) =
            unsafe { nic.stage_buddy_hdr_to_tx_slot(tx_slot, &bs.pub_hdr_scratch, hdr_n, tcp_off) };
        let ok = if ok_h {
            let (ok_c, acc_c) = unsafe {
                nic.stage_buddy_ct_bytes_to_tx_slot(
                    tx_slot, hdr_n, ready_slot, in_rec, send_len, tcp_off, acc_h,
                )
            };
            if ok_c {
                unsafe {
                    nic.finalize_buddy_tx_slot_csum(
                        tx_slot,
                        &bs.pub_hdr_scratch,
                        hdr_n + send_len,
                        is_ipv6,
                        hw_csum,
                        hw_tso,
                        acc_c,
                        &mut tx_meta,
                    );
                }
                true
            } else {
                false
            }
        } else {
            false
        };
        if ok {
            let frame_len = hdr_n + send_len;
            nic.commit_tx_slot(tx_slot, frame_len, tx_meta);
            committed = true;
        }
    }
    buddy_free_and_release_slot(conn_idx, ready_slot);
    if committed {
        let (_, new_tx_sent, new_seq_base) = net.slot_conn_snapshot(conn_idx);
        bs.conn_last_tx_sent[conn_idx] = new_tx_sent;
        bs.conn_last_seq_base[conn_idx] = new_seq_base;
        return true;
    }
    false
}

#[inline(never)]
fn buddy_peek_next_tx_slot(net: &NetState) -> Option<usize> {
    net.peek_next_tx_slot()
}

/// Pipelined `c=1` `2×` record striping helper:
/// - Harvests completed buddy slots and reclaimed `SG-2` descriptors.
/// - If the next TX-ready connection already has `rec_idx` pre-sealed in a buddy slot,
///   dispatches `rec_idx + 1` first, then emits `rec_idx` via zero-copy `SG-2` (or SW-GSO fallback).
/// - Otherwise, if the connection has `>= 2` records remaining (`in_rec == 0`), dispatches
///   `rec_idx + 1` to buddy *before* returning `false` so local `poll_tcp_tx` seals `rec_idx` in parallel!
/// @ct_contract(name = "BuddyEmitStriped", m3, layer = L1, nic, dae(net), globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE), ret = bool_u8_m3)
#[inline(never)]
fn try_emit_striped_app_record(nic: &mut VirtioNet, net: &mut NetState) -> bool {
    if !buddy_slabs_active() {
        return false;
    }
    harvest_buddy_tx_completions(nic, net);
    let Some(conn_idx) = buddy_peek_next_tx_slot(net) else {
        return false;
    };
    let conn_idx = core::hint::black_box(conn_idx);
    if conn_idx >= TLS_POOL_SIZE {
        return false;
    }
    let Some(meta_info) = net.peek_app_tx_meta(conn_idx) else {
        return false;
    };
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    let cur_gen = buddy_sync_conn_gen(bs, net, conn_idx);
    let mut ready_slot = BUDDY_SLOTS;
    let hint = bs.conn_next_hint[conn_idx];
    if (hint as usize) < BUDDY_SLOTS {
        let hs = hint as usize;
        if bs.tx_slot_state[hs] == BUDDY_SLOT_READY
            && bs.tx_slot_kind[hs] == REQ_KIND_SEAL_APP_RECORD as u8
        {
            if bs.tx_slot_conn[hs] == conn_idx as u16
                && bs.tx_slot_gen[hs] == cur_gen
                && bs.tx_slot_rec_idx[hs] == meta_info.rec_idx as u32
            {
                ready_slot = hs;
            } else if bs.tx_slot_conn[hs] != conn_idx as u16
                || bs.tx_slot_gen[hs] != cur_gen
                || bs.tx_slot_rec_idx[hs] < meta_info.rec_idx as u32
            {
                let seq = bs.tx_slot_seq[hs];
                bs.tx_slot_state[hs] = BUDDY_SLOT_FREE;
                bs.conn_next_hint[conn_idx] = BUDDY_NO_HINT;
                buddy_release_free_seq(hs, seq);
            }
        }
    }
    let is_ready = ready_slot < BUDDY_SLOTS;
    if meta_info.has_next_rec && (is_ready || meta_info.in_rec == 0) {
        let _ = try_dispatch_next_app_rec(net, conn_idx, meta_info.rec_idx + 1);
    }
    if !is_ready {
        return false;
    }
    let rec_n = bs.tx_slot_out_len[ready_slot] as usize;
    let hw_offloads = nic.tx_offload_flags();
    let hw_csum = (hw_offloads & TX_OFFLOAD_CSUM) != 0;
    let hw_tso = hw_csum
        && if meta_info.is_ipv6 {
            (hw_offloads & TX_OFFLOAD_TSO6) != 0
        } else {
            (hw_offloads & TX_OFFLOAD_TSO4) != 0
        };
    let can_sg2 = nic.sg_tx_enabled()
        && meta_info.in_rec == 0
        && rec_n >= 23
        && rec_n <= TLS_APP_RECORD_MAX_ENC
        && rec_n <= meta_info.max_send
        && hw_csum
        && (rec_n <= meta_info.eff_mss || hw_tso);
    if can_sg2 && emit_striped_sg2(nic, net, conn_idx, ready_slot) {
        return true;
    }
    let ok = emit_striped_sw_fallback(nic, net, conn_idx, ready_slot);
    // Prevent tail-call `jmp emit_striped_sw_fallback` so M2/M3 compositional boundary
    // resolution sees `call` and matches the `BuddyEmitSw` contract.
    // SAFETY: empty `asm!` emits zero instructions and has no side effects.
    unsafe {
        core::arch::asm!(
            "/* keep-call-frame */",
            options(nomem, nostack, preserves_flags)
        )
    };
    ok
}

/// Low-latency buddy helper loop for `P == 1` idle APs (no hardware MQ pair).
#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn poll_idle_ap_buddy(content: &Content<'static>, mac_packed: u64) -> u64 {
    if !buddy_slabs_active() {
        return 0;
    }
    let mut worked = 0usize;
    let mut spin = 0usize;
    while spin < 2048 {
        let n = poll_buddy_inbound_reqs(content, mac_packed);
        if n > 0 {
            worked += n;
            break;
        }
        arch::pause();
        spin += 1;
    }
    buddy_publish_tx_load(0, if worked == 0 { 1 } else { 0 });
    (worked > 0) as u64
}

#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn publish_core0_ctrl(net: &NetState, tls_cfg: &TlsServerConfig, now_unix: u64, ticks: u64) {
    if !CORE0_CTRL_ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    // SAFETY: `CORE0_CTRL_ACTIVE` is true only after Core 0 mapped `CORE0_CTRL_WRITE_BASE`
    // (`0x1_6000_6000`) `RW- | NX`. Plain x86-TSO `Release` stores use `mov` (no `LOCK`).
    unsafe {
        let page = &*(uws_mmu::CORE0_CTRL_WRITE_BASE as *const crate::acpi::Core0CtrlPage);
        let base = uws_mmu::CORE0_CTRL_WRITE_BASE as *mut crate::acpi::Core0CtrlPage;
        let seq = page.seq.load(Ordering::Relaxed);
        page.seq.store(seq.wrapping_add(1), Ordering::Release);
        compiler_fence(Ordering::Release);
        core::ptr::write_volatile(&raw mut (*base).unix_secs, now_unix);
        core::ptr::write_volatile(&raw mut (*base).uptime_ms, ticks);
        core::ptr::write_volatile(&raw mut (*base).stek_epoch, tls_cfg.vault.stek_epoch());
        core::ptr::write_volatile(&raw mut (*base).syn_cookie_epoch, net.syn_cookie_epoch);
        core::ptr::write_volatile(&raw mut (*base).ip, net.ip);
        core::ptr::write_volatile(&raw mut (*base).subnet_mask, net.subnet_mask);
        core::ptr::write_volatile(&raw mut (*base).router, net.router);
        core::ptr::write_volatile(&raw mut (*base).router_mac, net.router_mac);
        core::ptr::write_volatile(
            &raw mut (*base).router_mac_known,
            net.router_mac_known as u8,
        );
        core::ptr::write_volatile(&raw mut (*base).phase, net.phase);
        core::ptr::write_volatile(&raw mut (*base).ipv6_addr, net.ipv6.addr);
        core::ptr::write_volatile(&raw mut (*base).ipv6_router_ll, net.ipv6.router_ll);
        core::ptr::write_volatile(&raw mut (*base).ipv6_router_mac, net.ipv6.router_mac);
        core::ptr::write_volatile(&raw mut (*base).ipv6_prefix_len, net.ipv6.prefix_len);
        let v6_flags = (net.ipv6.addr_valid as u8) | ((net.ipv6.router_known as u8) << 1);
        core::ptr::write_volatile(&raw mut (*base).ipv6_flags, v6_flags);
        core::ptr::write_volatile(&raw mut (*base).ipv6_phase, net.ipv6.phase);
        compiler_fence(Ordering::Release);
        page.seq.store(seq.wrapping_add(2), Ordering::Release);
    }
}

#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn poll_core0_ctrl_ap(net: &mut NetState, tls_cfg: &mut TlsServerConfig) {
    if !CORE0_CTRL_ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    // SAFETY: `CORE0_CTRL_ACTIVE` is true only after `CORE0_CTRL_READ_BASE` (`0x1_6000_5000`)
    // is mapped `R-- | NX`. Bounded 4-attempt wait-free seqlock reader (no `LOCK`, no `SeqCst`).
    unsafe {
        let page = &*(uws_mmu::CORE0_CTRL_READ_BASE as *const crate::acpi::Core0CtrlPage);
        let base = uws_mmu::CORE0_CTRL_READ_BASE as *const crate::acpi::Core0CtrlPage;
        for _ in 0..4 {
            let s1 = page.seq.load(Ordering::Acquire);
            if (s1 & 1) != 0 {
                arch::pause();
                continue;
            }
            compiler_fence(Ordering::Acquire);
            let stek_epoch = core::ptr::read_volatile(&raw const (*base).stek_epoch);
            let syn_cookie_epoch = core::ptr::read_volatile(&raw const (*base).syn_cookie_epoch);
            let ip = core::ptr::read_volatile(&raw const (*base).ip);
            let subnet_mask = core::ptr::read_volatile(&raw const (*base).subnet_mask);
            let router = core::ptr::read_volatile(&raw const (*base).router);
            let router_mac = core::ptr::read_volatile(&raw const (*base).router_mac);
            let router_mac_known =
                core::ptr::read_volatile(&raw const (*base).router_mac_known) != 0;
            let phase = core::ptr::read_volatile(&raw const (*base).phase);
            let ipv6_addr = core::ptr::read_volatile(&raw const (*base).ipv6_addr);
            let ipv6_router_ll = core::ptr::read_volatile(&raw const (*base).ipv6_router_ll);
            let ipv6_router_mac = core::ptr::read_volatile(&raw const (*base).ipv6_router_mac);
            let ipv6_prefix_len = core::ptr::read_volatile(&raw const (*base).ipv6_prefix_len);
            let ipv6_flags = core::ptr::read_volatile(&raw const (*base).ipv6_flags);
            let ipv6_phase = core::ptr::read_volatile(&raw const (*base).ipv6_phase);
            compiler_fence(Ordering::Acquire);
            let s2 = page.seq.load(Ordering::Acquire);
            if s1 == s2 && s1 != 0 {
                net.apply_ctrl_snapshot(
                    syn_cookie_epoch,
                    ip,
                    subnet_mask,
                    router,
                    router_mac,
                    router_mac_known,
                    phase,
                    ipv6_addr,
                    ipv6_router_ll,
                    ipv6_router_mac,
                    ipv6_prefix_len,
                    ipv6_flags,
                    ipv6_phase,
                );
                if stek_epoch != tls_cfg.vault.stek_epoch() {
                    tls_cfg.sync_epoch_stek(stek_epoch);
                }
                break;
            }
        }
    }
}

#[inline(never)]
fn drbg_reseed_from_hw(mac: &[u8; 6]) {
    let seq = EPHEMERAL_RNG_COUNTER.fetch_add(1, Ordering::Relaxed);
    let mut hw = arch::hardware_entropy_32(b"uws-drbg", mac, seq);
    // SAFETY: single-threaded unikernel with IF == 0 outside `idle_wait`.
    unsafe { (*addr_of_mut!(LIVE_DRBG)).reseed(&hw) };
    arch::zeroize_bytes(&mut hw);
}

#[inline(never)]
pub(crate) fn drbg_secret_32(tag: &[u8; 8], mac: &[u8; 6]) -> [u8; 32] {
    let mut out = [0u8; 32];
    // SAFETY: single-threaded unikernel with IF == 0 outside `idle_wait`.
    let seeded = unsafe { (*addr_of_mut!(LIVE_DRBG)).is_seeded() };
    if !seeded {
        drbg_reseed_from_hw(mac);
    }
    let needs_reseed = unsafe { (*addr_of_mut!(LIVE_DRBG)).draw_32(tag, &mut out) };
    if needs_reseed {
        drbg_reseed_from_hw(mac);
    }
    out
}

#[inline(never)]
pub(crate) fn drbg_public_32(tag: &[u8; 8], mac: &[u8; 6]) -> [u8; 32] {
    let raw = drbg_secret_32(tag, mac);
    arch::ct_release_slice(&raw);
    // Prevent tail-call `jmp ct_release_slice` so M3 RP-8 barrier resolution sees `call`.
    // SAFETY: empty `asm!` emits zero instructions and has no side effects.
    unsafe {
        core::arch::asm!(
            "/* keep-call-frame */",
            options(nomem, nostack, preserves_flags)
        )
    };
    raw
}

#[inline(never)]
pub(crate) fn rotate_tls_ephemeral_if_needed(
    mac: &[u8; 6],
    net: &NetState,
    tls_cfg: &mut TlsServerConfig,
) {
    let cur = net.tls_handshakes_started;
    if cur != LAST_TLS_HANDSHAKES_STARTED.load(Ordering::Relaxed) {
        LAST_TLS_HANDSHAKES_STARTED.store(cur, Ordering::Relaxed);
        let mut x25519_priv = drbg_secret_32(b"uws-x255", mac);
        tls_cfg.set_x25519_priv_and_cache_pub(uws_tls::Secret::new(x25519_priv));
        uws_tls::aead::zeroize_32(&mut x25519_priv);
        let mut server_random = drbg_public_32(b"uws-srnd", mac);
        tls_cfg.server_random = server_random;
        uws_tls::aead::zeroize_32(&mut server_random);
        let mut mlkem_encaps_m = drbg_secret_32(b"uws-mlkm", mac);
        tls_cfg.set_mlkem_encaps_m(mlkem_encaps_m);
        uws_tls::aead::zeroize_32(&mut mlkem_encaps_m);
    }
}

/// Scrub all live server cryptographic secrets in `.bss` (including all `0..TLS_POOL_SIZE`
/// TLS 1.3 connection slots and `LIVE_DRBG`) before resetting/halting on fault/panic.
#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
pub fn scrub_live_secrets() {
    // SAFETY: called from diverging (`-> !`) panic/exception paths (or post-self-test cleanup)
    // with interrupts disabled; raw-pointer `write_volatile` byte loops avoid creating aliasing
    // `&mut` references to `LIVE_NET`, `LIVE_TLS_CFG`, or `LIVE_DRBG` if an exception interrupted
    // live borrows, and scrub each M2/M3 static region within its own bounds.
    unsafe {
        let isn_ptr = addr_of_mut!(LIVE_NET.inner.isn_secret).cast::<u8>();
        let mut k = 0usize;
        while k < 32 {
            core::ptr::write_volatile(isn_ptr.add(k), 0);
            k += 1;
        }
        let tls_ptr = addr_of_mut!(LIVE_NET.inner.tls).cast::<u8>();
        let mut i = 0usize;
        while i < size_of::<[uws_net::TlsTcpConn; uws_net::TLS_POOL_SIZE]>() {
            core::ptr::write_volatile(tls_ptr.add(i), 0);
            i += 1;
        }
        let cfg_ptr = addr_of_mut!(LIVE_TLS_CFG).cast::<u8>();
        let mut j = 0usize;
        while j < size_of::<TlsServerConfig>() {
            core::ptr::write_volatile(cfg_ptr.add(j), 0);
            j += 1;
        }
        let drbg_ptr = addr_of_mut!(LIVE_DRBG).cast::<u8>();
        let mut d = 0usize;
        while d < size_of::<uws_tls::drbg::FastKeyErasureDrbg>() {
            core::ptr::write_volatile(drbg_ptr.add(d), 0);
            d += 1;
        }
    }
    if BUDDY_SLABS_ACTIVE.load(Ordering::Relaxed) {
        scrub_buddy_tx_sec();
    }
    compiler_fence(Ordering::SeqCst);
}

/// Frontend Core `2p` secret scrub (`LIVE_NET.isn_secret` + `LIVE_NET.tls` + `LIVE_DRBG` +
/// `BUDDY_TX_SEC`), touching ZERO bytes of unmapped `LIVE_TLS_CFG + 0x2000`.
#[cfg(feature = "pod-vault")]
#[inline(never)]
pub(crate) fn scrub_frontend_secrets() {
    // SAFETY: called from diverging panic/exception/NMI paths with interrupts disabled;
    // touches ONLY memory mapped on Frontend Core `2p` (`LIVE_TLS_CFG` is never touched).
    unsafe {
        let isn_ptr = addr_of_mut!(LIVE_NET.inner.isn_secret).cast::<u8>();
        let mut k = 0usize;
        while k < 32 {
            core::ptr::write_volatile(isn_ptr.add(k), 0);
            k += 1;
        }
        let tls_ptr = addr_of_mut!(LIVE_NET.inner.tls).cast::<u8>();
        let mut i = 0usize;
        while i < size_of::<[uws_net::TlsTcpConn; uws_net::TLS_POOL_SIZE]>() {
            core::ptr::write_volatile(tls_ptr.add(i), 0);
            i += 1;
        }
        let drbg_ptr = addr_of_mut!(LIVE_DRBG).cast::<u8>();
        let mut d = 0usize;
        while d < size_of::<uws_tls::drbg::FastKeyErasureDrbg>() {
            core::ptr::write_volatile(drbg_ptr.add(d), 0);
            d += 1;
        }
    }
    if BUDDY_SLABS_ACTIVE.load(Ordering::Relaxed) {
        scrub_buddy_tx_sec();
    }
    compiler_fence(Ordering::SeqCst);
}

/// Vault Core `2p + 1` secret scrub (`LIVE_TLS_CFG` + `LIVE_DRBG` + `BUDDY_TX_SEC`),
/// touching ZERO bytes of unmapped `LIVE_NET`.
#[cfg(feature = "pod-vault")]
#[inline(never)]
pub(crate) fn scrub_vault_secrets() {
    // SAFETY: called from diverging panic/exception/NMI paths with interrupts disabled;
    // touches ONLY memory mapped on Vault Core `2p + 1` (`LIVE_NET` is never touched).
    unsafe {
        let cfg_ptr = addr_of_mut!(LIVE_TLS_CFG).cast::<u8>();
        let mut j = 0usize;
        while j < size_of::<TlsServerConfig>() {
            core::ptr::write_volatile(cfg_ptr.add(j), 0);
            j += 1;
        }
        let drbg_ptr = addr_of_mut!(LIVE_DRBG).cast::<u8>();
        let mut d = 0usize;
        while d < size_of::<uws_tls::drbg::FastKeyErasureDrbg>() {
            core::ptr::write_volatile(drbg_ptr.add(d), 0);
            d += 1;
        }
    }
    if BUDDY_SLABS_ACTIVE.load(Ordering::Relaxed) {
        scrub_buddy_tx_sec();
    }
    compiler_fence(Ordering::SeqCst);
}

/// Role-dispatched secret scrub under `--features pod-vault`:
/// - `role == 1` (Frontend Core `2p`): scrubs `LIVE_NET` + `LIVE_DRBG` + `BUDDY_TX_SEC` without `#PF`.
/// - `role == 2` (Vault Core `2p + 1`): scrubs `LIVE_TLS_CFG` + `LIVE_DRBG` + `BUDDY_TX_SEC` without `#PF`.
/// - `role == 0` (pre-split boot): scrubs both `LIVE_NET` and `LIVE_TLS_CFG`.
/// Cross-core `#NMI` IPI ensures both halves of every pod scrub simultaneously.
#[cfg(feature = "pod-vault")]
#[inline(never)]
pub fn scrub_live_secrets() {
    let role = POD_VAULT_SCRUB_ROLE.load(Ordering::Relaxed);
    if role == POD_VAULT_ROLE_FRONTEND {
        scrub_frontend_secrets();
    } else if role == POD_VAULT_ROLE_VAULT {
        scrub_vault_secrets();
    } else {
        scrub_frontend_secrets();
        scrub_vault_secrets();
    }
}

/// Volatile-zeroize the `8,192 B` pure-secret buddy TX zone at `BUDDY_TX_SEC_VMA` (`0x1_6020_4000`).
#[inline(never)]
fn scrub_buddy_tx_sec() {
    // SAFETY: called only when `BUDDY_SLABS_ACTIVE` is true (so `BUDDY_TX_SEC_VMA` is mapped
    // `RW- | NX`) from diverging fault/panic paths with interrupts disabled.
    unsafe {
        let ptr = uws_mmu::BUDDY_TX_SEC_VMA as *mut u8;
        let mut i = 0usize;
        while i < uws_net::BUDDY_SEC_ZONE_MAX_BYTES {
            core::ptr::write_volatile(ptr.add(i), 0);
            i += 1;
        }
    }
    compiler_fence(Ordering::SeqCst);
}

/// Scrub all live secrets and trigger a fatal reset/halt when boot-phase synchronization fails.
#[inline(never)]
pub(crate) fn fatal_boot_sync_abort() -> ! {
    scrub_live_secrets();
    arch::fatal_reboot_or_halt()
}

// M3-B compile-time secret layout pins — MUST stay in exact lockstep with
// `crates/ct-contracts/src/secrecy_policy.rs` (`M3_SECRET_FIELDS`) so any compiler or
// struct-layout change fails the kernel build rather than silently shifting secret ranges.
// Exact `Some` payload offset (`== 1`) is asserted without `unsafe` in `crates/ct-contracts/tests/fault_handoff.rs`
// because `offset_of!` on enum variants is unstable (E0658).
const _: () = {
    use core::mem::{MaybeUninit, align_of, offset_of, size_of};
    use uws_gcp_codecs::HttpFramingDesc;
    use uws_net::{NetState, TLS_POOL_SIZE, TlsServerConfig, TlsTcpConn};
    use uws_tls::{Tls13ResumableSessionKeys, TrafficKeys};

    // 1. `RAW_ORIGIN_VERIFY_TOKEN` (.rdata) & `HttpFramingDesc`
    assert!(size_of::<[u8; 64]>() == 64);
    assert!(crate::RAW_ORIGIN_VERIFY_TOKEN.len() == 64);
    assert!(size_of::<HttpFramingDesc>() == 552);

    // 2. `LIVE_TLS_CFG` (`MaybeUninit<TlsServerConfig>`, 4 KiB-aligned 3-page layout)
    assert!(size_of::<TlsServerConfig>() == 0x3000);
    assert!(size_of::<MaybeUninit<TlsServerConfig>>() == 0x3000);
    assert!(align_of::<TlsServerConfig>() == 4096);
    assert!(offset_of!(TlsServerConfig, cached_x25519_pub) == 0x1828);
    assert!(offset_of!(TlsServerConfig, vault) == 0x2000);
    assert!(size_of::<uws_tls::LongTermKeyVault>() == 288);
    assert!(size_of::<uws_tls::SessionKeyVault>() == 0x140);
    assert!(size_of::<Option<uws_tls::Secret<[u8; 64]>>>() == 65);
    assert!(align_of::<Option<uws_tls::Secret<[u8; 64]>>>() == 1);
    assert!(size_of::<Option<uws_tls::Secret<[u8; 32]>>>() == 33);
    assert!(align_of::<Option<uws_tls::Secret<[u8; 32]>>>() == 1);

    // 3. `LIVE_NET` (`NetState`, `TlsTcpConn`, `TcpConn`, `Tls13ResumableSessionKeys`, `TrafficKeys`)
    assert!(TLS_POOL_SIZE == 128);
    assert!(size_of::<uws_net::ConnMeta>() == 32);
    assert!(size_of::<uws_net::TxMeta>() == 8);
    assert!(size_of::<NetState>() == 0x520978);
    assert!(size_of::<AlignedLiveNet>() == 0x521000);
    assert!(align_of::<AlignedLiveNet>() == 4096);
    assert!(offset_of!(AlignedLiveNet, inner) == 0);
    assert!(offset_of!(NetState, isn_secret) == 0x00);
    assert!(offset_of!(NetState, tls) == 0x68);
    assert!(size_of::<TlsTcpConn>() == 0xa2e8);
    assert!(size_of::<[TlsTcpConn; TLS_POOL_SIZE]>() == 128 * 0xa2e8);
    assert!(offset_of!(NetState, tcp0) == 0x517468);
    assert!(offset_of!(NetState, tcp1) == 0x51b668);
    assert!(size_of::<uws_net::TcpConn>() == 0x4200);
    assert!(offset_of!(uws_net::TcpConn, rx_len) == 0x4000);
    // `NetState` scalar metadata spans `[0x20..0x68)` and `[0x51f868..0x520978)`, disjoint from
    // `isn_secret` (`[0x00..0x20)`) and `tls` (`[0x68..0x517468)`).
    assert!(
        offset_of!(NetState, active_tx_slot) >= 0x20 && offset_of!(NetState, active_tx_slot) < 0x68
    );
    assert!(offset_of!(NetState, mac) >= 0x51f868);
    assert!(offset_of!(NetState, ip) >= 0x51f868);
    assert!(offset_of!(NetState, router_mac) >= 0x51f868);
    assert!(offset_of!(NetState, ip_id) >= 0x51f868);
    assert!(offset_of!(NetState, ipv6) >= 0x51f868);
    assert!(offset_of!(NetState, conn_meta) == 0x51f948);
    assert!(offset_of!(NetState, last_tx_meta) == 0x520970);
    assert!(size_of::<uws_net::Ipv6NetState>() == 0xa8);

    assert!(offset_of!(TlsTcpConn, rx_buf) == 0x00);
    assert!(offset_of!(TlsTcpConn, hs_buf) == 0x4108);
    assert!(offset_of!(TlsTcpConn, http_req_buf) == 0x5f08);
    assert!(offset_of!(TlsTcpConn, origin_verify_token_buf) == 0x9f08);
    assert!(offset_of!(TlsTcpConn, keys) == 0x9f48);

    assert!(size_of::<Tls13ResumableSessionKeys>() == 0x140);
    assert!(offset_of!(Tls13ResumableSessionKeys, expected_client_verify_data) == 0x00);
    assert!(offset_of!(Tls13ResumableSessionKeys, master_secret) == 0x20);
    assert!(offset_of!(Tls13ResumableSessionKeys, transcript_after_sfin) == 0x40);
    assert!(offset_of!(Tls13ResumableSessionKeys, c_hs_keys) == 0xb0);
    assert!(offset_of!(Tls13ResumableSessionKeys, c_ap_keys) == 0xde);
    assert!(offset_of!(Tls13ResumableSessionKeys, s_ap_keys) == 0x10c);

    assert!(size_of::<uws_tls::sha256::Sha256>() == 0x70);
    assert!(offset_of!(uws_tls::sha256::Sha256, buf) == 0x00);
    assert!(offset_of!(uws_tls::sha256::Sha256, state) == 0x40);
    assert!(offset_of!(uws_tls::sha256::Sha256, buf_len) == 0x60);
    assert!(offset_of!(uws_tls::sha256::Sha256, total_bytes) == 0x68);

    assert!(size_of::<TrafficKeys>() == 46);
    assert!(offset_of!(TrafficKeys, key) == 0);
    assert!(offset_of!(TrafficKeys, iv) == 32);
    assert!(offset_of!(TrafficKeys, cipher_suite) == 44);

    // 4. `LIVE_DRBG` (`FastKeyErasureDrbg`)
    assert!(size_of::<uws_tls::drbg::FastKeyErasureDrbg>() == 48);
    assert!(offset_of!(uws_tls::drbg::FastKeyErasureDrbg, key) == 0x00);
    assert!(offset_of!(uws_tls::drbg::FastKeyErasureDrbg, counter) == 0x20);
    assert!(offset_of!(uws_tls::drbg::FastKeyErasureDrbg, reseed_rem) == 0x28);
};

#[inline(never)]
fn init_network_state(nic: &mut VirtioNet, tx_frame: &mut [u8; MIN_TX_BUF_LEN]) {
    let mut xid_ent = arch::hardware_entropy_32(b"uws-dhcp", &nic.mac, 0);
    let xid = u32::from_le_bytes([xid_ent[0], xid_ent[1], xid_ent[2], xid_ent[3]]) | 0x0100_0000;
    arch::zeroize_bytes(&mut xid_ent);
    let mut cert_seed_lo = arch::hardware_entropy_32(b"uws-c384", &nic.mac, 0);
    let mut cert_seed_hi = arch::hardware_entropy_32(b"uws-c385", &nic.mac, 1);
    let mut cert_seed = [0u8; 48];
    cert_seed[..32].copy_from_slice(&cert_seed_lo);
    cert_seed[32..48].copy_from_slice(&cert_seed_hi[..16]);
    arch::zeroize_bytes(&mut cert_seed_lo);
    arch::zeroize_bytes(&mut cert_seed_hi);
    let mut cert_priv = uws_tls::p384::p384_keygen_from_seed(&cert_seed);
    uws_tls::p384::zeroize_u8_48(&mut cert_seed);
    let mut x25519_priv = arch::hardware_entropy_32(b"uws-x255", &nic.mac, 2);
    let mut server_random = arch::hardware_entropy_32(b"uws-srnd", &nic.mac, 3);
    let mut isn_secret = arch::hardware_entropy_32(b"uws-isns", &nic.mac, 4);
    let mut ticket_key = arch::hardware_entropy_32(b"uws-tckt", &nic.mac, 5);
    let mut mlkem_encaps_m = arch::hardware_entropy_32(b"uws-mlkm", &nic.mac, 6);
    EPHEMERAL_RNG_COUNTER.store(7, Ordering::Relaxed);
    drbg_reseed_from_hw(&nic.mac);
    let mut origin_token = crate::parse_origin_verify_token();

    // SAFETY: single-threaded unikernel; `LIVE_TLS_CFG` (zeroed in `.bss` and initialized
    // in-place to avoid a 4 KiB-aligned stack temporary / `and $-4096, %rsp`) and `LIVE_NET`
    // are initialized once here for the server loop.
    let (tls_cfg, net) = unsafe {
        let cfg_slot = &mut *addr_of_mut!(LIVE_TLS_CFG);
        let tls_cfg = cfg_slot.assume_init_mut();
        tls_cfg.init_self_signed_p384_in_place(cert_priv, x25519_priv, server_random);
        tls_cfg.set_mlkem_encaps_m(mlkem_encaps_m);
        let secret_tok = match origin_token {
            Some(t) => Some(uws_tls::Secret::new(t)),
            None => None,
        };
        tls_cfg.vault.set_origin_verify_token(secret_tok);
        tls_cfg
            .vault
            .set_ticket_key(Some(uws_tls::Secret::new(ticket_key)));
        let net = &mut (*addr_of_mut!(LIVE_NET)).inner;
        net.reset_in_place(nic.mac, xid);
        (tls_cfg, net)
    };
    net.set_isn_secret(isn_secret);
    net.set_syn_cookie_epoch((arch::unix_time_secs() >> 6) as u32);
    uws_tls::p384::zeroize_u8_48(&mut cert_priv);
    arch::zeroize_bytes(&mut x25519_priv);
    arch::zeroize_bytes(&mut mlkem_encaps_m);
    arch::zeroize_bytes(&mut server_random);
    arch::zeroize_bytes(&mut isn_secret);
    arch::zeroize_bytes(&mut ticket_key);
    if let Some(ref mut tok) = origin_token {
        arch::zeroize_bytes(tok);
    }

    let allow_plaintext_http = cfg!(any(feature = "qemu-exit", feature = "allow-plaintext-http"));
    net.set_allow_plaintext_http(allow_plaintext_http);
    net.set_ipv6_prefix_len(IPV6_PREFIX_LEN);
    net.set_tx_offload_flags(nic.tx_offload_flags());

    println!(
        "uws: TLS 1.3 X.509v3 P-384 certificate ready (",
        tls_cfg.cert_len,
        " bytes DER; origin-verify=",
        if tls_cfg.vault.has_origin_verify_token() {
            "enabled"
        } else {
            "disabled"
        },
        ")"
    );

    let n = net.write_discover(tx_frame);
    println!(
        "uws: sending DHCP DISCOVER (xid ",
        serial::Hex08Prefix(xid),
        ")"
    );
    if n <= tx_frame.len() {
        nic.send(&tx_frame[..n]);
    }
    let rs_n = net.write_ipv6_rs(tx_frame);
    if rs_n <= tx_frame.len() {
        nic.send(&tx_frame[..rs_n]);
    }
    LAST_TLS_HANDSHAKES_STARTED.store(net.tls_handshakes_started, Ordering::Relaxed);
}

/// Zeroize all `0..TLS_POOL_SIZE` inbound TLS connection slots in `LIVE_NET.tls` and
/// rotate in a fresh 32-byte STEK (scrubbing both old `ticket_key` and `prev_ticket_key`)
/// at the `boot_phase -> serve_loop` boundary (`[H-4]`, `[#13]`) so no inbound TLS state,
/// session keys, or boot-phase ticket keys can survive into `serve_loop`.
///
/// Preserves `LIVE_NET.isn_secret`, DHCP/ARP metadata, and the active `LIVE_TLS_CFG` cert/key.
#[inline(never)]
fn scrub_live_tls_slots_before_serve(nic: &VirtioNet, tls_cfg: &mut TlsServerConfig) {
    // SAFETY: single-threaded unikernel at the `boot_phase -> serve_loop` transition with no
    // active references to `LIVE_NET`; all-zero bytes is a valid `TlsTcpConn` (`TCP_CLOSED`, all
    // keys/buffers zeroed), matching `NetState::zeroed()`.
    unsafe {
        let tls_ptr = addr_of_mut!(LIVE_NET.inner.tls).cast::<u8>();
        let mut i = 0usize;
        while i < size_of::<[uws_net::TlsTcpConn; uws_net::TLS_POOL_SIZE]>() {
            core::ptr::write_volatile(tls_ptr.add(i), 0);
            i += 1;
        }
        let net = &mut (*addr_of_mut!(LIVE_NET)).inner;
        net.reset_conn_meta();
        net.https_requests_served = 0;
        net.last_https_status = 0;
        LAST_TLS_HANDSHAKES_STARTED.store(net.tls_handshakes_started, Ordering::Relaxed);
    }
    // Bulk-scrub the entire 256-slot DMA RX pool once at the `boot_phase -> serve_loop` handoff.
    VirtioNet::scrub_rx_buffers();
    // Reseed the steady-state DRBG from fresh hardware entropy entering `serve_loop`.
    drbg_reseed_from_hw(&nic.mac);
    let mut stek_seed = drbg_secret_32(b"uws-stek", &nic.mac);
    tls_cfg.set_stek_master_seed(uws_tls::Secret::new(stek_seed));
    arch::zeroize_bytes(&mut stek_seed);
    let now_unix = arch::unix_time_secs();
    tls_cfg.sync_epoch_stek(now_unix / 21_600);
    compiler_fence(Ordering::SeqCst);
}

#[inline(never)]
fn drain_rx_boot(
    nic: &mut VirtioNet,
    net: &mut NetState,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
) -> u64 {
    let mut got_any: u64 = 0;
    for _ in 0..64usize {
        let mut reply_len = None;
        let had_pkt = nic.poll_rx(|rx_frame| {
            reply_len = net.handle_frame(rx_frame, tx_frame);
        });
        if !had_pkt {
            break;
        }
        got_any = 1;
        if let Some(n) = reply_len
            && n <= tx_frame.len()
        {
            nic.send(&tx_frame[..n]);
        }
    }
    got_any
}

const MIN_TX_SLOTS_FOR_OP: usize = 16;

#[inline(never)]
fn drain_tx_after_rx(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    mut staged_since_flush: usize,
) {
    for _ in 0..32usize {
        if try_emit_striped_app_record(nic, net) {
            staged_since_flush += 1;
            if staged_since_flush >= 16 {
                nic.flush_tx();
                staged_since_flush = 0;
            }
            continue;
        }
        if !nic.ensure_free_tx_slots(MIN_TX_SLOTS_FOR_OP) {
            break;
        }
        let Some(slot) = nic.acquire_tx_slot() else {
            break;
        };
        // SAFETY: `slot` is free from `acquire_tx_slot()`; `poll_tcp_tx` writes only public
        // headers or post-`RP-1` TLS ciphertext into the `BUFFERS.tx` sink.
        let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
        let Some(n) = net.poll_tcp_tx(content, tx_slice) else {
            break;
        };
        if n <= tx_slice.len() {
            let meta = net.last_tx_meta;
            nic.commit_tx_slot(slot, n, meta);
            staged_since_flush += 1;
            if staged_since_flush >= 16 {
                nic.flush_tx();
                staged_since_flush = 0;
            }
        } else {
            break;
        }
    }
}

#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn drain_rx_and_tx(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
) -> u64 {
    buddy_install_ready_hs(nic, net);
    let mut got_any: u64 = 0;
    let mut staged_since_flush: usize = 0;
    let mut rx_buf = [0u8; uws_net::VIRTIO_BUF_CAPACITY];
    for _ in 0..64usize {
        if !nic.ensure_free_tx_slots(MIN_TX_SLOTS_FOR_OP) {
            break;
        }
        let (had, frame_len) = nic.pop_rx_frame(&mut rx_buf);
        if had == 0 {
            break;
        }
        got_any = 1;
        // Keep the runtime `frame_len <= VIRTIO_BUF_CAPACITY` branch intact for post-link M2.
        let frame_len = core::hint::black_box(frame_len);
        if frame_len > 0 && frame_len <= uws_net::VIRTIO_BUF_CAPACITY {
            let offload_res = buddy_try_offload_rx_ch(nic, &rx_buf[..frame_len], net);
            if offload_res == 0
                && let Some(slot) = nic.acquire_tx_slot()
            {
                // SAFETY: `slot` is free from `acquire_tx_slot()`; `handle_frame_https` writes
                // only public headers or post-`RP-1` TLS ciphertext into the `BUFFERS.tx` sink.
                let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
                let reply_len =
                    net.handle_frame_https(content, tls_cfg, &rx_buf[..frame_len], tx_slice);
                if let Some(n) = reply_len
                    && n <= tx_slice.len()
                {
                    let meta = net.last_tx_meta;
                    nic.commit_tx_slot(slot, n, meta);
                    staged_since_flush += 1;
                    if staged_since_flush >= 16 {
                        nic.flush_tx();
                        staged_since_flush = 0;
                    }
                }
            }
            crate::arch::zeroize_bytes(&mut rx_buf[..frame_len]);
        }
        rotate_tls_ephemeral_if_needed(&net.mac, net, tls_cfg);
        for _ in 0..4usize {
            if !nic.ensure_free_tx_slots(MIN_TX_SLOTS_FOR_OP) {
                break;
            }
            let Some(slot) = nic.acquire_tx_slot() else {
                break;
            };
            // SAFETY: `slot` is free from `acquire_tx_slot()`; `poll_tcp_tx` writes only public
            // headers or post-`RP-1` TLS ciphertext into the `BUFFERS.tx` sink.
            let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
            let Some(n) = net.poll_tcp_tx(content, tx_slice) else {
                break;
            };
            if n <= tx_slice.len() {
                let meta = net.last_tx_meta;
                nic.commit_tx_slot(slot, n, meta);
                staged_since_flush += 1;
                if staged_since_flush >= 16 {
                    nic.flush_tx();
                    staged_since_flush = 0;
                }
            } else {
                break;
            }
        }
    }
    drain_tx_after_rx(nic, net, content, staged_since_flush);
    buddy_install_ready_hs(nic, net);
    nic.flush_tx();
    nic.flush_rx_notify();
    got_any
}

#[inline(never)]
fn log_dhcp_bound(net: &NetState) {
    println!(
        "uws: DHCP bound: ip ",
        net.ip[0],
        ".",
        net.ip[1],
        ".",
        net.ip[2],
        ".",
        net.ip[3],
        " mask ",
        net.subnet_mask[0],
        ".",
        net.subnet_mask[1],
        ".",
        net.subnet_mask[2],
        ".",
        net.subnet_mask[3],
        " router ",
        net.router[0],
        ".",
        net.router[1],
        ".",
        net.router[2],
        ".",
        net.router[3],
        " dns ",
        net.dns[0],
        ".",
        net.dns[1],
        ".",
        net.dns[2],
        ".",
        net.dns[3],
        " mtu ",
        net.mtu
    );
}

#[inline(never)]
fn log_gateway_ready(net: &NetState) {
    println!(
        "uws: gateway ARP resolved: ",
        net.router[0],
        ".",
        net.router[1],
        ".",
        net.router[2],
        ".",
        net.router[3],
        " -> ",
        serial::Hex02(net.router_mac[0]),
        ":",
        serial::Hex02(net.router_mac[1]),
        ":",
        serial::Hex02(net.router_mac[2]),
        ":",
        serial::Hex02(net.router_mac[3]),
        ":",
        serial::Hex02(net.router_mac[4]),
        ":",
        serial::Hex02(net.router_mac[5])
    );
    println!(
        "uws: network ready; serving ARP and ICMP Echo on ",
        net.ip[0], ".", net.ip[1], ".", net.ip[2], ".", net.ip[3]
    );
    if net.allow_plaintext_http {
        println!(
            "uws: HTTP/1.1 server ready on ",
            net.ip[0], ".", net.ip[1], ".", net.ip[2], ".", net.ip[3], ":80"
        );
    } else {
        println!("uws: plaintext TCP :80 disabled (HTTPS-only origin mode)");
    }
    println!(
        "uws: TLS 1.3 HTTPS server ready on ",
        net.ip[0],
        ".",
        net.ip[1],
        ".",
        net.ip[2],
        ".",
        net.ip[3],
        ":443 (",
        TLS_POOL_SIZE,
        "-slot keep-alive pool + SYN cookies)"
    );
}

#[inline(never)]
fn log_gateway_pong(net: &NetState) {
    println!(
        "uws: gateway ping reply received from ",
        net.router[0],
        ".",
        net.router[1],
        ".",
        net.router[2],
        ".",
        net.router[3],
        " (",
        serial::Hex02(net.router_mac[0]),
        ":",
        serial::Hex02(net.router_mac[1]),
        ":",
        serial::Hex02(net.router_mac[2]),
        ":",
        serial::Hex02(net.router_mac[3]),
        ":",
        serial::Hex02(net.router_mac[4]),
        ":",
        serial::Hex02(net.router_mac[5]),
        ")"
    );
}

#[inline(never)]
fn try_send_gateway_ping(
    nic: &mut VirtioNet,
    net: &mut NetState,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
) -> u64 {
    if let Some(n) = net.write_router_ping(tx_frame, 0x7577, 1, b"uws-gateway-ping") {
        if n <= tx_frame.len() {
            nic.send(&tx_frame[..n]);
        }
        return 1;
    }
    0
}

#[inline(never)]
fn poll_retransmit_and_tx(nic: &mut VirtioNet, net: &mut NetState, content: &Content<'static>) {
    if let Some(slot) = nic.acquire_tx_slot() {
        // SAFETY: `slot` is free from `acquire_tx_slot()`; `poll_tcp_retransmit` writes only
        // public headers or post-`RP-1` TLS ciphertext into the `BUFFERS.tx` sink.
        let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
        if let Some(n) = net.poll_tcp_retransmit(content, tx_slice)
            && n <= tx_slice.len()
        {
            let meta = net.last_tx_meta;
            nic.commit_tx_slot(slot, n, meta);
            let mut rem_val = uws_net::TLS_POOL_SIZE - 1;
            for _ in 0..15 {
                if rem_val == 0 {
                    break;
                }
                let Some(s2) = nic.acquire_tx_slot() else {
                    break;
                };
                // Copy `rem_val` into `rem` right before `ServerPollRetransmitOnly` so the
                // `entry_pub(remaining)` stack slot is freshly proven public after `acquire_tx_slot`.
                let mut rem = rem_val;
                // SAFETY: `s2` is free from `acquire_tx_slot()`.
                let tx_slice2 = unsafe { nic.tx_slot_payload_mut(s2) };
                let Some(n2) = net.poll_tcp_retransmit_only(&mut rem, content, tx_slice2) else {
                    break;
                };
                rem_val = rem;
                if n2 <= tx_slice2.len() {
                    let meta2 = net.last_tx_meta;
                    nic.commit_tx_slot(s2, n2, meta2);
                }
            }
        }
    }
    while let Some(slot) = nic.acquire_tx_slot() {
        // SAFETY: `slot` is free from `acquire_tx_slot()`.
        let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
        let Some(n) = net.poll_tcp_tx(content, tx_slice) else {
            break;
        };
        if n <= tx_slice.len() {
            let meta = net.last_tx_meta;
            nic.commit_tx_slot(slot, n, meta);
        } else {
            break;
        }
    }
    nic.flush_tx();
}

#[inline(never)]
fn handle_idle_tick_ipv6_rs(
    nic: &mut VirtioNet,
    net: &mut NetState,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
) {
    if !net.ipv6.router_known {
        let n = net.write_ipv6_rs(tx_frame);
        if n <= tx_frame.len() {
            nic.send(&tx_frame[..n]);
        }
    }
    // Prevent sibling/tail-call `jmp VirtioNet::send` so compositional M2/M3 boundary
    // interception always sees `call VirtioNet::send`.
    // SAFETY: empty `asm!` emits zero instructions and has no side effects.
    unsafe {
        core::arch::asm!(
            "/* keep-call-frame */",
            options(nomem, nostack, preserves_flags)
        )
    };
}

#[inline(never)]
fn handle_idle_tick_ipv6_dhcp(
    nic: &mut VirtioNet,
    net: &mut NetState,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
) {
    if net.ipv6.phase != IPV6_PHASE_BOUND {
        tx_frame[..256].fill(0);
        if let Some(n) = net.write_dhcpv6_retry(tx_frame)
            && n <= 256
        {
            nic.send(&tx_frame[..n]);
        }
    }
    // Prevent sibling/tail-call `jmp VirtioNet::send` so compositional M2/M3 boundary
    // interception always sees `call VirtioNet::send`.
    // SAFETY: empty `asm!` emits zero instructions and has no side effects.
    unsafe {
        core::arch::asm!(
            "/* keep-call-frame */",
            options(nomem, nostack, preserves_flags)
        )
    };
}

#[inline(never)]
fn handle_idle_tick(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
    ticks: u64,
) {
    if ticks.is_multiple_of(500) {
        poll_retransmit_and_tx(nic, net, content);
    }
    // Retry DHCP DISCOVER/REQUEST, gateway ARP, or IPv6 RS/DHCPv6 every ~1500 ticks (~1.5 s).
    if ticks.is_multiple_of(1500) {
        if let Some(n) = net.write_dhcp_retry(tx_frame) {
            if n <= tx_frame.len() {
                nic.send(&tx_frame[..n]);
            }
        } else if net.phase == PHASE_BOUND && !net.router_mac_known {
            let n = net.write_router_arp_request(tx_frame);
            if n <= tx_frame.len() {
                nic.send(&tx_frame[..n]);
            }
        }
        handle_idle_tick_ipv6_rs(nic, net, tx_frame);
        handle_idle_tick_ipv6_dhcp(nic, net, tx_frame);
    }
    // Prevent sibling/tail-call `jmp VirtioNet::send` so compositional M2/M3 boundary
    // interception always sees `call VirtioNet::send`.
    // SAFETY: empty `asm!` emits zero instructions and has no side effects.
    unsafe {
        core::arch::asm!(
            "/* keep-call-frame */",
            options(nomem, nostack, preserves_flags)
        )
    };
}

#[inline(never)]
fn read_utc_and_update_syn_epoch(net: &mut NetState) -> u64 {
    let now_unix = arch::unix_time_secs();
    net.set_syn_cookie_epoch((now_unix >> 6) as u32);
    now_unix
}

const FLAG_SENT_GATEWAY_PING: u64 = 1 << 2;
const FLAG_LOGGED_GATEWAY_PONG: u64 = 1 << 3;

#[inline(never)]
fn serve_loop_step_ping(
    nic: &mut VirtioNet,
    net: &mut NetState,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
    mut flags: u64,
) -> u64 {
    if net.phase == PHASE_BOUND
        && net.router_mac_known
        && (flags & FLAG_SENT_GATEWAY_PING) == 0
        && try_send_gateway_ping(nic, net, tx_frame) != 0
    {
        flags |= FLAG_SENT_GATEWAY_PING;
    }

    if net.icmp_echo_replies_rcvd > 0 && (flags & FLAG_LOGGED_GATEWAY_PONG) == 0 {
        log_gateway_pong(net);
        #[cfg(feature = "qemu-exit")]
        {
            println!("uws: boot self-test passed; halting");
            arch::qemu_exit(arch::QEMU_EXIT_SUCCESS);
            arch::halt_forever();
        }
        #[cfg(not(feature = "qemu-exit"))]
        {
            flags |= FLAG_LOGGED_GATEWAY_PONG;
        }
    }

    flags
}

#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn serve_loop_step_stek(tls_cfg: &mut TlsServerConfig, now_unix: u64) {
    let epoch = now_unix / 21_600;
    if epoch != tls_cfg.vault.stek_epoch() {
        tls_cfg.sync_epoch_stek(epoch);
        println!("uws: rotated stateless TLS 1.3 session-ticket key (6h epoch)");
    }
}

#[inline(never)]
fn serve_loop_step_dhcp(
    nic: &mut VirtioNet,
    net: &mut NetState,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
    now_unix: u64,
    last_dhcp_bound_unix: &mut u64,
    last_dhcp_renew_tx_unix: &mut u64,
    last_dhcp_lease_gen: u64,
) -> u64 {
    let cur_gen = net.dhcp_lease_gen as u64;
    if cur_gen != last_dhcp_lease_gen {
        *last_dhcp_bound_unix = now_unix;
        *last_dhcp_renew_tx_unix = 0;
        return cur_gen;
    }
    let lease_secs = net.dhcp_lease_secs;
    if lease_secs == 0 || lease_secs == u32::MAX {
        return last_dhcp_lease_gen;
    }
    let t1 = (lease_secs / 2) as u64;
    let t2 = (lease_secs - lease_secs / 8) as u64;
    let age = now_unix.saturating_sub(*last_dhcp_bound_unix);
    if age >= t1 && now_unix.saturating_sub(*last_dhcp_renew_tx_unix) >= 60 {
        let rebind = age >= t2;
        if let Some(n) = net.write_dhcp_renew(tx_frame, rebind)
            && n <= tx_frame.len()
        {
            nic.send(&tx_frame[..n]);
            *last_dhcp_renew_tx_unix = now_unix;
        }
    }
    last_dhcp_lease_gen
}

#[inline(never)]
fn serve_loop_step_dhcpv6(
    nic: &mut VirtioNet,
    net: &mut NetState,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
    now_unix: u64,
    last_dhcpv6_bound_unix: &mut u64,
    last_dhcpv6_renew_tx_unix: &mut u64,
    last_dhcpv6_lease_gen: u64,
) -> u64 {
    let cur_gen = net.ipv6.lease_gen as u64;
    if cur_gen != last_dhcpv6_lease_gen {
        *last_dhcpv6_bound_unix = now_unix;
        *last_dhcpv6_renew_tx_unix = 0;
        return cur_gen;
    }
    if net.ipv6.phase != IPV6_PHASE_BOUND || !net.ipv6.addr_valid {
        return last_dhcpv6_lease_gen;
    }
    let valid_secs = net.ipv6.valid_secs;
    let age = now_unix.saturating_sub(*last_dhcpv6_bound_unix);
    if valid_secs != 0 && valid_secs != u32::MAX && age >= valid_secs as u64 {
        net.expire_ipv6_lease();
        *last_dhcpv6_renew_tx_unix = 0;
        return last_dhcpv6_lease_gen;
    }
    let t1 = net.ipv6.t1_secs;
    if t1 == 0 || t1 == u32::MAX {
        return last_dhcpv6_lease_gen;
    }
    let t2 = net.ipv6.t2_secs;
    if age >= t1 as u64 && now_unix.saturating_sub(*last_dhcpv6_renew_tx_unix) >= 60 {
        let rebind = t2 != 0 && t2 != u32::MAX && age >= t2 as u64;
        tx_frame[..256].fill(0);
        if let Some(n) = net.write_dhcpv6_renew(tx_frame, rebind)
            && n <= 256
        {
            nic.send(&tx_frame[..n]);
            *last_dhcpv6_renew_tx_unix = now_unix;
        }
    }
    // Prevent sibling/tail-call `jmp VirtioNet::send` so compositional M2/M3 boundary
    // interception always sees `call VirtioNet::send`.
    // SAFETY: empty `asm!` emits zero instructions and has no side effects.
    unsafe {
        core::arch::asm!(
            "/* keep-call-frame */",
            options(nomem, nostack, preserves_flags)
        )
    };
    last_dhcpv6_lease_gen
}

#[cfg(any(feature = "qemu-exit", feature = "verbose-serial"))]
#[inline(never)]
fn serve_loop_log_verbose(net: &NetState, last_counts: &mut [u64; 3]) {
    if net.icmp_echo_replies_sent != last_counts[0] {
        last_counts[0] = net.icmp_echo_replies_sent;
        println!("uws: ICMP echo reply #", last_counts[0], " sent");
    }
    if net.http_requests_served != last_counts[1] {
        last_counts[1] = net.http_requests_served;
        println!(
            "uws: HTTP request #",
            last_counts[1], " served (status ", net.last_http_status, ")"
        );
    }
    if net.https_requests_served != last_counts[2] {
        last_counts[2] = net.https_requests_served;
        println!(
            "uws: HTTPS request #",
            last_counts[2], " served (status ", net.last_https_status, ")"
        );
    }
}

#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
fn serve_loop_step_heartbeat(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    not_after_unix: u64,
    now_unix: u64,
    last_hb_unix: u64,
) -> u64 {
    if now_unix.saturating_sub(last_hb_unix) >= 120 {
        client::gcp_send_heartbeat(nic, net, content, tls_cfg, not_after_unix);
        return now_unix;
    }
    last_hb_unix
}

/// Boot-only AP helper for Frontend APs `2p` under `--features pod-vault`:
/// reseed this AP's private `LIVE_DRBG` from fresh hardware entropy without touching
/// unmapped `LIVE_TLS_CFG + 0x2000`.
#[cfg(feature = "pod-vault")]
#[inline(never)]
pub(crate) fn reseed_ap_drbg_only(core_id: u64, mac: &[u8; 6]) {
    EPHEMERAL_RNG_COUNTER.store(
        1024u64.wrapping_add(core_id.wrapping_mul(1_000_003)),
        Ordering::Relaxed,
    );
    drbg_reseed_from_hw(mac);
}

/// Boot-only AP helper: reseed this AP's private `LIVE_DRBG` from fresh hardware entropy
/// (`RDRAND`/`RDSEED` + `core_id`) and rotate this AP's private ephemeral TLS 1.3 X25519 key,
/// `server_random`, and ML-KEM-768 encapsulation seed so no AP shares ephemeral randomness with Core 0.
#[inline(never)]
pub(crate) fn reseed_ap_drbg_and_ephemerals(core_id: u64, mac: &[u8; 6]) {
    EPHEMERAL_RNG_COUNTER.store(
        1024u64.wrapping_add(core_id.wrapping_mul(1_000_003)),
        Ordering::Relaxed,
    );
    drbg_reseed_from_hw(mac);
    // SAFETY: called once on AP `core_id` inside `ap_rust_init` before entering `serve_loop`;
    // AP has its own private `.bss` frames for `LIVE_TLS_CFG` and `LIVE_NET`.
    unsafe {
        let tls_cfg = (*addr_of_mut!(LIVE_TLS_CFG)).assume_init_mut();
        let mut x25519_priv = drbg_secret_32(b"uws-x255", mac);
        tls_cfg.set_x25519_priv_and_cache_pub(uws_tls::Secret::new(x25519_priv));
        uws_tls::aead::zeroize_32(&mut x25519_priv);
        let mut server_random = drbg_public_32(b"uws-srnd", mac);
        tls_cfg.server_random = server_random;
        uws_tls::aead::zeroize_32(&mut server_random);
        let mut mlkem_encaps_m = drbg_secret_32(b"uws-mlkm", mac);
        tls_cfg.set_mlkem_encaps_m(mlkem_encaps_m);
        uws_tls::aead::zeroize_32(&mut mlkem_encaps_m);
    }
}

/// Boot phase: initialize network state, acquire DHCP lease + gateway ARP,
/// and fetch the `UWSTLS02` certificate bundle from GCP Secret Manager (on GCE).
/// Resets via `arch::fatal_reboot_or_halt()` on persistent failure.
#[inline(never)]
pub(crate) fn boot_phase(nic: &mut VirtioNet, content: &Content<'static>) -> u64 {
    let mut tx_frame = [0u8; MIN_TX_BUF_LEN];
    init_network_state(nic, &mut tx_frame);

    // SAFETY: `init_network_state` just initialized `LIVE_TLS_CFG` and `LIVE_NET` in `.bss`.
    let (tls_cfg, net) = unsafe {
        (
            (*addr_of_mut!(LIVE_TLS_CFG)).assume_init_mut(),
            &mut (*addr_of_mut!(LIVE_NET)).inner,
        )
    };

    const BOOT_PHASE_DEADLINE_SECS: u64 = 120;
    const BOOT_PHASE_MAX_TICKS: u64 = 120_000;
    let boot_start_unix = arch::unix_time_secs();
    let mut logged_bound = false;
    let mut ticks: u64 = 0;
    let mut outer_iters: u64 = 0;
    loop {
        outer_iters = outer_iters.wrapping_add(1);
        let got_any = drain_rx_boot(nic, net, &mut tx_frame) != 0;
        if net.phase == PHASE_BOUND && !logged_bound {
            logged_bound = true;
            log_dhcp_bound(net);
        }
        if net.phase == PHASE_BOUND && net.router_mac_known {
            log_gateway_ready(net);
            let not_after_unix = client::gcp_boot_sync(nic, net, content, tls_cfg);
            // [H-4]/[13]: zeroize all inbound TLS slots and rotate STEK before entering `serve_loop`.
            scrub_live_tls_slots_before_serve(nic, tls_cfg);
            return not_after_unix;
        }
        if !got_any {
            nic.idle_wait();
        }
        if !got_any || outer_iters.is_multiple_of(64) {
            ticks = ticks.wrapping_add(1);
            if ticks >= BOOT_PHASE_MAX_TICKS
                || (boot_start_unix > 0
                    && (ticks.is_multiple_of(1000) || outer_iters.is_multiple_of(4096))
                    && arch::unix_time_secs().saturating_sub(boot_start_unix)
                        >= BOOT_PHASE_DEADLINE_SECS)
            {
                println!(
                    "uws: FATAL: boot_phase DHCP/ARP deadline exceeded; scrubbing secrets and resetting"
                );
                fatal_boot_sync_abort();
            }
            handle_idle_tick(nic, net, content, &mut tx_frame, ticks);
        }
    }
}

/// Steady-state serve loop (M3 root): serves HTTPS/ICMP/ARP/DHCP renewals, rotates
/// session-ticket keys, and sends plain-HTTP guest-attribute heartbeats (public data only).
/// Never calls the TLS client, DNS, or Secret Manager.
#[cfg(not(feature = "pod-vault"))]
#[inline(never)]
pub(crate) extern "C" fn serve_loop(
    nic: &mut VirtioNet,
    content: &Content<'static>,
    not_after_unix: u64,
) -> ! {
    let mut tx_frame = [0u8; MIN_TX_BUF_LEN];
    // SAFETY: `boot_phase` initialized `LIVE_TLS_CFG` and `LIVE_NET` in `.bss`.
    let (tls_cfg, net) = unsafe {
        (
            (*addr_of_mut!(LIVE_TLS_CFG)).assume_init_mut(),
            &mut (*addr_of_mut!(LIVE_NET)).inner,
        )
    };

    let mut flags: u64 = 0;
    #[cfg(any(feature = "qemu-exit", feature = "verbose-serial"))]
    let mut verbose_last_counts = [0u64; 3];
    let mut ticks: u64 = 0;
    let mut outer_iters: u64 = 0;
    let now_u = arch::unix_time_secs();
    let mut last_hb_unix: u64 = now_u;
    let mut last_retransmit_unix: u64 = now_u;
    let mut last_dhcp_bound_unix: u64 = now_u;
    let mut last_dhcp_renew_tx_unix: u64 = 0;
    let mut last_dhcp_lease_gen: u64 = net.dhcp_lease_gen as u64;
    let mut last_dhcpv6_bound_unix: u64 = now_u;
    let mut last_dhcpv6_renew_tx_unix: u64 = 0;
    let mut last_dhcpv6_lease_gen: u64 = net.ipv6.lease_gen as u64;

    loop {
        outer_iters = outer_iters.wrapping_add(1);
        let mac_packed = pack_mac_u64(&net.mac);
        let got_any: u64 = if nic.is_idle_ap() {
            poll_idle_ap_buddy(content, mac_packed)
        } else {
            let _ = poll_buddy_inbound_reqs(content, mac_packed);
            let worked = drain_rx_and_tx(nic, net, content, tls_cfg);
            buddy_publish_net_tx_load(net, (worked == 0) as u32);
            worked
        };

        if net.core_id == 0 {
            flags = serve_loop_step_ping(nic, net, &mut tx_frame, flags);
        }

        #[cfg(any(feature = "qemu-exit", feature = "verbose-serial"))]
        serve_loop_log_verbose(net, &mut verbose_last_counts);

        let is_idle = got_any == 0;
        if is_idle {
            nic.idle_wait();
            ticks = ticks.wrapping_add(1);
            if net.core_id == 0 {
                handle_idle_tick(nic, net, content, &mut tx_frame, ticks);
            } else if ticks.is_multiple_of(500) {
                poll_retransmit_and_tx(nic, net, content);
            }
        }

        if net.core_id > 0 {
            if (is_idle && ticks.is_multiple_of(100)) || outer_iters.is_multiple_of(1024) {
                poll_core0_ctrl_ap(net, tls_cfg);
            }
            continue;
        }

        if (is_idle && ticks.is_multiple_of(1000)) || outer_iters.is_multiple_of(4096) {
            let now_unix = read_utc_and_update_syn_epoch(net);
            if now_unix > 0 {
                if (!is_idle || !ticks.is_multiple_of(500)) && now_unix != last_retransmit_unix {
                    poll_retransmit_and_tx(nic, net, content);
                    last_retransmit_unix = now_unix;
                } else if is_idle && ticks.is_multiple_of(500) {
                    last_retransmit_unix = now_unix;
                }
                serve_loop_step_stek(tls_cfg, now_unix);
                last_dhcp_lease_gen = serve_loop_step_dhcp(
                    nic,
                    net,
                    &mut tx_frame,
                    now_unix,
                    &mut last_dhcp_bound_unix,
                    &mut last_dhcp_renew_tx_unix,
                    last_dhcp_lease_gen,
                );
                last_dhcpv6_lease_gen = serve_loop_step_dhcpv6(
                    nic,
                    net,
                    &mut tx_frame,
                    now_unix,
                    &mut last_dhcpv6_bound_unix,
                    &mut last_dhcpv6_renew_tx_unix,
                    last_dhcpv6_lease_gen,
                );
                publish_core0_ctrl(net, tls_cfg, now_unix, ticks);
                last_hb_unix = serve_loop_step_heartbeat(
                    nic,
                    net,
                    content,
                    tls_cfg,
                    not_after_unix,
                    now_unix,
                    last_hb_unix,
                );
            } else if !is_idle && outer_iters.is_multiple_of(65_536) {
                poll_retransmit_and_tx(nic, net, content);
            }
        }
    }
}

#[inline(never)]
pub(crate) extern "C" fn run_network(nic: &mut VirtioNet, content: &Content<'static>) -> ! {
    let not_after_unix = boot_phase(nic, content);
    #[cfg(not(feature = "pod-vault"))]
    {
        serve_loop(nic, content, not_after_unix)
    }
    #[cfg(feature = "pod-vault")]
    {
        frontend_serve_loop(nic, content, not_after_unix)
    }
}

// ============================================================================
// Stage 2.5 Pod Key-Vault Privilege Separation (`--features pod-vault`)
// - Root A: `frontend_serve_loop` on Frontend Core `2p` (`LIVE_TLS_CFG + 0x2000` UNMAPPED!)
// - Root B: `pod_vault_worker_loop` on Vault Core `2p + 1` (NIC/MMIO/`LIVE_NET` UNMAPPED!)
// ============================================================================

/// Vault Core `2p + 1` handler for `REQ_KIND_SEAL_NST`: reads the encrypted `ClientFinished`
/// record from `BUDDY_RX_PUB.hs_client_hello_wire[hs_slot]` and pure-secret session fields from
/// `BUDDY_RX_SEC.out_nst_req_secrets[hs_slot]`, executes Verus-verified
/// `buddy_verify_client_finished_and_seal_nst` (firing `RP-2(a)` / `RP-3` / `RP-6` / `RP-1`),
/// writes the `117 B` sealed `NewSessionTicket` wire record (when issued) into
/// `BUDDY_TX_CT.ct_slots[s]`, and publishes `done_seq` via `Release` store.
/// @ct_contract(name = "PodVaultHandleNstSlot", m3, layer = L0, range(s = 0..=15, hs_slot = 0..=1, fin_len = 0..=2048), globals(LIVE_TLS_CFG, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn buddy_handle_nst_slot(s: usize, hs_slot: usize, fin_len: usize, req_seq: u64) {
    let s = core::hint::black_box(s);
    let hs_slot = core::hint::black_box(hs_slot);
    let fin_len = core::hint::black_box(fin_len);
    if s >= BUDDY_SLOTS {
        return;
    }
    let req_base =
        uws_mmu::BUDDY_RX_PUB_VMA + BUDDY_PUB_OUT_REQS_OFF + s * size_of::<BuddyReqPub>();
    // SAFETY: `s < BUDDY_SLOTS` inside `R-- | NX` `BUDDY_RX_PUB`.
    let (cipher_suite, t_buf_len, resumed_u32, t_total_bytes, now_unix) = unsafe {
        let p = req_base as *const BuddyReqPub;
        (
            core::ptr::read_volatile(&raw const (*p).cipher_suite),
            core::ptr::read_volatile(&raw const (*p).max_pt) as usize,
            core::ptr::read_volatile(&raw const (*p).pt_off),
            core::ptr::read_volatile(&raw const (*p).record_seq),
            core::ptr::read_volatile(&raw const (*p).now_unix),
        )
    };
    let mut status = BUDDY_STATUS_ERR_BAD_REQ;
    let mut out_len = 0u32;
    if hs_slot < BUDDY_HS_SLOTS && fin_len >= 5 && fin_len <= BUDDY_CH_WIRE_CAP && t_buf_len < 64 {
        // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE` (`PubUnknown`, 0 secret bytes).
        let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
        let src_off = core::hint::black_box(BUDDY_PUB_HS_CH_WIRE_OFF + hs_slot * BUDDY_CH_WIRE_CAP);
        if src_off > BUDDY_PUB_HS_CH_WIRE_OFF + (BUDDY_HS_SLOTS - 1) * BUDDY_CH_WIRE_CAP {
            return;
        }
        let src_base = (uws_mmu::BUDDY_RX_PUB_VMA as *const u8).wrapping_add(src_off) as usize;
        // SAFETY: `hs_slot < BUDDY_HS_SLOTS` and `fin_len <= BUDDY_CH_WIRE_CAP` inside `R-- | NX` `BUDDY_RX_PUB`.
        unsafe {
            let src = src_base as *const u8;
            let mut i = 0usize;
            while i < fin_len {
                let idx = core::hint::black_box(i);
                if idx >= fin_len || idx >= BUDDY_CH_WIRE_CAP {
                    break;
                }
                bs.rx_ch_scratch[idx] = core::ptr::read_volatile(src.add(idx));
                i += 1;
            }
        }
        let ticket_epoch_secs = now_unix as u32;
        // SAFETY: `LIVE_TLS_CFG` is mapped `RW- | NX` on Vault Core `2p + 1`; `hs_slot in 0..2`
        // selects one of two constant 256-byte `BuddyNstReqSecrets` slots inside `R-- | NX` `BUDDY_RX_SEC`.
        let nst_opt = unsafe {
            let tls_cfg = (*addr_of_mut!(LIVE_TLS_CFG)).assume_init_ref();
            if hs_slot == 0 {
                let sec = &*((uws_mmu::BUDDY_RX_SEC_VMA + BUDDY_SEC_NST_SECRETS_OFF)
                    as *const BuddyNstReqSecrets);
                buddy_verify_client_finished_and_seal_nst(
                    tls_cfg,
                    &bs.rx_ch_scratch[..fin_len],
                    cipher_suite,
                    t_buf_len,
                    t_total_bytes,
                    resumed_u32 != 0,
                    ticket_epoch_secs,
                    sec,
                    &mut bs.hs_flight_scratch[..128],
                )
            } else {
                let sec = &*((uws_mmu::BUDDY_RX_SEC_VMA
                    + BUDDY_SEC_NST_SECRETS_OFF
                    + size_of::<BuddyNstReqSecrets>())
                    as *const BuddyNstReqSecrets);
                buddy_verify_client_finished_and_seal_nst(
                    tls_cfg,
                    &bs.rx_ch_scratch[..fin_len],
                    cipher_suite,
                    t_buf_len,
                    t_total_bytes,
                    resumed_u32 != 0,
                    ticket_epoch_secs,
                    sec,
                    &mut bs.hs_flight_scratch[..128],
                )
            }
        };
        if let Some(nst_len) = nst_opt {
            if nst_len == 117 {
                let dst_off = core::hint::black_box(s * BUDDY_CT_SLOT_BYTES);
                if dst_off > (BUDDY_SLOTS - 1) * BUDDY_CT_SLOT_BYTES {
                    return;
                }
                let dst_base = (uws_mmu::BUDDY_TX_CT_VMA as *mut u8).wrapping_add(dst_off) as usize;
                // SAFETY: `s < BUDDY_SLOTS` and `117 < BUDDY_CT_SLOT_BYTES`.
                unsafe {
                    let dst = dst_base as *mut u8;
                    let mut i = 0usize;
                    while i < 117 {
                        let idx = core::hint::black_box(i);
                        if idx >= 117 {
                            break;
                        }
                        core::ptr::write_volatile(dst.add(idx), bs.hs_flight_scratch[idx]);
                        i += 1;
                    }
                }
                out_len = 117;
                status = BUDDY_STATUS_OK;
            } else if nst_len == 0 {
                out_len = 0;
                status = BUDDY_STATUS_OK;
            } else {
                status = BUDDY_STATUS_ERR_HS;
            }
        } else {
            status = BUDDY_STATUS_ERR_HS;
        }
    }
    let resp_off = core::hint::black_box(BUDDY_PUB_OUT_RESPS_OFF + s * size_of::<BuddyRespPub>());
    if resp_off > BUDDY_PUB_OUT_RESPS_OFF + (BUDDY_SLOTS - 1) * size_of::<BuddyRespPub>() {
        return;
    }
    let resp_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(resp_off) as usize;
    // SAFETY: `s < BUDDY_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB`.
    unsafe {
        let rp = resp_base as *mut BuddyRespPub;
        core::ptr::write_volatile(&raw mut (*rp).status, status);
        core::ptr::write_volatile(&raw mut (*rp).resumed, 0);
        core::ptr::write_volatile(&raw mut (*rp).cipher_suite, 0);
        core::ptr::write_volatile(&raw mut (*rp).out_len, out_len);
        core::ptr::write_volatile(&raw mut (*rp).transcript_buf_len, 0);
        core::ptr::write_volatile(&raw mut (*rp).transcript_total_bytes, 0);
        core::ptr::write_volatile(&raw mut (*rp).hs_slot, hs_slot as u8);
        core::ptr::write_volatile(&raw mut (*rp).has_origin_verify, 0);
        buddy_atomic_store_release(resp_base + BUDDY_RESP_DONE_SEQ_OFF, req_seq);
        (*addr_of_mut!(LIVE_BUDDY_STATE)).rx_last_req_seq[s] = req_seq;
    }
}

/// Vault Core `2p + 1` inbound request dispatcher: scans `BUDDY_RX_PUB.out_reqs[0..16]` and
/// dispatches `REQ_KIND_TLS13_HS`, `REQ_KIND_SEAL_NST`, and `REQ_KIND_SEAL_APP_RECORD`.
/// Touches ZERO NIC/MMIO or `LIVE_NET` memory!
/// @ct_contract(name = "PodVaultPollInbound", m3, layer = L1, content, globals(LIVE_TLS_CFG, LIVE_DRBG, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE), ret = u64_m3)
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn poll_pod_vault_inbound_reqs(content: &Content<'static>, mac_packed: u64) -> usize {
    if !buddy_slabs_active() {
        return 0;
    }
    let mut handled = 0usize;
    let mut s = 0usize;
    while s < BUDDY_SLOTS {
        let req_base =
            uws_mmu::BUDDY_RX_PUB_VMA + BUDDY_PUB_OUT_REQS_OFF + s * size_of::<BuddyReqPub>();
        // SAFETY: `s < BUDDY_SLOTS` inside `R-- | NX` `BUDDY_RX_PUB`.
        let req_seq = unsafe { buddy_atomic_load_acquire(req_base + BUDDY_REQ_SEQ_OFF) };
        let last_seq = unsafe { (*addr_of_mut!(LIVE_BUDDY_STATE)).rx_last_req_seq[s] };
        let ack_addr = uws_mmu::BUDDY_RX_PUB_VMA
            + BUDDY_PUB_IN_ACKS_OFF
            + s * size_of::<BuddyAckPub>()
            + BUDDY_ACK_FREE_SEQ_OFF;
        // SAFETY: `s < BUDDY_SLOTS` inside `R-- | NX` `BUDDY_RX_PUB`.
        let peer_free_seq = unsafe { buddy_atomic_load_acquire(ack_addr) };
        if req_seq != 0 && req_seq != last_seq && (last_seq == 0 || peer_free_seq >= last_seq) {
            let (req_kind, hs_slot, ch_len, now_unix) = unsafe {
                let p = req_base as *const BuddyReqPub;
                (
                    core::ptr::read_volatile(&raw const (*p).req_kind),
                    core::ptr::read_volatile(&raw const (*p).hs_slot),
                    core::ptr::read_volatile(&raw const (*p).ch_len),
                    core::ptr::read_volatile(&raw const (*p).now_unix),
                )
            };
            if req_kind == REQ_KIND_TLS13_HS {
                let hs_arg = hs_slot as usize;
                let ch_arg = ch_len as usize;
                if hs_arg < BUDDY_HS_SLOTS && ch_arg <= BUDDY_CH_WIRE_CAP {
                    buddy_handle_hs_slot(s, hs_arg, ch_arg, now_unix, req_seq, mac_packed);
                } else {
                    buddy_handle_hs_slot(s, 0, 0, now_unix, req_seq, mac_packed);
                }
            } else if req_kind == REQ_KIND_SEAL_NST {
                let hs_arg = hs_slot as usize;
                let fin_arg = ch_len as usize;
                if hs_arg < BUDDY_HS_SLOTS && fin_arg <= BUDDY_CH_WIRE_CAP {
                    buddy_handle_nst_slot(s, hs_arg, fin_arg, req_seq);
                } else {
                    buddy_handle_nst_slot(s, 0, 0, req_seq);
                }
            } else {
                buddy_handle_inbound_slot(content, s, req_seq);
            }
            handled += 1;
        }
        s += 1;
    }
    handled
}

/// Vault Core `2p + 1` wait-free seqlock reader syncing ONLY `stek_epoch` from
/// `CORE0_CTRL_READ_BASE` (`R-- | NX`), touching ZERO `LIVE_NET` memory!
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn poll_core0_ctrl_vault(tls_cfg: &mut TlsServerConfig) {
    if !CORE0_CTRL_ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    // SAFETY: `CORE0_CTRL_READ_BASE` is mapped `R-- | NX` on Vault Core `2p + 1`.
    unsafe {
        let page = &*(uws_mmu::CORE0_CTRL_READ_BASE as *const crate::acpi::Core0CtrlPage);
        let base = uws_mmu::CORE0_CTRL_READ_BASE as *const crate::acpi::Core0CtrlPage;
        for _ in 0..4 {
            let s1 = page.seq.load(Ordering::Acquire);
            if (s1 & 1) != 0 {
                arch::pause();
                continue;
            }
            compiler_fence(Ordering::Acquire);
            let stek_epoch = core::ptr::read_volatile(&raw const (*base).stek_epoch);
            compiler_fence(Ordering::Acquire);
            let s2 = page.seq.load(Ordering::Acquire);
            if s1 == s2 && s1 != 0 {
                if stek_epoch != tls_cfg.vault.stek_epoch() {
                    tls_cfg.sync_epoch_stek(stek_epoch);
                }
                break;
            }
        }
    }
}

/// Root B (`--features pod-vault`): steady-state Vault Core `2p + 1` worker loop.
/// Owns `LIVE_TLS_CFG` (`LongTermKeyVault`), `LIVE_DRBG`, and `BUDDY_{TX,RX}_{PUB,SEC,CT}`
/// while having ZERO NIC/MMIO (`MMIO_NOTIFY_BASE`, `MMIO_ISR_BASE`, `LIVE_NIC`) or
/// network-parser (`LIVE_NET`, `BUFFERS`, `{RX,TX}_QUEUE_MEM`, `SG_TX_HDRS`) mappings!
#[cfg(feature = "pod-vault")]
#[inline(never)]
pub(crate) extern "C" fn pod_vault_worker_loop(content: &Content<'static>) -> ! {
    // Read public NIC MAC from `BOOT_SEED_BASE` (`R-- | NX`) without touching unmapped `LIVE_NET`.
    // SAFETY: `BOOT_SEED_BASE` is mapped `R-- | NX` on every core.
    let nic_mac = unsafe {
        let seed = &*(uws_mmu::BOOT_SEED_BASE as *const crate::acpi::BootSeedPage);
        core::ptr::read_volatile(&raw const seed.nic_mac)
    };
    let mac_packed = pack_mac_u64(&nic_mac);
    // SAFETY: `LIVE_TLS_CFG` is mapped `RW- | NX` in Vault Core `2p + 1`'s private `.bss`.
    let tls_cfg = unsafe { (*addr_of_mut!(LIVE_TLS_CFG)).assume_init_mut() };

    let mut ticks: u64 = 0;
    let mut outer_iters: u64 = 0;
    loop {
        outer_iters = outer_iters.wrapping_add(1);
        let mut worked = 0usize;
        let mut spin = 0usize;
        while spin < 2048 {
            let n = poll_pod_vault_inbound_reqs(content, mac_packed);
            if n > 0 {
                worked += n;
                break;
            }
            arch::pause();
            spin += 1;
        }
        buddy_publish_tx_load(0, (worked == 0) as u32);
        if worked == 0 {
            arch::idle_wait();
            ticks = ticks.wrapping_add(1);
        }
        if (worked == 0 && ticks.is_multiple_of(100)) || outer_iters.is_multiple_of(1024) {
            poll_core0_ctrl_vault(tls_cfg);
        }
    }
}

/// Dispatch one `REQ_KIND_TLS13_HS` request for connection `cidx` onto `(free_slot, hs_slot)`.
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn buddy_dispatch_vault_ch_slot(
    bs: &mut BuddyRuntimeState,
    net: &NetState,
    cidx: usize,
    ch_len: usize,
    hs_slot: usize,
    free_slot: usize,
) {
    if cidx >= TLS_POOL_SIZE || hs_slot >= BUDDY_HS_SLOTS || free_slot >= BUDDY_SLOTS {
        return;
    }
    let ch_off = core::hint::black_box(BUDDY_PUB_HS_CH_WIRE_OFF + hs_slot * BUDDY_CH_WIRE_CAP);
    if ch_off > BUDDY_PUB_HS_CH_WIRE_OFF + (BUDDY_HS_SLOTS - 1) * BUDDY_CH_WIRE_CAP {
        return;
    }
    let ch_dst_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(ch_off) as usize;
    // SAFETY: `hs_slot < BUDDY_HS_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB`.
    let staged = unsafe {
        let ch_dst = &mut *(ch_dst_base as *mut [u8; BUDDY_CH_WIRE_CAP]);
        net.stage_slot_vault_ch_req(cidx, ch_len, ch_dst)
    };
    if !staged {
        return;
    }
    let cur_gen = buddy_sync_conn_gen(bs, net, cidx);
    let seq = bs.next_req_seq;
    let req_off =
        core::hint::black_box(BUDDY_PUB_OUT_REQS_OFF + free_slot * size_of::<BuddyReqPub>());
    if req_off > BUDDY_PUB_OUT_REQS_OFF + (BUDDY_SLOTS - 1) * size_of::<BuddyReqPub>() {
        return;
    }
    let req_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(req_off) as usize;
    let now_unix = (net.syn_cookie_epoch as u64) << 6;
    // SAFETY: `free_slot < BUDDY_SLOTS` inside `RW- | NX` `BUDDY_TX_PUB`.
    unsafe {
        let rp = req_base as *mut BuddyReqPub;
        core::ptr::write_volatile(&raw mut (*rp).req_kind, REQ_KIND_TLS13_HS);
        core::ptr::write_volatile(&raw mut (*rp).cipher_suite, 0);
        core::ptr::write_volatile(&raw mut (*rp).hs_slot, hs_slot as u8);
        core::ptr::write_volatile(&raw mut (*rp).max_pt, 0);
        core::ptr::write_volatile(&raw mut (*rp).pt_off, 0);
        core::ptr::write_volatile(&raw mut (*rp).record_seq, 0);
        core::ptr::write_volatile(&raw mut (*rp).now_unix, now_unix);
        core::ptr::write_volatile(&raw mut (*rp).conn_slot, cidx as u16);
        core::ptr::write_volatile(&raw mut (*rp).conn_gen, cur_gen);
        core::ptr::write_volatile(&raw mut (*rp).ch_len, ch_len as u16);
        buddy_atomic_store_release(req_base + BUDDY_REQ_SEQ_OFF, seq);
    }
    bs.next_req_seq = seq.wrapping_add(1).max(1);
    bs.tx_slot_state[free_slot] = BUDDY_SLOT_IN_FLIGHT;
    bs.tx_slot_kind[free_slot] = REQ_KIND_TLS13_HS as u8;
    bs.tx_slot_conn[free_slot] = cidx as u16;
    bs.tx_slot_gen[free_slot] = cur_gen;
    bs.tx_slot_hs_slot[free_slot] = hs_slot as u8;
    bs.tx_slot_ch_len[free_slot] = ch_len as u16;
    bs.tx_slot_seq[free_slot] = seq;
    bs.tx_slot_out_len[free_slot] = 0;
    bs.tx_slot_status[free_slot] = 0;
    bs.tx_hs_slot_owner[hs_slot] = free_slot as u8;
    bs.conn_hs_pending[cidx] = free_slot as u8;
}

/// Dispatch one `REQ_KIND_SEAL_NST` request for connection `cidx` onto `(free_slot, hs_slot)`.
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn buddy_dispatch_vault_nst_slot(
    bs: &mut BuddyRuntimeState,
    net: &NetState,
    cidx: usize,
    fin_len: usize,
    hs_slot: usize,
    free_slot: usize,
) {
    if cidx >= TLS_POOL_SIZE || hs_slot >= BUDDY_HS_SLOTS || free_slot >= BUDDY_SLOTS {
        return;
    }
    let ch_off = core::hint::black_box(BUDDY_PUB_HS_CH_WIRE_OFF + hs_slot * BUDDY_CH_WIRE_CAP);
    if ch_off > BUDDY_PUB_HS_CH_WIRE_OFF + (BUDDY_HS_SLOTS - 1) * BUDDY_CH_WIRE_CAP {
        return;
    }
    let req_off =
        core::hint::black_box(BUDDY_PUB_OUT_REQS_OFF + free_slot * size_of::<BuddyReqPub>());
    if req_off > BUDDY_PUB_OUT_REQS_OFF + (BUDDY_SLOTS - 1) * size_of::<BuddyReqPub>() {
        return;
    }
    let cur_gen = buddy_sync_conn_gen(bs, net, cidx);
    let seq = bs.next_req_seq;
    let ch_dst_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(ch_off) as usize;
    let req_base = (uws_mmu::BUDDY_TX_PUB_VMA as *mut u8).wrapping_add(req_off) as usize;
    // SAFETY: `free_slot < BUDDY_SLOTS` and `hs_slot in 0..2` inside `RW- | NX` `BUDDY_TX_{PUB,SEC}`.
    let staged = unsafe {
        let req_dst = &mut *(req_base as *mut BuddyReqPub);
        let wire_dst = &mut *(ch_dst_base as *mut [u8; BUDDY_CH_WIRE_CAP]);
        if hs_slot == 0 {
            let sec_dst = &mut *((uws_mmu::BUDDY_TX_SEC_VMA + BUDDY_SEC_NST_SECRETS_OFF)
                as *mut BuddyNstReqSecrets);
            net.stage_slot_vault_nst_req(cidx, fin_len, cur_gen, 0, req_dst, wire_dst, sec_dst)
        } else {
            let sec_dst = &mut *((uws_mmu::BUDDY_TX_SEC_VMA
                + BUDDY_SEC_NST_SECRETS_OFF
                + size_of::<BuddyNstReqSecrets>())
                as *mut BuddyNstReqSecrets);
            net.stage_slot_vault_nst_req(cidx, fin_len, cur_gen, 1, req_dst, wire_dst, sec_dst)
        }
    };
    if !staged {
        return;
    }
    // SAFETY: `req_base` is inside `RW- | NX` `BUDDY_TX_PUB`.
    unsafe {
        buddy_atomic_store_release(req_base + BUDDY_REQ_SEQ_OFF, seq);
    }
    bs.next_req_seq = seq.wrapping_add(1).max(1);
    bs.tx_slot_state[free_slot] = BUDDY_SLOT_IN_FLIGHT;
    bs.tx_slot_kind[free_slot] = REQ_KIND_SEAL_NST as u8;
    bs.tx_slot_conn[free_slot] = cidx as u16;
    bs.tx_slot_gen[free_slot] = cur_gen;
    bs.tx_slot_hs_slot[free_slot] = hs_slot as u8;
    bs.tx_slot_ch_len[free_slot] = fin_len as u16;
    bs.tx_slot_seq[free_slot] = seq;
    bs.tx_slot_out_len[free_slot] = 0;
    bs.tx_slot_status[free_slot] = 0;
    bs.tx_hs_slot_owner[hs_slot] = free_slot as u8;
    bs.conn_hs_pending[cidx] = free_slot as u8;
}

/// Frontend Core `2p` vault request dispatcher: scans active TLS slots for ready `ClientHello`
/// (`REQ_KIND_TLS13_HS`) or `ClientFinished` (`REQ_KIND_SEAL_NST`) records and dispatches them
/// to Vault Core `2p + 1` whenever a `(hs_slot, buddy_slot)` pair is free.
/// @ct_contract(name = "FrontendDispatchVaultReqs", m3, layer = L1, dae(net), globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn buddy_dispatch_pending_vault_reqs(net: &NetState) {
    if !buddy_slabs_active() {
        return;
    }
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    let mut hi_chk = 0usize;
    while hi_chk < BUDDY_HS_SLOTS {
        let s = bs.tx_hs_slot_owner[hi_chk] as usize;
        if s < BUDDY_SLOTS {
            let cidx = (bs.tx_slot_conn[s] as usize) & (TLS_POOL_SIZE - 1);
            let cur_gen = buddy_sync_conn_gen(bs, net, cidx);
            if cur_gen != bs.tx_slot_gen[s] && bs.conn_hs_pending[cidx] == s as u8 {
                bs.conn_hs_pending[cidx] = BUDDY_NO_HINT;
            }
        }
        hi_chk += 1;
    }
    let lo = net.active_lo;
    let hi = net.active_hi;
    if lo == 0 && hi == 0 {
        return;
    }
    let mut half = 0usize;
    while half < 2 {
        let mask = if half == 0 { lo } else { hi };
        if mask != 0 {
            let base = half * 64;
            let mut bit = 0usize;
            while bit < 64 {
                if ((mask >> (bit as u64)) & 1u64) != 0 {
                    let cidx = base + bit;
                    if bs.conn_hs_pending[cidx] == BUDDY_NO_HINT {
                        let (req_kind, rec_len) = net.peek_slot_pending_vault_req(cidx);
                        if req_kind != REQ_KIND_NONE {
                            let mut hs_slot = BUDDY_HS_SLOTS;
                            let mut h = 0usize;
                            while h < BUDDY_HS_SLOTS {
                                if bs.tx_hs_slot_owner[h] == BUDDY_NO_HINT {
                                    hs_slot = h;
                                    break;
                                }
                                h += 1;
                            }
                            if hs_slot >= BUDDY_HS_SLOTS {
                                return;
                            }
                            let free_slot = buddy_find_free_slot(bs);
                            if free_slot >= BUDDY_SLOTS {
                                return;
                            }
                            if req_kind == REQ_KIND_TLS13_HS {
                                buddy_dispatch_vault_ch_slot(
                                    bs, net, cidx, rec_len, hs_slot, free_slot,
                                );
                            } else if req_kind == REQ_KIND_SEAL_NST {
                                buddy_dispatch_vault_nst_slot(
                                    bs, net, cidx, rec_len, hs_slot, free_slot,
                                );
                            }
                        }
                    }
                }
                bit += 1;
            }
        }
        half += 1;
    }
}

/// Frontend Core `2p` installer for one completed vault response slot (`REQ_KIND_TLS13_HS` or
/// `REQ_KIND_SEAL_NST`), touching ZERO bytes of `LIVE_TLS_CFG`!
/// @ct_contract(name = "FrontendInstallVaultRespSlot", m3, layer = L0, nic, dae(net), content, range(s = 0..=15), globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn buddy_install_vault_resp_slot(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    s: usize,
) {
    let s = core::hint::black_box(s);
    if s >= BUDDY_SLOTS {
        return;
    }
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &mut *addr_of_mut!(LIVE_BUDDY_STATE) };
    if bs.tx_slot_state[s] != BUDDY_SLOT_READY {
        return;
    }
    let kind = bs.tx_slot_kind[s];
    if kind != REQ_KIND_TLS13_HS as u8 && kind != REQ_KIND_SEAL_NST as u8 {
        return;
    }
    let cidx = (bs.tx_slot_conn[s] as usize) & (TLS_POOL_SIZE - 1);
    let hs_slot = core::hint::black_box(bs.tx_slot_hs_slot[s] as usize);
    let rec_len = bs.tx_slot_ch_len[s] as usize;
    let out_len = core::hint::black_box(bs.tx_slot_out_len[s] as usize);
    let status = bs.tx_slot_status[s];
    let seq = bs.tx_slot_seq[s];
    let cur_gen = buddy_sync_conn_gen(bs, net, cidx);
    if hs_slot < BUDDY_HS_SLOTS
        && bs.tx_slot_gen[s] == cur_gen
        && bs.conn_hs_pending[cidx] == s as u8
    {
        let mut need_rst = false;
        if kind == REQ_KIND_TLS13_HS as u8 {
            if status == BUDDY_STATUS_OK && out_len >= 7 && out_len <= TLS_HS_CAP {
                let ct_base = uws_mmu::BUDDY_RX_CT_VMA + s * BUDDY_CT_SLOT_BYTES;
                let sec_base = uws_mmu::BUDDY_RX_SEC_VMA
                    + BUDDY_SEC_HS_SECRETS_OFF
                    + hs_slot * size_of::<BuddyHsSecrets>();
                let res_bits = bs.tx_slot_resumed[s];
                let resumed = (res_bits & 1u8) != 0;
                let has_ov = (res_bits & 2u8) != 0;
                // SAFETY: `s < BUDDY_SLOTS`, `out_len <= TLS_HS_CAP`, `hs_slot < BUDDY_HS_SLOTS`.
                let installed = unsafe {
                    let flight_slice = core::slice::from_raw_parts(ct_base as *const u8, out_len);
                    let sec_ref = &*(sec_base as *const BuddyHsSecrets);
                    net.install_buddy_hs_result_no_vault(
                        cidx,
                        rec_len,
                        out_len,
                        flight_slice,
                        bs.tx_slot_cipher_suite[s],
                        bs.tx_slot_t_buf_len[s] as usize,
                        bs.tx_slot_t_total_bytes[s],
                        resumed,
                        has_ov,
                        sec_ref,
                    )
                };
                if installed {
                    let (_, new_tx_sent, new_seq_base) = net.slot_conn_snapshot(cidx);
                    bs.conn_last_tx_sent[cidx] = new_tx_sent;
                    bs.conn_last_seq_base[cidx] = new_seq_base;
                } else {
                    need_rst = true;
                }
            } else {
                need_rst = true;
            }
        } else {
            // `REQ_KIND_SEAL_NST`
            let ct_base = uws_mmu::BUDDY_RX_CT_VMA + s * BUDDY_CT_SLOT_BYTES;
            let nst_ok = status == BUDDY_STATUS_OK && (out_len == 0 || out_len == 117);
            let has_nst = nst_ok && out_len == 117;
            // SAFETY: `s < BUDDY_SLOTS` and `117 < BUDDY_CT_SLOT_BYTES` (`20,480 B`).
            let nst_arr = unsafe { &*(ct_base as *const [u8; 117]) };
            let installed =
                net.install_buddy_nst_result(cidx, content, rec_len, nst_ok, has_nst, nst_arr);
            if installed {
                let (_, new_tx_sent, new_seq_base) = net.slot_conn_snapshot(cidx);
                bs.conn_last_tx_sent[cidx] = new_tx_sent;
                bs.conn_last_seq_base[cidx] = new_seq_base;
            } else {
                need_rst = true;
            }
        }
        if need_rst && let Some(tx_slot) = nic.acquire_tx_slot() {
            // SAFETY: `tx_slot` is free from `acquire_tx_slot()`.
            let tx_slice = unsafe { nic.tx_slot_payload_mut(tx_slot) };
            if let Some(n) = net.close_slot_with_rst(cidx, tx_slice)
                && n <= tx_slice.len()
            {
                let meta = net.last_tx_meta;
                nic.commit_tx_slot(tx_slot, n, meta);
            }
        }
    }
    if hs_slot < BUDDY_HS_SLOTS && bs.tx_hs_slot_owner[hs_slot] == s as u8 {
        bs.tx_hs_slot_owner[hs_slot] = BUDDY_NO_HINT;
    }
    if bs.conn_hs_pending[cidx] == s as u8 {
        bs.conn_hs_pending[cidx] = BUDDY_NO_HINT;
    }
    bs.tx_slot_kind[s] = REQ_KIND_SEAL_APP_RECORD as u8;
    bs.tx_slot_state[s] = BUDDY_SLOT_FREE;
    buddy_release_free_seq(s, seq);
}

/// Frontend Core `2p` vault response installer loop (`REQ_KIND_TLS13_HS` & `REQ_KIND_SEAL_NST`).
/// @ct_contract(name = "FrontendInstallVaultResps", m3, layer = L1, nic, dae(net), content, globals(LIVE_NET, BUDDY_SLABS_ACTIVE, LIVE_BUDDY_STATE))
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn buddy_install_ready_vault_resps(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
) {
    if !buddy_slabs_active() {
        return;
    }
    harvest_buddy_tx_completions(nic, net);
    let mut s = 0usize;
    while s < BUDDY_SLOTS {
        buddy_install_vault_resp_slot(nic, net, content, s);
        s += 1;
    }
}

/// Return `true` iff any `REQ_KIND_TLS13_HS` or `REQ_KIND_SEAL_NST` request is currently
/// in-flight or ready on this Frontend Core so we poll Vault Core without sleeping 1 ms.
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn buddy_has_inflight_vault_req() -> bool {
    if !buddy_slabs_active() {
        return false;
    }
    // SAFETY: per-core private `.bss` `LIVE_BUDDY_STATE`.
    let bs = unsafe { &*addr_of_mut!(LIVE_BUDDY_STATE) };
    let mut hi = 0usize;
    while hi < BUDDY_HS_SLOTS {
        if bs.tx_hs_slot_owner[hi] != BUDDY_NO_HINT {
            return true;
        }
        hi += 1;
    }
    false
}

/// Frontend Core `2p` RX/TX pump (ZERO `LIVE_TLS_CFG` access!).
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn drain_rx_and_tx_frontend(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
) -> u64 {
    buddy_install_ready_vault_resps(nic, net, content);
    let mut got_any: u64 = 0;
    let mut staged_since_flush: usize = 0;
    let mut rx_buf = [0u8; uws_net::VIRTIO_BUF_CAPACITY];
    for _ in 0..64usize {
        if !nic.ensure_free_tx_slots(MIN_TX_SLOTS_FOR_OP) {
            break;
        }
        let (had, frame_len) = nic.pop_rx_frame(&mut rx_buf);
        if had == 0 {
            break;
        }
        got_any = 1;
        let frame_len = core::hint::black_box(frame_len);
        if frame_len > 0
            && frame_len <= uws_net::VIRTIO_BUF_CAPACITY
            && let Some(slot) = nic.acquire_tx_slot()
        {
            // SAFETY: `slot` is free from `acquire_tx_slot()`.
            let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
            let reply_len =
                net.handle_frame_https_no_vault(content, &rx_buf[..frame_len], tx_slice);
            if let Some(n) = reply_len
                && n <= tx_slice.len()
            {
                let meta = net.last_tx_meta;
                nic.commit_tx_slot(slot, n, meta);
                staged_since_flush += 1;
                if staged_since_flush >= 16 {
                    nic.flush_tx();
                    staged_since_flush = 0;
                }
            }
            crate::arch::zeroize_bytes(&mut rx_buf[..frame_len]);
        }
        buddy_install_ready_vault_resps(nic, net, content);
        buddy_dispatch_pending_vault_reqs(net);
        for _ in 0..4usize {
            if !nic.ensure_free_tx_slots(MIN_TX_SLOTS_FOR_OP) {
                break;
            }
            let Some(slot) = nic.acquire_tx_slot() else {
                break;
            };
            // SAFETY: `slot` is free from `acquire_tx_slot()`.
            let tx_slice = unsafe { nic.tx_slot_payload_mut(slot) };
            let Some(n) = net.poll_tcp_tx(content, tx_slice) else {
                break;
            };
            if n <= tx_slice.len() {
                let meta = net.last_tx_meta;
                nic.commit_tx_slot(slot, n, meta);
                staged_since_flush += 1;
                if staged_since_flush >= 16 {
                    nic.flush_tx();
                    staged_since_flush = 0;
                }
            } else {
                break;
            }
        }
    }
    buddy_dispatch_pending_vault_reqs(net);
    buddy_install_ready_vault_resps(nic, net, content);
    drain_tx_after_rx(nic, net, content, staged_since_flush);
    nic.flush_tx();
    nic.flush_rx_notify();
    got_any
}

/// Frontend Core 0 control-plane publisher: computes `stek_epoch = now_unix / 21_600` directly
/// from public `now_unix` with ZERO `LIVE_TLS_CFG` access!
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn publish_core0_ctrl_frontend(net: &NetState, now_unix: u64, ticks: u64) {
    if !CORE0_CTRL_ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    // SAFETY: `CORE0_CTRL_WRITE_BASE` is mapped `RW- | NX` on Core 0.
    unsafe {
        let page = &*(uws_mmu::CORE0_CTRL_WRITE_BASE as *const crate::acpi::Core0CtrlPage);
        let base = uws_mmu::CORE0_CTRL_WRITE_BASE as *mut crate::acpi::Core0CtrlPage;
        let seq = page.seq.load(Ordering::Relaxed);
        page.seq.store(seq.wrapping_add(1), Ordering::Release);
        compiler_fence(Ordering::Release);
        core::ptr::write_volatile(&raw mut (*base).unix_secs, now_unix);
        core::ptr::write_volatile(&raw mut (*base).uptime_ms, ticks);
        core::ptr::write_volatile(&raw mut (*base).stek_epoch, now_unix / 21_600);
        core::ptr::write_volatile(&raw mut (*base).syn_cookie_epoch, net.syn_cookie_epoch);
        core::ptr::write_volatile(&raw mut (*base).ip, net.ip);
        core::ptr::write_volatile(&raw mut (*base).subnet_mask, net.subnet_mask);
        core::ptr::write_volatile(&raw mut (*base).router, net.router);
        core::ptr::write_volatile(&raw mut (*base).router_mac, net.router_mac);
        core::ptr::write_volatile(
            &raw mut (*base).router_mac_known,
            net.router_mac_known as u8,
        );
        core::ptr::write_volatile(&raw mut (*base).phase, net.phase);
        core::ptr::write_volatile(&raw mut (*base).ipv6_addr, net.ipv6.addr);
        core::ptr::write_volatile(&raw mut (*base).ipv6_router_ll, net.ipv6.router_ll);
        core::ptr::write_volatile(&raw mut (*base).ipv6_router_mac, net.ipv6.router_mac);
        core::ptr::write_volatile(&raw mut (*base).ipv6_prefix_len, net.ipv6.prefix_len);
        let v6_flags = (net.ipv6.addr_valid as u8) | ((net.ipv6.router_known as u8) << 1);
        core::ptr::write_volatile(&raw mut (*base).ipv6_flags, v6_flags);
        core::ptr::write_volatile(&raw mut (*base).ipv6_phase, net.ipv6.phase);
        compiler_fence(Ordering::Release);
        page.seq.store(seq.wrapping_add(2), Ordering::Release);
    }
}

/// Frontend AP (`2p`, `p >= 1`) wait-free seqlock reader syncing ONLY `LIVE_NET` addressing
/// and `syn_cookie_epoch` from `CORE0_CTRL_READ_BASE` (ZERO `LIVE_TLS_CFG` access!).
#[cfg(feature = "pod-vault")]
#[inline(never)]
fn poll_core0_ctrl_frontend(net: &mut NetState) {
    if !CORE0_CTRL_ACTIVE.load(Ordering::Relaxed) {
        return;
    }
    // SAFETY: `CORE0_CTRL_READ_BASE` is mapped `R-- | NX`.
    unsafe {
        let page = &*(uws_mmu::CORE0_CTRL_READ_BASE as *const crate::acpi::Core0CtrlPage);
        let base = uws_mmu::CORE0_CTRL_READ_BASE as *const crate::acpi::Core0CtrlPage;
        for _ in 0..4 {
            let s1 = page.seq.load(Ordering::Acquire);
            if (s1 & 1) != 0 {
                arch::pause();
                continue;
            }
            compiler_fence(Ordering::Acquire);
            let syn_cookie_epoch = core::ptr::read_volatile(&raw const (*base).syn_cookie_epoch);
            let ip = core::ptr::read_volatile(&raw const (*base).ip);
            let subnet_mask = core::ptr::read_volatile(&raw const (*base).subnet_mask);
            let router = core::ptr::read_volatile(&raw const (*base).router);
            let router_mac = core::ptr::read_volatile(&raw const (*base).router_mac);
            let router_mac_known =
                core::ptr::read_volatile(&raw const (*base).router_mac_known) != 0;
            let phase = core::ptr::read_volatile(&raw const (*base).phase);
            let ipv6_addr = core::ptr::read_volatile(&raw const (*base).ipv6_addr);
            let ipv6_router_ll = core::ptr::read_volatile(&raw const (*base).ipv6_router_ll);
            let ipv6_router_mac = core::ptr::read_volatile(&raw const (*base).ipv6_router_mac);
            let ipv6_prefix_len = core::ptr::read_volatile(&raw const (*base).ipv6_prefix_len);
            let ipv6_flags = core::ptr::read_volatile(&raw const (*base).ipv6_flags);
            let ipv6_phase = core::ptr::read_volatile(&raw const (*base).ipv6_phase);
            compiler_fence(Ordering::Acquire);
            let s2 = page.seq.load(Ordering::Acquire);
            if s1 == s2 && s1 != 0 {
                net.apply_ctrl_snapshot(
                    syn_cookie_epoch,
                    ip,
                    subnet_mask,
                    router,
                    router_mac,
                    router_mac_known,
                    phase,
                    ipv6_addr,
                    ipv6_router_ll,
                    ipv6_router_mac,
                    ipv6_prefix_len,
                    ipv6_flags,
                    ipv6_phase,
                );
                break;
            }
        }
    }
}

#[cfg(feature = "pod-vault")]
#[inline(never)]
fn serve_loop_step_heartbeat_frontend(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    not_after_unix: u64,
    now_unix: u64,
    last_hb_unix: u64,
) -> u64 {
    if now_unix.saturating_sub(last_hb_unix) >= 120 {
        client::gcp_send_heartbeat_frontend(nic, net, content, not_after_unix);
        return now_unix;
    }
    last_hb_unix
}

/// Root A (`--features pod-vault`): steady-state Frontend Core `2p` serve loop.
/// `LIVE_TLS_CFG + 0x2000` (`LongTermKeyVault`) is UNMAPPED in `CR3[2p]`!
/// Dispatches ALL `ClientHello` (`REQ_KIND_TLS13_HS`), `ClientFinished` (`REQ_KIND_SEAL_NST`),
/// and pipelined bulk record striping (`REQ_KIND_SEAL_APP_RECORD`) to Vault Core `2p + 1`.
#[cfg(feature = "pod-vault")]
#[inline(never)]
pub(crate) extern "C" fn frontend_serve_loop(
    nic: &mut VirtioNet,
    content: &Content<'static>,
    not_after_unix: u64,
) -> ! {
    let mut tx_frame = [0u8; MIN_TX_BUF_LEN];
    // SAFETY: `boot_phase` initialized `LIVE_NET` in `.bss`; `LIVE_TLS_CFG` is NEVER touched here!
    let net = unsafe { &mut (*addr_of_mut!(LIVE_NET)).inner };

    let mut flags: u64 = 0;
    #[cfg(any(feature = "qemu-exit", feature = "verbose-serial"))]
    let mut verbose_last_counts = [0u64; 3];
    let mut ticks: u64 = 0;
    let mut outer_iters: u64 = 0;
    let now_u = arch::unix_time_secs();
    let mut last_hb_unix: u64 = now_u;
    let mut last_retransmit_unix: u64 = now_u;
    let mut last_dhcp_bound_unix: u64 = now_u;
    let mut last_dhcp_renew_tx_unix: u64 = 0;
    let mut last_dhcp_lease_gen: u64 = net.dhcp_lease_gen as u64;
    let mut last_dhcpv6_bound_unix: u64 = now_u;
    let mut last_dhcpv6_renew_tx_unix: u64 = 0;
    let mut last_dhcpv6_lease_gen: u64 = net.ipv6.lease_gen as u64;

    loop {
        outer_iters = outer_iters.wrapping_add(1);
        let worked = drain_rx_and_tx_frontend(nic, net, content);
        let vault_busy = buddy_has_inflight_vault_req();
        buddy_publish_net_tx_load(net, (worked == 0 && !vault_busy) as u32);

        if net.core_id == 0 {
            flags = serve_loop_step_ping(nic, net, &mut tx_frame, flags);
        }

        #[cfg(any(feature = "qemu-exit", feature = "verbose-serial"))]
        serve_loop_log_verbose(net, &mut verbose_last_counts);

        let is_idle = worked == 0 && !vault_busy && net.peek_next_tx_slot().is_none();
        if is_idle {
            nic.idle_wait();
            ticks = ticks.wrapping_add(1);
            if net.core_id == 0 {
                handle_idle_tick(nic, net, content, &mut tx_frame, ticks);
            } else if ticks.is_multiple_of(500) {
                poll_retransmit_and_tx(nic, net, content);
            }
        } else if worked == 0 && vault_busy {
            arch::pause();
        }

        if net.core_id > 0 {
            if (is_idle && ticks.is_multiple_of(100)) || outer_iters.is_multiple_of(1024) {
                poll_core0_ctrl_frontend(net);
            }
            continue;
        }

        if (is_idle && ticks.is_multiple_of(1000)) || outer_iters.is_multiple_of(4096) {
            let now_unix = read_utc_and_update_syn_epoch(net);
            if now_unix > 0 {
                if (!is_idle || !ticks.is_multiple_of(500)) && now_unix != last_retransmit_unix {
                    poll_retransmit_and_tx(nic, net, content);
                    last_retransmit_unix = now_unix;
                } else if is_idle && ticks.is_multiple_of(500) {
                    last_retransmit_unix = now_unix;
                }
                last_dhcp_lease_gen = serve_loop_step_dhcp(
                    nic,
                    net,
                    &mut tx_frame,
                    now_unix,
                    &mut last_dhcp_bound_unix,
                    &mut last_dhcp_renew_tx_unix,
                    last_dhcp_lease_gen,
                );
                last_dhcpv6_lease_gen = serve_loop_step_dhcpv6(
                    nic,
                    net,
                    &mut tx_frame,
                    now_unix,
                    &mut last_dhcpv6_bound_unix,
                    &mut last_dhcpv6_renew_tx_unix,
                    last_dhcpv6_lease_gen,
                );
                publish_core0_ctrl_frontend(net, now_unix, ticks);
                last_hb_unix = serve_loop_step_heartbeat_frontend(
                    nic,
                    net,
                    content,
                    not_after_unix,
                    now_unix,
                    last_hb_unix,
                );
            } else if !is_idle && outer_iters.is_multiple_of(65_536) {
                poll_retransmit_and_tx(nic, net, content);
            }
        }
    }
}
