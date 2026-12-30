//! Steady-state network serving, DHCP/ARP boot phase, and live secret lifecycle.

use core::mem::MaybeUninit;
use core::ptr::addr_of_mut;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering, compiler_fence};

use uws_content_format::Content;
use uws_net::{
    IPV6_PHASE_BOUND, MIN_TX_BUF_LEN, NetState, PHASE_BOUND, TLS_POOL_SIZE, TlsServerConfig,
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

/// Live server TLS configuration and TCP/TLS connection pool in `.bss` so
/// CPU exception handlers (`0..31`) and `panic!` can deterministically scrub
/// all private keys, session traffic keys, and origin tokens before resetting.
static mut LIVE_TLS_CFG: MaybeUninit<TlsServerConfig> = MaybeUninit::zeroed();
pub(crate) static mut LIVE_NET: NetState = NetState::zeroed();
pub(crate) static mut LIVE_DRBG: uws_tls::drbg::FastKeyErasureDrbg =
    uws_tls::drbg::FastKeyErasureDrbg::zeroed();
static LAST_TLS_HANDSHAKES_STARTED: AtomicU64 = AtomicU64::new(0);
static EPHEMERAL_RNG_COUNTER: AtomicU64 = AtomicU64::new(5);
static CORE0_CTRL_ACTIVE: AtomicBool = AtomicBool::new(false);

pub(crate) fn set_core0_ctrl_active(active: bool) {
    CORE0_CTRL_ACTIVE.store(active, Ordering::Relaxed);
}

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
        tls_cfg
            .vault
            .set_x25519_priv(uws_tls::Secret::new(x25519_priv));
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
#[inline(never)]
pub fn scrub_live_secrets() {
    // SAFETY: called from diverging (`-> !`) panic/exception paths (or post-self-test cleanup)
    // with interrupts disabled; raw-pointer `write_volatile` byte loops avoid creating aliasing
    // `&mut` references to `LIVE_NET`, `LIVE_TLS_CFG`, or `LIVE_DRBG` if an exception interrupted
    // live borrows, and scrub each M2/M3 static region within its own bounds.
    unsafe {
        let isn_ptr = addr_of_mut!(LIVE_NET.isn_secret).cast::<u8>();
        let mut k = 0usize;
        while k < 32 {
            core::ptr::write_volatile(isn_ptr.add(k), 0);
            k += 1;
        }
        let tls_ptr = addr_of_mut!(LIVE_NET.tls).cast::<u8>();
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
        let net = &mut *addr_of_mut!(LIVE_NET);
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
        let tls_ptr = addr_of_mut!(LIVE_NET.tls).cast::<u8>();
        let mut i = 0usize;
        while i < size_of::<[uws_net::TlsTcpConn; uws_net::TLS_POOL_SIZE]>() {
            core::ptr::write_volatile(tls_ptr.add(i), 0);
            i += 1;
        }
        let net = &mut *addr_of_mut!(LIVE_NET);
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

#[inline(never)]
fn drain_rx_and_tx(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
) -> u64 {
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
            if let Some(slot) = nic.acquire_tx_slot() {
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
    last_dhcp_lease_gen: &mut u8,
) {
    if net.dhcp_lease_gen != *last_dhcp_lease_gen {
        *last_dhcp_lease_gen = net.dhcp_lease_gen;
        *last_dhcp_bound_unix = now_unix;
        *last_dhcp_renew_tx_unix = 0;
        return;
    }
    let lease_secs = net.dhcp_lease_secs;
    if lease_secs == 0 || lease_secs == u32::MAX {
        return;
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
}

#[inline(never)]
fn serve_loop_step_dhcpv6(
    nic: &mut VirtioNet,
    net: &mut NetState,
    tx_frame: &mut [u8; MIN_TX_BUF_LEN],
    now_unix: u64,
    last_dhcpv6_bound_unix: &mut u64,
    last_dhcpv6_renew_tx_unix: &mut u64,
    last_dhcpv6_lease_gen: &mut u8,
) {
    if net.ipv6.lease_gen != *last_dhcpv6_lease_gen {
        *last_dhcpv6_lease_gen = net.ipv6.lease_gen;
        *last_dhcpv6_bound_unix = now_unix;
        *last_dhcpv6_renew_tx_unix = 0;
        return;
    }
    if net.ipv6.phase != IPV6_PHASE_BOUND || !net.ipv6.addr_valid {
        return;
    }
    let valid_secs = net.ipv6.valid_secs;
    let age = now_unix.saturating_sub(*last_dhcpv6_bound_unix);
    if valid_secs != 0 && valid_secs != u32::MAX && age >= valid_secs as u64 {
        net.expire_ipv6_lease();
        *last_dhcpv6_renew_tx_unix = 0;
        return;
    }
    let t1 = net.ipv6.t1_secs;
    if t1 == 0 || t1 == u32::MAX {
        return;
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
        tls_cfg
            .vault
            .set_x25519_priv(uws_tls::Secret::new(x25519_priv));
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
            &mut *addr_of_mut!(LIVE_NET),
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
            &mut *addr_of_mut!(LIVE_NET),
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
    let mut last_dhcp_lease_gen: u8 = net.dhcp_lease_gen;
    let mut last_dhcpv6_bound_unix: u64 = now_u;
    let mut last_dhcpv6_renew_tx_unix: u64 = 0;
    let mut last_dhcpv6_lease_gen: u8 = net.ipv6.lease_gen;

    loop {
        outer_iters = outer_iters.wrapping_add(1);
        let got_any = drain_rx_and_tx(nic, net, content, tls_cfg) != 0;

        if net.core_id == 0 {
            flags = serve_loop_step_ping(nic, net, &mut tx_frame, flags);
        }

        #[cfg(any(feature = "qemu-exit", feature = "verbose-serial"))]
        serve_loop_log_verbose(net, &mut verbose_last_counts);

        if !got_any {
            nic.idle_wait();
            ticks = ticks.wrapping_add(1);
            if net.core_id == 0 {
                handle_idle_tick(nic, net, content, &mut tx_frame, ticks);
            } else if ticks.is_multiple_of(500) {
                poll_retransmit_and_tx(nic, net, content);
            }
        }

        if net.core_id > 0 {
            if (!got_any && ticks.is_multiple_of(100)) || outer_iters.is_multiple_of(1024) {
                poll_core0_ctrl_ap(net, tls_cfg);
            }
            continue;
        }

        if (!got_any && ticks.is_multiple_of(1000)) || outer_iters.is_multiple_of(4096) {
            let now_unix = read_utc_and_update_syn_epoch(net);
            if now_unix > 0 {
                if (got_any || !ticks.is_multiple_of(500)) && now_unix != last_retransmit_unix {
                    poll_retransmit_and_tx(nic, net, content);
                    last_retransmit_unix = now_unix;
                } else if !got_any && ticks.is_multiple_of(500) {
                    last_retransmit_unix = now_unix;
                }
                serve_loop_step_stek(tls_cfg, now_unix);
                serve_loop_step_dhcp(
                    nic,
                    net,
                    &mut tx_frame,
                    now_unix,
                    &mut last_dhcp_bound_unix,
                    &mut last_dhcp_renew_tx_unix,
                    &mut last_dhcp_lease_gen,
                );
                serve_loop_step_dhcpv6(
                    nic,
                    net,
                    &mut tx_frame,
                    now_unix,
                    &mut last_dhcpv6_bound_unix,
                    &mut last_dhcpv6_renew_tx_unix,
                    &mut last_dhcpv6_lease_gen,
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
            } else if got_any && outer_iters.is_multiple_of(65_536) {
                poll_retransmit_and_tx(nic, net, content);
            }
        }
    }
}

#[inline(never)]
pub(crate) extern "C" fn run_network(nic: &mut VirtioNet, content: &Content<'static>) -> ! {
    let not_after_unix = boot_phase(nic, content);
    serve_loop(nic, content, not_after_unix)
}
