//! Outbound UDP DNS, TCP, HTTP/1.1, and TLS 1.3 client driver:
//! - GCE Metadata Server (`169.254.169.254:80`): OAuth2 bearer token & timestamped guest-attribute heartbeat.
//! - GCP Secret Manager (`secretmanager.googleapis.com:443`): `uws-tls` `UWSTLS02` secret bundle fetch at boot.

mod dns;
mod http;
mod secret_manager;
mod tls;

use core::sync::atomic::{AtomicU64, Ordering};

use uws_net::NetState;

pub use dns::resolve_dns_a;
pub use http::http_plain_exchange;
#[cfg(feature = "pod-vault")]
pub use http::http_plain_exchange_frontend;
pub use secret_manager::gcp_boot_sync;
#[cfg(not(feature = "pod-vault"))]
pub use secret_manager::gcp_send_heartbeat;
#[cfg(feature = "pod-vault")]
pub use secret_manager::gcp_send_heartbeat_frontend;
pub use tls::https_tls13_exchange;

const METADATA_IP: [u8; 4] = [169, 254, 169, 254];
const GCP_PROJECT_CONFIGURED: bool = match option_env!("UWS_GCP_PROJECT") {
    Some(s) => !s.is_empty(),
    None => false,
};
const GCP_PROJECT_ID: &[u8] = match option_env!("UWS_GCP_PROJECT") {
    Some(s) if !s.is_empty() => s.as_bytes(),
    _ => b"local-qemu-unset",
};
const GCP_SECRET_ID: &[u8] = match option_env!("UWS_TLS_SECRET") {
    Some(s) => s.as_bytes(),
    None => b"uws-tls",
};
const EXPECTED_DOMAIN: &[u8] = match option_env!("UWS_DOMAIN") {
    Some(s) if !s.is_empty() => s.as_bytes(),
    _ => b"uws.local",
};
const _: () = assert!(!GCP_PROJECT_ID.is_empty() && GCP_PROJECT_ID.len() <= 64);
const _: () = assert!(!GCP_SECRET_ID.is_empty() && GCP_SECRET_ID.len() <= 64);
const _: () = assert!(
    !GCP_PROJECT_CONFIGURED
        || match option_env!("UWS_DOMAIN") {
            Some(s) => !s.is_empty(),
            None => false,
        },
    "UWS_DOMAIN must be explicitly set and non-empty when UWS_GCP_PROJECT is set"
);
const _: () = assert!(!EXPECTED_DOMAIN.is_empty() && EXPECTED_DOMAIN.len() <= 253);
const ACME_STAGING_MODE: bool = match option_env!("UWS_ACME_STAGING") {
    Some(s) => matches!(s.as_bytes(), b"1"),
    None => false,
};
#[cfg(not(feature = "local-stub-endpoints"))]
const SM_API_HOST: &[u8] = b"secretmanager.googleapis.com";
#[cfg(feature = "local-stub-endpoints")]
const SM_API_HOST: &[u8] = b"uws.test";

static OUTBOUND_RNG_SEQ: AtomicU64 = AtomicU64::new(1);

fn secret_id_str() -> &'static str {
    core::str::from_utf8(GCP_SECRET_ID).unwrap_or("uws-tls")
}

/// Draw fresh CSPRNG values for outbound DNS TX IDs (`1..=65535`), ephemeral UDP/TCP
/// source ports (`49152..=65534`), and RFC 6528 outbound TCP initial sequence numbers.
fn next_outbound_random(net: &NetState, tag: &[u8; 8]) -> (u16, u16, u32) {
    let ent = crate::serve::drbg_public_32(tag, &net.mac);
    let raw_id = u16::from_le_bytes([ent[0], ent[1]]);
    let tx_id = if raw_id == 0 { 1 } else { raw_id };
    let raw_port = u16::from_le_bytes([ent[2], ent[3]]);
    let eph_port = 49152u16 + (raw_port % 16383);
    let iss = u32::from_le_bytes([ent[4], ent[5], ent[6], ent[7]]);
    (tx_id, eph_port, iss)
}

/// Copies `src` into `dst[dst_off..dst_off + src.len()]` when in bounds.
/// Marked `#[inline(never)]` so callers passing a local stack array (`&mut [u8; N]`) bind a
/// constant-offset/constant-length `BufferRw` subrange instead of triggering a dynamic-offset
/// `StackFrame` prefix wipe in `memcpy`.
#[inline(never)]
fn copy_into_slice_at(dst: &mut [u8], dst_off: usize, src: &[u8]) {
    if dst_off <= dst.len() && src.len() <= dst.len() - dst_off {
        dst[dst_off..dst_off + src.len()].copy_from_slice(src);
    }
}

/// Shift `buf[src_off..end]` down to `buf[0..end - src_off]` in-place within a single `&mut [u8]`
/// region so M2 does not see aliased `(dst, src)` `BufferRw` arguments to `memmove`.
#[inline(never)]
fn shift_slice_left(buf: &mut [u8], src_off: usize, end: usize) {
    if src_off == 0 || src_off >= end || end > buf.len() {
        return;
    }
    let rem = end - src_off;
    let mut i = 0usize;
    while i < rem {
        buf[i] = buf[src_off + i];
        core::sync::atomic::compiler_fence(Ordering::SeqCst);
        i += 1;
    }
}
