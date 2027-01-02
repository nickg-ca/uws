//! GCE Metadata Server OAuth2/heartbeat and GCP Secret Manager `UWSTLS02` bundle fetch.

use uws_content_format::Content;
use uws_gcp_codecs::{
    base64_decode_strict_ct, build_metadata_guest_attr_put_request, build_metadata_token_request,
    build_secret_manager_access_request, http_copy_body_from_desc, http_deframe_ct,
    json_extract_string_field_ct, sm_bundle_v2_public_ranges, validate_tls_secret_bundle_hdr_v2_ct,
};
use uws_net::{NetState, TlsServerConfig, validate_and_install_p384_sm_bundle};

use crate::arch;
use crate::println;
use crate::virtio_net::VirtioNet;

use super::{
    ACME_STAGING_MODE, EXPECTED_DOMAIN, GCP_PROJECT_ID, GCP_SECRET_ID, METADATA_IP, SM_API_HOST,
    http_plain_exchange, https_tls13_exchange, resolve_dns_a, secret_id_str,
};

/// Fetch a GCE VM service account OAuth2 bearer token from `169.254.169.254:80`.
///
/// # Boundary Contract
/// - Writes the secret token bytes into `bearer_out: &mut [u8; 2048]` via constant-time
///   `http_deframe_ct` and `json_extract_string_field_ct`.
/// - RP-10 release boundary: releases only `(found, tok_len)`; bytes in `bearer_out[..tok_len]`
///   remain secret and are zeroized by the caller (`ZeroizeBuf<2048>`).
/// - Returns `Some(tok_len)` with `1 <= tok_len <= 2048`, or `None` on HTTP/JSON error.
#[inline(never)]
///
/// @ct_contract(id = SmOauthToken, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER), dae_len(bearer_out = 2048), ret = opt_usize(1..=2048))
pub(super) fn fetch_metadata_oauth_token(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    bearer_out: &mut [u8; 2048],
) -> Option<usize> {
    let mut tok_req = [0u8; 256];
    let mut http_resp = arch::ZeroizeBuf::<4096>::new();
    let tok_req_len = build_metadata_token_request(&mut tok_req);
    let mut tok_resp_len = None;
    for _attempt in 0..3u8 {
        if let Some(n) = http_plain_exchange(
            nic,
            net,
            content,
            tls_cfg,
            METADATA_IP,
            80,
            &tok_req[..tok_req_len],
            &mut http_resp,
        ) {
            tok_resp_len = Some(n);
            break;
        }
    }
    let tok_resp_len = tok_resp_len?;
    let desc = arch::ct_release_http_framing(&http_deframe_ct(&*http_resp, tok_resp_len, false));
    if !desc.valid || !desc.complete || !(200..300).contains(&desc.status_code) {
        return None;
    }
    let mut body = arch::ZeroizeBuf::<4096>::new();
    let body_len = http_copy_body_from_desc(&http_resp[..tok_resp_len], &desc, &mut *body)?;
    drop(http_resp);
    let mut work = arch::ZeroizeBuf::<4096>::new();
    let mut shift = arch::ZeroizeU16Buf::<4096>::new();
    let (found_raw, tok_len_raw) = json_extract_string_field_ct(
        &*body,
        body_len,
        b"access_token",
        bearer_out,
        &mut *work,
        &mut *shift,
    );
    // RP-10: release only `(found, tok_len)`; token bytes in `bearer_out` remain Secret.
    let found = arch::ct_release_bool(found_raw);
    let tok_len = arch::ct_release_usize(tok_len_raw);
    if !found || tok_len == 0 || tok_len > bearer_out.len() {
        return None;
    }
    Some(tok_len)
}

/// Phase 1 of Secret Manager bundle fetch: build the `versions/latest:access` HTTP/1.1 request
/// and execute the TLS 1.3 exchange into caller-supplied `sm_resp: &mut [u8; 16384]`.
/// Marked `#[inline(never)]` so `sm_req: ZeroizeBuf<2560>` is NOT kept alive across Phase 2 decoding.
#[inline(never)]
fn fetch_sm_bundle_http_resp(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    sm_ip: [u8; 4],
    bearer_token: &[u8],
    sm_resp: &mut [u8; 16384],
) -> Option<usize> {
    let mut sm_req = arch::ZeroizeBuf::<2560>::new();
    let sm_req_len = build_secret_manager_access_request(
        GCP_PROJECT_ID,
        GCP_SECRET_ID,
        bearer_token,
        &mut sm_req,
    )?;
    if sm_req_len == 0 || sm_req_len > sm_req.len() {
        return None;
    }
    let Some(len) = https_tls13_exchange(
        nic,
        net,
        content,
        tls_cfg,
        sm_ip,
        SM_API_HOST,
        &sm_req[..sm_req_len],
        sm_resp,
        false,
        false,
    ) else {
        println!("uws: Secret Manager TLS 1.3 request failed");
        return None;
    };
    if len == 0 || len > sm_resp.len() {
        return None;
    }
    Some(len)
}

/// Phase 2 of Secret Manager bundle fetch: constant-time HTTP body copy, JSON `"data"`
/// extraction, and strict Base64 decoding of `UWSTLS02` into `chain_out`.
///
/// Runs in its own leaf `#[inline(never)]` frame calling NO network/TLS I/O, preserving the exact
/// RP-9 release boundary.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn decode_sm_bundle_ct(
    sm_resp: &[u8],
    desc: &uws_gcp_codecs::HttpFramingDesc,
    cert_priv_out: &mut [u8; 48],
    not_after_out: &mut u64,
    chain_out: &mut [u8; 6144],
) -> Option<usize> {
    *not_after_out = 0;
    let mut bundle_tmp = arch::ZeroizeBuf::<8192>::new();
    let mut b64_data = arch::ZeroizeBuf::<10240>::new();
    let (b64_found, b64_len) = {
        let mut sm_body = arch::ZeroizeBuf::<16384>::new();
        let sm_body_len = http_copy_body_from_desc(sm_resp, desc, &mut *sm_body)?;
        if sm_body_len > sm_body.len() {
            return None;
        }
        let mut json_work = arch::ZeroizeBuf::<16384>::new();
        let mut json_shift = arch::ZeroizeU16Buf::<16384>::new();
        json_extract_string_field_ct(
            &*sm_body,
            sm_body_len,
            b"data",
            &mut *b64_data,
            &mut *json_work,
            &mut *json_shift,
        )
    };

    let (raw_dec_ok, raw_dec_len) = base64_decode_strict_ct(&*b64_data, b64_len, &mut *bundle_tmp);
    drop(b64_data);
    let hdr_v2_ok = validate_tls_secret_bundle_hdr_v2_ct(&bundle_tmp, raw_dec_len);
    // RP-9: release NOTHING from json_extract_string_field_ct; release only `(decode_ok, bundle_len)`.
    let b64_mask = 0usize.wrapping_sub(b64_found as usize);
    let decode_ok = arch::ct_release_bool(b64_found & raw_dec_ok & hdr_v2_ok);
    let bundle_len = arch::ct_release_usize(raw_dec_len & b64_mask);
    if !decode_ok || !(115..=6258).contains(&bundle_len) {
        return None;
    }
    let ((not_after_start, not_after_end), (chain_start, chain_end)) =
        sm_bundle_v2_public_ranges(bundle_len);
    arch::ct_release_slice(&bundle_tmp[not_after_start..not_after_end]);
    arch::ct_release_slice(&bundle_tmp[chain_start..chain_end]);
    cert_priv_out.copy_from_slice(&bundle_tmp[8..56]);
    *not_after_out = u64::from_be_bytes([
        bundle_tmp[not_after_start],
        bundle_tmp[not_after_start + 1],
        bundle_tmp[not_after_start + 2],
        bundle_tmp[not_after_start + 3],
        bundle_tmp[not_after_start + 4],
        bundle_tmp[not_after_start + 5],
        bundle_tmp[not_after_start + 6],
        bundle_tmp[not_after_start + 7],
    ]);
    let chain_len = chain_end - chain_start;
    if chain_len == 0 || chain_len > chain_out.len() {
        return None;
    }
    for i in 0..chain_len {
        chain_out[i] = bundle_tmp[chain_start + i];
    }
    Some(chain_len)
}

#[inline(never)]
fn install_sm_bundle_cert_v2(
    tls_cfg: &mut TlsServerConfig,
    cert_priv_in: &[u8; 48],
    not_after_unix_secs: u64,
    chain_slice: &[u8],
) -> u64 {
    let now_unix_secs = arch::unix_time_secs();
    if !validate_and_install_p384_sm_bundle(
        tls_cfg,
        cert_priv_in,
        not_after_unix_secs,
        chain_slice,
        EXPECTED_DOMAIN,
        now_unix_secs,
        ACME_STAGING_MODE,
    ) {
        println!(
            "uws: ERROR: Secret Manager ",
            secret_id_str(),
            " UWSTLS02 bundle failed validation; refusing to install"
        );
        return 0;
    }
    println!(
        "uws: loaded Let's Encrypt certificate chain from Secret Manager ",
        secret_id_str(),
        " (",
        chain_slice.len(),
        " bytes, not_after=",
        not_after_unix_secs,
        ")"
    );
    1
}

/// Fetch `projects/<project>/secrets/<secret>/versions/latest:access` over TLS 1.3,
/// decode its `UWSTLS02` bundle in constant time, and install the certificate chain into `tls_cfg`.
///
/// # Boundary Contract
/// - Inputs: `sm_ip: [u8; 4]`, secret `bearer_token: &[u8]` (`1..=2048` B).
/// - Holds only `sm_resp: ZeroizeBuf<16384>` in its own frame, delegating Phase 1
///   (`fetch_sm_bundle_http_resp`), Phase 2 (`decode_sm_bundle_ct`), and Phase 3
///   (`install_sm_bundle_cert_v2`) to `#[inline(never)]` helpers, and scrubs parsed private
///   scalars on all paths.
/// - RP-9 release boundary: releases only the HTTP framing descriptor and `(decode_ok, bundle_len)`.
/// - Returns `Some(not_after_unix)` on success, `None` on any error.
#[inline(never)]
///
/// @ct_contract(id = SmFetchBundle, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER, OUTBOUND_RNG_SEQ, LAST_UNIX_SECS), m3_stack_secret(bearer_token), len(bearer_token = 1..=2048), ret = opt_usize(0..=u64::MAX))
pub(super) fn fetch_and_install_sm_bundle(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    sm_ip: [u8; 4],
    bearer_token: &[u8],
) -> Option<u64> {
    let mut cert_priv = arch::ZeroizeBuf::<48>::new();
    let mut not_after_unix = 0u64;
    let mut chain_buf = [0u8; 6144];
    let chain_len = {
        let mut sm_resp = arch::ZeroizeBuf::<16384>::new();
        let sm_resp_len = fetch_sm_bundle_http_resp(
            nic,
            net,
            content,
            tls_cfg,
            sm_ip,
            bearer_token,
            &mut sm_resp,
        )?;
        if sm_resp_len == 0 || sm_resp_len > sm_resp.len() {
            return None;
        }

        // RP-9: release only HTTP framing descriptor.
        let desc = arch::ct_release_http_framing(&http_deframe_ct(&*sm_resp, sm_resp_len, false));
        if !desc.valid || !desc.complete {
            println!("uws: Secret Manager response framing invalid/incomplete");
            return None;
        }
        let status = desc.status_code;
        if !(200..300).contains(&status) {
            println!(
                "uws: Secret Manager ",
                secret_id_str(),
                " returned HTTP ",
                status
            );
            return None;
        }

        let Some(len) = decode_sm_bundle_ct(
            &sm_resp[..sm_resp_len],
            &desc,
            &mut cert_priv,
            &mut not_after_unix,
            &mut chain_buf,
        ) else {
            println!(
                "uws: Secret Manager ",
                secret_id_str(),
                " payload/base64 decode failed"
            );
            return None;
        };
        len
    };
    if chain_len == 0 || chain_len > chain_buf.len() {
        return None;
    }
    if install_sm_bundle_cert_v2(tls_cfg, &cert_priv, not_after_unix, &chain_buf[..chain_len]) != 0
    {
        Some(not_after_unix)
    } else {
        println!(
            "uws: Secret Manager ",
            secret_id_str(),
            " certificate install aborted"
        );
        None
    }
}

#[inline(never)]
pub(super) fn boot_sleep_secs(secs: u64) {
    let start = arch::unix_time_secs();
    let max_ticks = secs.saturating_mul(1000).max(100);
    for _ in 0..max_ticks {
        if start > 0 && arch::unix_time_secs().saturating_sub(start) >= secs {
            break;
        }
        arch::idle_wait();
    }
}

/// Synchronize with the GCE Metadata Server and Secret Manager at boot:
/// 1. Write `uws/status = "booting"` and `uws/git_rev`.
/// 2. Retry up to 4 times with exponential backoff (`2s, 4s, 8s`):
///    - Fetch the VM service account OAuth2 token from `169.254.169.254:80`.
///    - Resolve `secretmanager.googleapis.com` via `169.254.169.254:53`.
///    - Fetch `projects/<project>/secrets/<secret>/versions/latest:access` over TLS 1.3
///      and install the `UWSTLS02` P-384 certificate chain into `tls_cfg`.
///    - On success, write `uws/status = "booted"` and send the initial timestamped
///      `uws/heartbeat` + `uws/tls_not_after`.
/// 3. On persistent failure, scrub all secrets and reset via `arch::fatal_reboot_or_halt()`.
///
/// # Boundary Contract
/// - No-ops and returns `0` unless `net.dns == METADATA_IP`.
#[inline(never)]
///
/// @ct_contract(id = SmBootSync, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER, OUTBOUND_RNG_SEQ, LAST_UNIX_SECS))
pub fn gcp_boot_sync(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
) -> u64 {
    // Local builds with `UWS_GCP_PROJECT` unset skip GCE Secret Manager sync at runtime
    // (`LAST_UNIX_SECS != 0` after boot RTC init, or `net.dns != METADATA_IP` under QEMU SLIRP),
    // while keeping the `LAST_UNIX_SECS == 0 && net.dns == METADATA_IP` symbolic path live so
    // M2 certifies the entire outbound TLS 1.3 + X.509 + Secret Manager call graph.
    if !super::GCP_PROJECT_CONFIGURED && (net.dns != METADATA_IP || arch::has_boot_clock()) {
        println!(
            "uws: UWS_GCP_PROJECT unset; skipping GCE Secret Manager sync (using self-signed P-384 cert)"
        );
        return 0;
    }
    // Only skip GCE metadata/Secret Manager sync in local `qemu-exit` test builds;
    // in production builds, fail closed if DHCP did not provision GCE's metadata server.
    if net.dns != METADATA_IP {
        if cfg!(feature = "qemu-exit") {
            return 0;
        }
        println!(
            "uws: FATAL: DHCP DNS is not GCE metadata server (169.254.169.254); aborting boot sync"
        );
        crate::fatal_boot_sync_abort();
    }

    println!("uws: contacting GCE Metadata Server (169.254.169.254:80)...");

    // 1. Write guest-attribute boot status ("booting") and Git provenance
    let mut hb_req = [0u8; 512];
    let mut http_resp = arch::ZeroizeBuf::<4096>::new();
    if let Some(hb_len) =
        build_metadata_guest_attr_put_request(b"uws/status", b"booting", &mut hb_req)
        && hb_len <= 512
        && let Some(rlen) = http_plain_exchange(
            nic,
            net,
            content,
            tls_cfg,
            METADATA_IP,
            80,
            &hb_req[..hb_len],
            &mut http_resp,
        )
        && (12..=4096).contains(&rlen)
    {
        let desc = arch::ct_release_http_framing(&http_deframe_ct(&*http_resp, rlen, false));
        if desc.valid && desc.complete && (200..300).contains(&desc.status_code) {
            arch::ct_release_slice(&http_resp[..rlen]);
            println!("uws: GCE guest-attribute uws/status=booting updated");
        }
    }
    if let Some(rev_len) = build_metadata_guest_attr_put_request(
        b"uws/git_rev",
        crate::GIT_REV.as_bytes(),
        &mut hb_req,
    ) && rev_len <= 512
    {
        let _ = http_plain_exchange(
            nic,
            net,
            content,
            tls_cfg,
            METADATA_IP,
            80,
            &hb_req[..rev_len],
            &mut http_resp,
        );
    }

    const BACKOFF_SECS: [u64; 3] = [2, 4, 8];
    for attempt in 0..4usize {
        let mut bearer_token = arch::ZeroizeBuf::<2048>::new();
        if let Some(tok_len) =
            fetch_metadata_oauth_token(nic, net, content, tls_cfg, &mut bearer_token)
            && tok_len <= 2048
        {
            if let Some(sm_ip) = resolve_dns_a(nic, net, content, tls_cfg, SM_API_HOST) {
                if let Some(not_after_unix) = fetch_and_install_sm_bundle(
                    nic,
                    net,
                    content,
                    tls_cfg,
                    sm_ip,
                    &bearer_token[..tok_len],
                ) {
                    if let Some(hb_len) =
                        build_metadata_guest_attr_put_request(b"uws/status", b"booted", &mut hb_req)
                        && hb_len <= 512
                        && let Some(rlen) = http_plain_exchange(
                            nic,
                            net,
                            content,
                            tls_cfg,
                            METADATA_IP,
                            80,
                            &hb_req[..hb_len],
                            &mut http_resp,
                        )
                        && (12..=4096).contains(&rlen)
                    {
                        let desc = arch::ct_release_http_framing(&http_deframe_ct(
                            &*http_resp,
                            rlen,
                            false,
                        ));
                        if desc.valid && desc.complete && (200..300).contains(&desc.status_code) {
                            arch::ct_release_slice(&http_resp[..rlen]);
                            println!("uws: GCE guest-attribute uws/status=booted updated");
                        }
                    }
                    gcp_send_heartbeat(nic, net, content, tls_cfg, not_after_unix);
                    return not_after_unix;
                }
            } else {
                println!("uws: DNS lookup for secretmanager.googleapis.com failed");
            }
        } else {
            println!("uws: GCE Metadata token request failed");
        }
        if let Some(&delay) = BACKOFF_SECS.get(attempt) {
            println!(
                "uws: Secret Manager boot sync attempt ",
                attempt + 1,
                " failed; retrying..."
            );
            boot_sleep_secs(delay);
        }
    }

    println!(
        "uws: FATAL: failed to load UWSTLS02 bundle from Secret Manager after retries; scrubbing secrets and resetting"
    );
    crate::fatal_boot_sync_abort()
}

/// Format `val` as `1..=20` ASCII decimal digits in forward order into `out[..len]` with
/// explicit bounds guards and zero table or reverse-buffer indexing.
#[inline(never)]
fn format_u64_dec_buf(val: u64, out: &mut [u8; 20]) -> usize {
    let mut rem = val;
    let mut div = 10_000_000_000_000_000_000u64;
    let mut len = 0usize;
    while div > 0 {
        let mut digit = 0u8;
        while rem >= div && digit < 9 {
            rem -= div;
            digit += 1;
        }
        if (digit != 0 || len > 0 || div == 1) && len < 20 {
            out[len] = b'0' + digit;
            len += 1;
        }
        div /= 10;
    }
    len
}

/// Format decimal `val` and build a GCE Metadata Server guest-attribute `PUT` request into `hb_req`.
#[inline(never)]
fn build_metadata_u64_put_request(
    namespace_key: &[u8],
    val: u64,
    hb_req: &mut [u8; 512],
) -> Option<usize> {
    let mut ts_buf = [0u8; 20];
    let ts_len = format_u64_dec_buf(val, &mut ts_buf);
    if ts_len == 0 || ts_len > 20 {
        return None;
    }
    let req_len = build_metadata_guest_attr_put_request(namespace_key, &ts_buf[..ts_len], hb_req)?;
    if req_len == 0 || req_len > 512 {
        return None;
    }
    Some(req_len)
}

/// Verify the active `:443` `TlsServerConfig` in RAM, publish `uws/tls_not_after` when a
/// certificate expiry is known, and write a fresh UTC Unix timestamp (decimal seconds) to
/// GCE Guest Attribute `uws/heartbeat` so `uws-watchdog` can detect hangs or broken TLS state.
///
/// # Boundary Contract
/// - No-ops unless `net.dns == METADATA_IP` and `64 <= tls_cfg.cert_len <= 6144`.
/// - Uses stack-local `hb_req: [u8; 512]` and `http_resp: [u8; 4096]`;
///   reads `renewal` immutably and never touches secret key material.
#[inline(never)]
///
/// @ct_contract(id = SmHeartbeat, globals(LIVE_NET, LIVE_TLS_CFG, LIVE_DRBG, EPHEMERAL_RNG_COUNTER, LAST_UNIX_SECS))
pub fn gcp_send_heartbeat(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    tls_cfg: &mut TlsServerConfig,
    not_after_unix: u64,
) {
    if !super::GCP_PROJECT_CONFIGURED && (net.dns != METADATA_IP || arch::has_boot_clock()) {
        return;
    }
    if net.dns != METADATA_IP {
        if cfg!(feature = "qemu-exit") {
            return;
        }
        println!("uws: ERROR: heartbeat suppressed: DHCP DNS is not 169.254.169.254");
        return;
    }
    if tls_cfg.cert_len < 64 || tls_cfg.cert_len > 6144 {
        println!(
            "uws: ERROR: heartbeat suppressed: invalid active tls_cfg.cert_len=",
            tls_cfg.cert_len
        );
        return;
    }
    let now_unix = arch::unix_time_secs();
    let mut hb_req = [0u8; 512];
    let mut http_resp = [0u8; 4096];
    if not_after_unix > 0
        && let Some(exp_req_len) =
            build_metadata_u64_put_request(b"uws/tls_not_after", not_after_unix, &mut hb_req)
        && exp_req_len <= 512
    {
        let _ = http_plain_exchange(
            nic,
            net,
            content,
            tls_cfg,
            METADATA_IP,
            80,
            &hb_req[..exp_req_len],
            &mut http_resp,
        );
    }
    if let Some(hb_len) = build_metadata_u64_put_request(b"uws/heartbeat", now_unix, &mut hb_req)
        && hb_len <= 512
    {
        let _ = http_plain_exchange(
            nic,
            net,
            content,
            tls_cfg,
            METADATA_IP,
            80,
            &hb_req[..hb_len],
            &mut http_resp,
        );
    }
}

/// Vault-free variant of [`gcp_send_heartbeat`] for Frontend Core 0 under `--features pod-vault`
/// (zero `LIVE_TLS_CFG` access; delegates to [`super::http_plain_exchange_frontend`]).
#[cfg(feature = "pod-vault")]
#[inline(never)]
/// @ct_contract(name = "SmHeartbeatFrontend", m3, layer = L2, globals(LIVE_NET, LIVE_DRBG, EPHEMERAL_RNG_COUNTER, LAST_UNIX_SECS))
pub fn gcp_send_heartbeat_frontend(
    nic: &mut VirtioNet,
    net: &mut NetState,
    content: &Content<'static>,
    not_after_unix: u64,
) {
    if !super::GCP_PROJECT_CONFIGURED && (net.dns != METADATA_IP || arch::has_boot_clock()) {
        return;
    }
    if net.dns != METADATA_IP {
        if cfg!(feature = "qemu-exit") {
            return;
        }
        println!("uws: ERROR: heartbeat suppressed: DHCP DNS is not 169.254.169.254");
        return;
    }
    let now_unix = arch::unix_time_secs();
    let mut hb_req = [0u8; 512];
    let mut http_resp = [0u8; 4096];
    if not_after_unix > 0
        && let Some(exp_req_len) =
            build_metadata_u64_put_request(b"uws/tls_not_after", not_after_unix, &mut hb_req)
        && exp_req_len <= 512
    {
        let _ = super::http_plain_exchange_frontend(
            nic,
            net,
            content,
            METADATA_IP,
            80,
            &hb_req[..exp_req_len],
            &mut http_resp,
        );
    }
    if let Some(hb_len) = build_metadata_u64_put_request(b"uws/heartbeat", now_unix, &mut hb_req)
        && hb_len <= 512
    {
        let _ = super::http_plain_exchange_frontend(
            nic,
            net,
            content,
            METADATA_IP,
            80,
            &hb_req[..hb_len],
            &mut http_resp,
        );
    }
}
