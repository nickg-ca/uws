//! Core types for declared compositional M2 module contracts.

use std::collections::HashMap;

use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, Constraint, MemRegionSpec, RegionValInv, SymNode,
    TrackedMemByte, VerifiedStep,
};
use uws_x86_ct::symbolic::step::SymCoreState;

use crate::explorer::{OwnedAltExitSpec, OwnedBlockCert, OwnedFuncCert, OwnedTermCert};
use crate::explorer::{OwnedBlockReleaseCert, OwnedFuncReleaseCert};
use uws_x86_ct::symbolic::cert::PubMemRange;

/// Default sentinel return address used for M2 compositional verification.
#[allow(dead_code)]
pub const DEFAULT_STEADY_STATE_SENTINEL_RIP: u64 = 0x0000_dead_beef_0000;

/// Default per-module wall-clock budget (seconds) when running standalone module certification.
#[allow(dead_code)]
pub const DEFAULT_MODULE_DEADLINE_SECS: u64 = 600;

/// Environment variable overriding the per-module wall-clock timeout (in seconds) for M3
/// compositional verification.
pub const M3_MODULE_TIMEOUT_ENV: &str = "UWS_M3_MODULE_TIMEOUT_SECS";

/// Parse an optional `UWS_M3_MODULE_TIMEOUT_SECS` value, defaulting to
/// `DEFAULT_MODULE_DEADLINE_SECS` (`600`s) when unset or empty.
pub fn parse_secrecy_module_timeout_secs(raw: Option<&str>) -> Result<u64, String> {
    let Some(s) = raw.map(str::trim).filter(|s| !s.is_empty()) else {
        return Ok(DEFAULT_MODULE_DEADLINE_SECS);
    };
    let secs = s.parse::<u64>().map_err(|e| {
        format!("invalid {M3_MODULE_TIMEOUT_ENV}={s:?}: expected positive integer seconds ({e})")
    })?;
    if secs == 0 {
        return Err(format!(
            "invalid {M3_MODULE_TIMEOUT_ENV}={s:?}: timeout must be >= 1 second"
        ));
    }
    Ok(secs)
}

/// Read `UWS_M3_MODULE_TIMEOUT_SECS` from the environment, falling back to
/// `DEFAULT_MODULE_DEADLINE_SECS` (`600`s).
pub fn secrecy_module_timeout_secs() -> Result<u64, String> {
    match std::env::var(M3_MODULE_TIMEOUT_ENV) {
        Ok(val) => parse_secrecy_module_timeout_secs(Some(&val)),
        Err(std::env::VarError::NotPresent) => Ok(DEFAULT_MODULE_DEADLINE_SECS),
        Err(std::env::VarError::NotUnicode(_)) => Err(format!(
            "invalid {M3_MODULE_TIMEOUT_ENV}: value is not valid UTF-8"
        )),
    }
}

/// Win64 non-volatile GPR register indices (`RBX, RBP, RSI, RDI, R12..R15`).
pub const WIN64_NONVOLATILE_REGS: [u8; 8] = [3, 5, 6, 7, 12, 13, 14, 15];

/// Coarse steady-state unikernel module boundaries for compositional M2 verification.
macro_rules! define_boundary_modules {
    ($(($variant:ident, $layer:literal, $in_m3:expr, $suffix:literal)),* $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub enum BoundaryModuleId {
            $($variant,)*
            /// Dynamically registered module from a `/// @ct_contract(...)` source annotation.
            Source(u16),
        }

        impl BoundaryModuleId {
            /// All built-in steady-state unikernel module boundaries, ordered bottom-up (`L0` -> `L1` -> `L2`).
            pub const ALL: &'static [BoundaryModuleId] = &[
                $(BoundaryModuleId::$variant,)*
            ];

            /// True iff this module is reachable from the steady-state `serve_loop` M3 root.
            pub fn in_secrecy_steady_state(self) -> bool {
                match self {
                    $(BoundaryModuleId::$variant => $in_m3,)*
                    BoundaryModuleId::Source(idx) => {
                        let reg = source_module_registry().read().unwrap();
                        reg.get(idx as usize).is_some_and(|m| m.in_m3)
                    }
                }
            }

            #[allow(dead_code)]
            pub fn layer(self) -> &'static str {
                match self {
                    $(BoundaryModuleId::$variant => $layer,)*
                    BoundaryModuleId::Source(idx) => {
                        let reg = source_module_registry().read().unwrap();
                        reg.get(idx as usize).map_or("L1/L2", |m| m.layer)
                    }
                }
            }

            /// Short human-readable module identifier.
            pub fn name(self) -> &'static str {
                match self {
                    $(BoundaryModuleId::$variant => stringify!($variant),)*
                    BoundaryModuleId::Source(idx) => {
                        let reg = source_module_registry().read().unwrap();
                        reg.get(idx as usize).map_or("<unknown_source_module>", |m| m.name)
                    }
                }
            }

            /// Canonical Rust/assembly function-name suffix matched in linker map symbols.
            pub fn fn_suffix(self) -> &'static str {
                match self {
                    $(BoundaryModuleId::$variant => $suffix,)*
                    BoundaryModuleId::Source(idx) => {
                        let reg = source_module_registry().read().unwrap();
                        reg.get(idx as usize).map_or("", |m| m.fn_suffix)
                    }
                }
            }

            /// Look up a built-in or registered source `BoundaryModuleId` by its `name()`.
            pub fn from_name(name: &str) -> Option<BoundaryModuleId> {
                match name {
                    $(stringify!($variant) => Some(BoundaryModuleId::$variant),)*
                    _ => {
                        let reg = source_module_registry().read().unwrap();
                        reg.iter()
                            .position(|m| m.name == name)
                            .map(|idx| BoundaryModuleId::Source(idx as u16))
                    }
                }
            }
        }
    };
}

struct SourceModuleMeta {
    name: &'static str,
    fn_suffix: &'static str,
    layer: &'static str,
    in_m3: bool,
}

fn source_module_registry() -> &'static std::sync::RwLock<Vec<SourceModuleMeta>> {
    static REG: std::sync::OnceLock<std::sync::RwLock<Vec<SourceModuleMeta>>> =
        std::sync::OnceLock::new();
    REG.get_or_init(|| std::sync::RwLock::new(Vec::new()))
}

/// Register a dynamic source-declared module (`/// @ct_contract(...)` without `id = ...`).
/// Idempotent by `name`.
pub fn register_source_module(
    name: &str,
    fn_suffix: &str,
    layer: &str,
    in_m3: bool,
) -> BoundaryModuleId {
    if let Some(id) = BoundaryModuleId::from_name(name) {
        return id;
    }
    let mut reg = source_module_registry().write().unwrap();
    if let Some(pos) = reg.iter().position(|m| m.name == name) {
        return BoundaryModuleId::Source(pos as u16);
    }
    let idx = u16::try_from(reg.len()).expect("too many dynamic source modules");
    reg.push(SourceModuleMeta {
        name: Box::leak(name.to_string().into_boxed_str()),
        fn_suffix: Box::leak(fn_suffix.to_string().into_boxed_str()),
        layer: Box::leak(layer.to_string().into_boxed_str()),
        in_m3,
    });
    BoundaryModuleId::Source(idx)
}

/// Return all built-in `BoundaryModuleId::ALL` followed by any registered `BoundaryModuleId::Source(i)` modules.
pub fn all_module_ids() -> Vec<BoundaryModuleId> {
    let mut ids = BoundaryModuleId::ALL.to_vec();
    let reg = source_module_registry().read().unwrap();
    for idx in 0..reg.len() {
        ids.push(BoundaryModuleId::Source(idx as u16));
    }
    ids
}

define_boundary_modules!(
    // Layer 0 — Leaf ISR & cryptographic primitives
    (IsrEoi, "L0", true, "uws_irq_eoi_isr"),
    (ArchIdleWait, "L0", false, "arch::idle_wait"),
    (VirtioNetSend, "L0", true, "send"),
    (Sha256CompressBlock, "L0", true, "sha256::compress_block"),
    (Sha256Update, "L0", true, "Sha256::update"),
    (Sha256Finalize, "L0", true, "Sha256::finalize"),
    (
        Sha384CompressBlock,
        "L0",
        true,
        "sha384::sha384_compress_block"
    ),
    (Sha384, "L0", true, "sha384::sha384"),
    (HmacSha384, "L0", true, "hmac_sha384::hmac_sha384"),
    (Sha256Hmac, "L0", true, "sha256::hmac_sha256"),
    (
        Sha256HkdfExpandLabel,
        "L0",
        true,
        "sha256::hkdf_expand_label"
    ),
    (AeadChacha20Block, "L0", true, "aead::chacha20_block"),
    (AeadAes128ExpandKey, "L0", true, "aead::aes128_expand_key"),
    (
        AeadAes128EncryptBlock,
        "L0",
        true,
        "aead::aes128_encrypt_block"
    ),
    (
        AeadChacha20Poly1305Tag,
        "L0",
        true,
        "aead::chacha20_poly1305_compute_tag"
    ),
    (AeadAes128GcmTag, "L0", true, "aead::aes128_gcm_compute_tag"),
    (AeadZeroize32, "L0", true, "aead::zeroize_32"),
    (TlsTrafficKeysZeroize, "L0", true, "TrafficKeys::zeroize"),
    (TlsDeriveTrafficKeys, "L0", true, "derive_traffic_keys"),
    (X25519, "L0", true, "x25519::x25519"),
    (X25519Basepoint, "L0", true, "x25519::x25519_basepoint"),
    (P256FpMontMul64, "L0", false, "p256::p256_fp_mont_mul64"),
    (P256FpInvMont64, "L0", false, "p256::p256_fp_inv_mont64"),
    (
        P256PointDoubleMont64,
        "L0",
        false,
        "p256::point_double_mont64"
    ),
    (P256PointAddMont64, "L0", false, "p256::point_add_mont64"),
    (
        P256SelectWindowPoint64,
        "L0",
        false,
        "p256::select_window_point64_ct"
    ),
    (
        P256SelectBasePrecomp,
        "L0",
        false,
        "p256::select_base_precomp_ct"
    ),
    (
        P384EncodeDerInt48,
        "L0",
        true,
        "p384::sign::encode_der_integer_48_ct"
    ),
    (
        P384KeygenFromSeed,
        "L0",
        false,
        "p384::sign::p384_keygen_from_seed"
    ),
    (
        P384PublicKey,
        "L0",
        false,
        "p384::sign::p384_public_key_uncompressed"
    ),
    (
        P384EcdsaSignRaw,
        "L0",
        true,
        "p384::sign::p384_ecdsa_sign_raw"
    ),
    (
        P384EcdsaSignDer,
        "L0",
        true,
        "p384::sign::p384_ecdsa_sign_der"
    ),
    (P384ZeroBuf288, "L0", true, "p384::sign::zero_buf_288"),
    (RsaModexp65537, "L0", false, "x509::rsa_modexp_u65537"),
    (
        P256PointScalarMulAffine,
        "L0",
        false,
        "p256::point_scalar_mul_affine"
    ),
    (
        P256EcdsaVerifyRaw,
        "L0",
        false,
        "p256::p256_ecdsa_verify_raw"
    ),
    (U384ReduceOnce, "L0", false, "p384::u384_reduce_once"),
    (U384AddMod, "L0", false, "p384::u384_add_mod"),
    (U384SubMod, "L0", false, "p384::u384_sub_mod"),
    (U384MontMul, "L0", false, "p384::u384_mont_mul"),
    (
        P384PointDoubleMont,
        "L0",
        false,
        "p384::p384_point_double_mont"
    ),
    (P384PointAddMont, "L0", false, "p384::p384_point_add_mont"),
    (
        P384EcdsaVerifyRaw,
        "L0",
        false,
        "p384::p384_ecdsa_verify_raw"
    ),
    (KeccakF1600, "L0", true, "keccak_f1600"),
    (MlKemKeygenInto, "L0", false, "mlkem::keygen_into"),
    (MlKemDecapsInto, "L0", false, "mlkem::decaps_into"),
    // Layer 1 — Core protocol / parser / single-attempt primitives
    (
        GenerateClientMlKemKeypair,
        "L1/L2",
        false,
        "generate_client_mlkem_keypair"
    ),
    (
        DecapsMlKem768IntoSs,
        "L1/L2",
        false,
        "decaps_mlkem768_into_ss"
    ),
    (TlsEncryptRecord, "L1/L2", true, "encrypt_tls13_record"),
    (TlsDecryptRecord, "L1/L2", true, "decrypt_tls13_record_ct"),
    (TlsOpenTicket, "L1/L2", true, "open_resumption_ticket"),
    (TlsSealTicket, "L1/L2", true, "seal_resumption_ticket"),
    (TlsVerifyPskBinder, "L1/L2", true, "verify_psk_binder_ct"),
    (DnsParseResponse, "L1/L2", false, "parse_dns_a_response"),
    (DnsWriteQuery, "L1/L2", false, "write_dns_a_query_frame"),
    (ServerPlanHttp, "L1/L2", true, "try_plan_buffered_http"),
    (
        ServerBuildCertVerify,
        "L1/L2",
        true,
        "build_server_certificate_verify"
    ),
    (
        TlsBuildCertMsg,
        "L1/L2",
        true,
        "build_server_certificate_message"
    ),
    (NetWriteArpReply, "L1/L2", true, "write_arp_reply_into"),
    (
        ServerBuildHsFlight,
        "L1/L2",
        true,
        "build_server_handshake_flight_resumable_into"
    ),
    (
        ServerParseChPadded,
        "L1/L2",
        true,
        "parse_ch_from_padded_buf"
    ),
    (ServerTlsCloseAndZeroize, "L1/L2", true, "close_and_zeroize"),
    (
        ServerVerifyClientFinished,
        "L1/L2",
        true,
        "verify_client_finished_and_issue_ticket_opt"
    ),
    (ServerProcessRx, "L1/L2", true, "process_rx_records"),
    (
        P384BuildSelfSignedCert,
        "L1/L2",
        false,
        "p384::sign::build_self_signed_p384_cert_der"
    ),
    (
        X509DerReadTlInner,
        "L1/L2",
        false,
        "x509::der_read_tl_inner"
    ),
    (X509SliceEqAt, "L1/L2", false, "x509::slice_eq_at"),
    (X509SlicesEq, "L1/L2", false, "x509::slices_eq"),
    (X509SlicesEqInBuf, "L1/L2", false, "x509::slices_eq_in_buf"),
    (X509ParseSpki, "L1/L2", false, "x509::x509_parse_spki"),
    (X509ParseEkuExt, "L1/L2", false, "x509::x509_parse_eku_ext"),
    (X509ParseCert, "L1/L2", false, "x509::x509_parse_cert"),
    (X509DnsNameMatches, "L1/L2", false, "x509::dns_name_matches"),
    (
        X509VerifyHostname,
        "L1/L2",
        false,
        "x509::x509_verify_hostname"
    ),
    (
        X509VerifyServerCert,
        "L1/L2",
        false,
        "x509::verify_tls13_server_cert_and_cv_policy"
    ),
    (
        TlsClientHandshake,
        "L1/L2",
        false,
        "try_complete_client_handshake"
    ),
    (TlsClientReadApp, "L1/L2", false, "read_tls13_app_response"),
    (
        TlsClientHsRxFrame,
        "L1/L2",
        false,
        "try_handle_tls13_hs_rx_frame"
    ),
    (
        TlsClientHsRetxTick,
        "L1/L2",
        false,
        "maybe_retransmit_hs_tick"
    ),
    (
        TlsClientSendFlight,
        "L1/L2",
        false,
        "send_tls13_flight_chunks"
    ),
    (
        ClientTcpAssemblerIngest,
        "L1/L2",
        true,
        "ClientTcpAssembler::ingest"
    ),
    (TlsMakeHsPollStatus, "L1/L2", false, "make_hs_poll_status"),
    (TlsMakeHsLoopState, "L1/L2", false, "make_hs_loop_state"),
    (DnsResolveOnce, "L1/L2", false, "resolve_dns_a_once"),
    (
        HttpPlainRetxTick,
        "L1/L2",
        true,
        "maybe_retransmit_http_tick"
    ),
    (HttpPlainRxFrame, "L1/L2", true, "try_handle_http_rx_frame"),
    (
        TlsClientExchangeOnce,
        "L1/L2",
        false,
        "https_tls13_exchange_once"
    ),
    // Layer 2 — Steady-state unikernel modules & orchestrators
    (
        NetBuildGsoSegment,
        "L1/L2",
        true,
        "build_gso_segment_from_superframe"
    ),
    (NetWriteConnTcp, "L1/L2", true, "write_conn_tcp_frame"),
    (
        NetWriteConnTcpCtrl,
        "L1/L2",
        true,
        "write_conn_tcp_ctrl_frame"
    ),
    (
        ServerTlsSendChunk,
        "L1/L2",
        true,
        "TlsTcpConn::send_next_chunk_inner"
    ),
    (
        ServerTlsHandleSegment,
        "L1/L2",
        true,
        "handle_segment_parts"
    ),
    (ServerHandleDhcpv6, "L1/L2", true, "handle_dhcpv6_frame"),
    (
        ServerHandleV6Control,
        "L1/L2",
        true,
        "handle_ipv6_control_frame"
    ),
    (ServerHandleFrameV6, "L1/L2", true, "handle_frame_v6_https"),
    (ServerHandleFrameV4, "L1/L2", true, "handle_https_v4_frame"),
    (ServerHandleFrame, "L1/L2", true, "handle_frame_https"),
    (ServerPollTx, "L1/L2", true, "poll_tcp_tx"),
    (ServerPollRetransmit, "L1/L2", true, "poll_tcp_retransmit"),
    (
        ServerPollRetransmitOnly,
        "L1/L2",
        true,
        "poll_tcp_retransmit_only"
    ),
    (DnsResolve, "L1/L2", false, "resolve_dns_a"),
    (HttpPlainExchange, "L1/L2", true, "http_plain_exchange"),
    (TlsClientExchange, "L1/L2", false, "https_tls13_exchange"),
    (SmOauthToken, "L1/L2", false, "fetch_metadata_oauth_token"),
    (SmHeartbeat, "L1/L2", true, "gcp_send_heartbeat"),
    (SmFetchBundle, "L1/L2", false, "fetch_and_install_sm_bundle"),
    (SmBootSync, "L1/L2", false, "gcp_boot_sync"),
);

/// Parse `<len><segment>` components sequentially from the start of `s`.
/// Returns `Some(segments)` only when the entire string decomposes cleanly.
fn parse_len_prefixed_segments(mut s: &str) -> Option<Vec<&str>> {
    let mut segs = Vec::new();
    while !s.is_empty() {
        // Skip optional Rust v0 disambiguator `s<base62>_` before an identifier.
        if let Some(after_s) = s.strip_prefix('s') {
            if let Some(us_pos) = after_s.find('_') {
                if after_s[..us_pos].bytes().all(|b| b.is_ascii_alphanumeric()) {
                    s = &after_s[us_pos + 1..];
                }
            }
        }
        let digit_end = s
            .bytes()
            .position(|b| !b.is_ascii_digit())
            .unwrap_or(s.len());
        if digit_end == 0 {
            return None;
        }
        let len: usize = s[..digit_end].parse().ok()?;
        let rest = &s[digit_end..];
        if len == 0 || len > rest.len() {
            return None;
        }
        segs.push(&rest[..len]);
        s = &rest[len..];
    }
    if segs.is_empty() { None } else { Some(segs) }
}

/// Extract ordered `<len><segment>` path components from a simple Rust v0 (`_R...Cs<hash>_...`)
/// or legacy (`_ZN...17h<16hex>E`) mangled symbol when the entire path parses cleanly.
fn extract_mangled_segments(sym: &str) -> Option<Vec<&str>> {
    if sym.starts_with("_R") {
        // Find the crate disambiguator `Cs<base62>_` and parse subsequent `<len><ident>` segments.
        let cs_pos = sym.find("Cs")?;
        let after_cs = &sym[cs_pos + 2..];
        let us_pos = after_cs.find('_')?;
        if !after_cs[..us_pos]
            .bytes()
            .all(|b| b.is_ascii_alphanumeric())
        {
            return None;
        }
        parse_len_prefixed_segments(&after_cs[us_pos + 1..])
    } else if let Some(body) = sym.strip_prefix("_ZN").and_then(|s| s.strip_suffix('E')) {
        let hpos = body.rfind("17h")?;
        let hash_part = &body[hpos + 3..];
        if hash_part.len() == 16 && hash_part.bytes().all(|b| b.is_ascii_hexdigit()) {
            parse_len_prefixed_segments(&body[..hpos])
        } else {
            None
        }
    } else {
        None
    }
}

/// Check that `prefix_parts` appear in order inside `haystack_segs` (exact segment equality).
fn segments_contain_in_order(haystack_segs: &[&str], prefix_parts: &[&str]) -> bool {
    let mut pos = 0usize;
    for &needle in prefix_parts {
        match haystack_segs[pos..].iter().position(|&s| s == needle) {
            Some(rel) => pos += rel + 1,
            None => return false,
        }
    }
    true
}

/// Check that each `<len><part>` tag in `prefix_parts` appears in order in `prefix`
/// with a non-digit boundary immediately before `<len>`.
fn prefix_contains_len_tags_in_order(mut prefix: &str, prefix_parts: &[&str]) -> bool {
    for &part in prefix_parts {
        let tag = format!("{}{}", part.len(), part);
        let mut search_from = 0usize;
        let found = loop {
            let Some(rel) = prefix[search_from..].find(&tag) else {
                break None;
            };
            let abs = search_from + rel;
            let boundary_ok = abs == 0 || !prefix.as_bytes()[abs - 1].is_ascii_digit();
            if boundary_ok {
                break Some(abs + tag.len());
            }
            search_from = abs + 1;
        };
        let Some(next) = found else {
            return false;
        };
        prefix = &prefix[next..];
    }
    true
}

/// Match `<len><tail>` at the end of a mangled symbol (or `<body_before_hash>`), handling
/// digit-ending enclosing types/modules right before `<len><tail>` (e.g. `NtB2_6Sha2566update`
/// matching `"Sha256::update"` or `"sha256::Sha256::update"`) while still rejecting bogus
/// length prefixes like `113resolve_dns_a`.
fn match_mangled_suffix_with_prefix(body: &str, mut prefix_parts: &[&str], tail_tag: &str) -> bool {
    let Some(mut prefix) = body.strip_suffix(tail_tag) else {
        return false;
    };
    while prefix.bytes().last().is_some_and(|b| b.is_ascii_digit()) {
        let Some((&last_part, rest_parts)) = prefix_parts.split_last() else {
            return false;
        };
        let last_tag = format!("{}{}", last_part.len(), last_part);
        let Some(earlier) = prefix.strip_suffix(&last_tag) else {
            return false;
        };
        prefix = earlier;
        prefix_parts = rest_parts;
    }
    !prefix.is_empty() && prefix_contains_len_tags_in_order(prefix, prefix_parts)
}

/// Match a linker-map symbol against a bare or module-qualified Rust/assembly function name,
/// independent of inserted intermediate submodules (e.g., `p256::arith64::p256_fp_mont_mul64`
/// matches `"p256::p256_fp_mont_mul64"`), supporting:
/// 1. Exact unmangled symbol names (`uws_irq_eoi_isr`),
/// 2. Demangled Rust paths (`...::resolve_dns_a` or `...::resolve_dns_a::h<hex>`),
/// 3. Rust v0 mangled names (`_RNv...<len><fn_name>`),
/// 4. Rust legacy mangled names (`_ZN...<len><fn_name>17h<16hex>E`).
///
/// Rejects substring/prefix collisions (e.g. `https_tls13_exchange` will NEVER match
/// `https_tls13_exchange_once`, and `resolve_dns_a` will NEVER match `113resolve_dns_a`).
pub fn match_symbol_by_fn_name(sym: &str, fn_name: &str) -> bool {
    if sym == fn_name {
        return true;
    }
    let parts: Vec<&str> = fn_name.split("::").collect();
    let Some((&tail, prefix_parts)) = parts.split_last() else {
        return false;
    };

    // Demangled forms: `...::<tail>` or `...::<tail>::h<hex>` with ordered prefix segments.
    let demangled_prefix = sym
        .strip_suffix(tail)
        .and_then(|rest| rest.strip_suffix("::"))
        .or_else(|| {
            let mid_needle = format!("::{tail}::h");
            let pos = sym.rfind(&mid_needle)?;
            let hash_part = &sym[pos + mid_needle.len()..];
            if !hash_part.is_empty() && hash_part.bytes().all(|b| b.is_ascii_hexdigit()) {
                Some(&sym[..pos])
            } else {
                None
            }
        });
    if let Some(d_prefix) = demangled_prefix {
        if prefix_parts.is_empty() {
            return true;
        }
        let d_segs: Vec<&str> = d_prefix.split("::").collect();
        return segments_contain_in_order(&d_segs, prefix_parts);
    }

    // Exact path-segment decomposition for standard Rust v0 and legacy mangled symbols.
    // Handles digit-ending module names (e.g. `arith64`, `p256`, `p384`, `sha256`) cleanly
    // while strictly rejecting invalid length prefixes like `113resolve_dns_a`.
    if let Some(segs) = extract_mangled_segments(sym) {
        if let Some((&sym_tail, sym_prefix)) = segs.split_last() {
            return sym_tail == tail && segments_contain_in_order(sym_prefix, prefix_parts);
        }
        return false;
    }

    // Fallback for complex Rust v0 (impls/generics/backrefs) and legacy symbols:
    // require exact `<len><tail>` suffix with non-digit boundary (peeling any contiguous
    // digit-ending `<len><prefix_part>` suffix such as `6Sha256` before `6update`) and
    // ordered prefix tags.
    let tail_tag = format!("{}{}", tail.len(), tail);
    if sym.starts_with("_R") && match_mangled_suffix_with_prefix(sym, prefix_parts, &tail_tag) {
        return true;
    }
    if sym.starts_with("_ZN") && sym.ends_with('E') {
        let body = &sym[..sym.len() - 1];
        if let Some(hpos) = body.rfind("17h") {
            let hash_part = &body[hpos + 3..];
            if hash_part.len() == 16 && hash_part.bytes().all(|b| b.is_ascii_hexdigit()) {
                return match_mangled_suffix_with_prefix(&body[..hpos], prefix_parts, &tail_tag);
            }
        }
    }
    false
}

/// Resolve the entry RIP of a function by suffix in `symbols`.
pub fn find_module_rip(symbols: &[(u64, String)], fn_name: &str) -> Option<u64> {
    symbols
        .iter()
        .find(|(_, name)| match_symbol_by_fn_name(name, fn_name))
        .or_else(|| {
            if fn_name == "decrypt_tls13_record_ct" {
                symbols
                    .iter()
                    .find(|(_, name)| match_symbol_by_fn_name(name, "decrypt_tls13_record"))
            } else {
                None
            }
        })
        .map(|(vma, _)| *vma)
}

/// Canonical declared `FnSpec` matching frozen `uws_x86_ct::symbolic::bundle::FuncCert`'s interface fields.
#[derive(Clone, Debug)]
pub struct DeclaredFnSpec {
    pub name: String,
    pub entry_rip: u64,
    pub expected_irq_rip: Option<u64>,
    pub isr_frame_region: Option<u8>,
    pub max_stack_bytes: u32,
    pub num_func_vars: u16,
    pub num_exit_vars: u16,
    pub entry_func_node_len: u16,
    pub ret_addr_node: u16,
    pub func_nodes: Vec<SymNode>,
    pub preconditions: Vec<Constraint>,
    pub precond_steps: Vec<VerifiedStep>,
    pub postconditions: Vec<Constraint>,
    pub regions: Vec<MemRegionSpec>,
    pub region_invs: Vec<RegionValInv>,
    pub entry_core: SymCoreState,
    pub entry_overrides: Vec<TrackedMemByte>,
    pub exit_core: SymCoreState,
    pub exit_overrides: Vec<TrackedMemByte>,
    pub alt_exit: Option<OwnedAltExitSpec>,
    pub entry_pub_ranges: Vec<PubMemRange>,
    pub exit_pub_ranges: Vec<PubMemRange>,
    pub alt_exit_pub_ranges: Vec<PubMemRange>,
    pub alt_exit_untouched_regions: u64,
}

impl DeclaredFnSpec {
    /// Construct an opaque boundary stub `OwnedFuncCert` (empty `blocks`, exact `FnSpec` fields)
    /// used inside a caller's `postorder_callees` during modular exploration.
    pub fn to_opaque_stub_cert(&self) -> OwnedFuncCert {
        OwnedFuncCert {
            name: self.name.clone(),
            entry_rip: self.entry_rip,
            expected_irq_rip: self.expected_irq_rip,
            isr_frame_region: self.isr_frame_region,
            num_func_vars: self.num_func_vars,
            num_exit_vars: self.num_exit_vars,
            entry_func_node_len: self.entry_func_node_len,
            ret_addr_node: self.ret_addr_node,
            func_nodes: self.func_nodes.clone(),
            preconditions: self.preconditions.clone(),
            precond_steps: self.precond_steps.clone(),
            postconditions: self.postconditions.clone(),
            regions: self.regions.clone(),
            region_invs: self.region_invs.clone(),
            entry_core: self.entry_core,
            entry_overrides: self.entry_overrides.clone(),
            exit_core: self.exit_core,
            exit_overrides: self.exit_overrides.clone(),
            alt_exit: self.alt_exit.clone(),
            blocks: Vec::new(),
            uses_simd: false,
            block_entry_ymms: Vec::new(),
            exit_ymm: None,
        }
    }

    /// Construct an opaque boundary stub `OwnedFuncReleaseCert` aligned with `to_opaque_stub_cert`.
    pub fn to_opaque_stub_release_cert(&self) -> OwnedFuncReleaseCert {
        OwnedFuncReleaseCert {
            entry_pub_ranges: self.entry_pub_ranges.clone(),
            exit_pub_ranges: self.exit_pub_ranges.clone(),
            alt_exit_pub_ranges: self.alt_exit_pub_ranges.clone(),
            alt_exit_untouched_regions: self.alt_exit_untouched_regions,
            blocks: Vec::new(),
        }
    }

    /// Construct a WF-header placeholder `OwnedFuncReleaseCert` matching `to_wf_stub_cert_for_partial_check`.
    pub fn to_wf_stub_release_cert_for_partial_check(&self) -> OwnedFuncReleaseCert {
        OwnedFuncReleaseCert {
            entry_pub_ranges: self.entry_pub_ranges.clone(),
            exit_pub_ranges: self.exit_pub_ranges.clone(),
            alt_exit_pub_ranges: self.alt_exit_pub_ranges.clone(),
            alt_exit_untouched_regions: self.alt_exit_untouched_regions,
            blocks: vec![OwnedBlockReleaseCert {
                entry_pub_ranges: self.entry_pub_ranges.clone(),
                entry_untouched_regions: 0,
                inst_certs: Vec::new(),
                term_releases: Vec::new(),
                term_pub_range_load: None,
                term_pub_range_write: None,
                term_rep_strided_copy: None,
                term_pub_range_ops: Vec::new(),
                edge_ranges: Vec::new(),
                edge2_ranges: Vec::new(),
                call_cert: None,
                exit_ranges: Vec::new(),
            }],
        }
    }

    /// Verify exact equality of M3 `PubMemRange` interface fields against `OwnedFuncReleaseCert`.
    pub fn matches_release_func_cert_spec(&self, m3: &OwnedFuncReleaseCert) -> Result<(), String> {
        if m3.entry_pub_ranges != self.entry_pub_ranges {
            return Err(format!(
                "M3 entry_pub_ranges mismatch (cert={}, spec={})",
                m3.entry_pub_ranges.len(),
                self.entry_pub_ranges.len()
            ));
        }
        if m3.exit_pub_ranges != self.exit_pub_ranges {
            return Err(format!(
                "M3 exit_pub_ranges mismatch (cert={}, spec={})",
                m3.exit_pub_ranges.len(),
                self.exit_pub_ranges.len()
            ));
        }
        if m3.alt_exit_pub_ranges != self.alt_exit_pub_ranges {
            return Err(format!(
                "M3 alt_exit_pub_ranges mismatch (cert={}, spec={})",
                m3.alt_exit_pub_ranges.len(),
                self.alt_exit_pub_ranges.len()
            ));
        }
        if m3.alt_exit_untouched_regions != self.alt_exit_untouched_regions {
            return Err(format!(
                "M3 alt_exit_untouched_regions mismatch (cert={:#x}, spec={:#x})",
                m3.alt_exit_untouched_regions, self.alt_exit_untouched_regions
            ));
        }
        Ok(())
    }

    /// Construct a WF-header placeholder `OwnedFuncCert` with 1 entry-header block ONLY for
    /// partial single-module `check_block_cert_mode` checking of a caller's `CallCert` against
    /// this boundary's `FnSpec`. Never checked as a block itself and never emitted in a merged
    /// `CertBundle`.
    pub fn to_wf_stub_cert_for_partial_check(&self) -> OwnedFuncCert {
        let mut stub = self.to_opaque_stub_cert();
        let efn = self.entry_func_node_len as usize;
        let placeholder_blk = OwnedBlockCert {
            num_vars: self.num_func_vars,
            num_entry_vars: self.num_func_vars,
            num_entry_assumptions: self.preconditions.len() as u16,
            fresh_vars: Vec::new(),
            entry_node_len: self.entry_func_node_len,
            nodes: self.func_nodes[..efn].to_vec(),
            assumptions: self.preconditions.clone(),
            entry_core: self.entry_core,
            entry_overrides: self.entry_overrides.clone(),
            steps: Vec::new(),
            inst_hints: Vec::new(),
            term: OwnedTermCert::Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert {
                false_step: 0,
                alt_step: None,
            }),
        };
        stub.blocks.push(placeholder_blk);
        stub
    }

    /// Verify exact equality of all `FnSpec` interface fields against a certified `OwnedFuncCert`.
    pub fn matches_func_cert_spec(&self, cert: &OwnedFuncCert) -> Result<(), String> {
        if cert.entry_rip != self.entry_rip {
            return Err(format!(
                "entry_rip mismatch: cert={:#x} vs spec={:#x}",
                cert.entry_rip, self.entry_rip
            ));
        }
        if cert.expected_irq_rip != self.expected_irq_rip
            || cert.isr_frame_region != self.isr_frame_region
        {
            return Err("irq/isr metadata mismatch".to_string());
        }
        if cert.num_func_vars != self.num_func_vars
            || cert.num_exit_vars != self.num_exit_vars
            || cert.entry_func_node_len != self.entry_func_node_len
            || cert.ret_addr_node != self.ret_addr_node
        {
            return Err(format!(
                "var/node count mismatch: cert=({},{},{},{}) vs spec=({},{},{},{})",
                cert.num_func_vars,
                cert.num_exit_vars,
                cert.entry_func_node_len,
                cert.ret_addr_node,
                self.num_func_vars,
                self.num_exit_vars,
                self.entry_func_node_len,
                self.ret_addr_node,
            ));
        }
        if cert.func_nodes != self.func_nodes {
            return Err("func_nodes mismatch".to_string());
        }
        if cert.preconditions != self.preconditions {
            return Err("preconditions mismatch".to_string());
        }
        if cert.postconditions != self.postconditions {
            return Err("postconditions mismatch".to_string());
        }
        if cert.regions != self.regions {
            return Err("regions mismatch".to_string());
        }
        if cert.region_invs != self.region_invs {
            return Err("region_invs mismatch".to_string());
        }
        if cert.entry_core != self.entry_core || cert.entry_overrides != self.entry_overrides {
            return Err("entry_core/entry_overrides mismatch".to_string());
        }
        if cert.exit_core != self.exit_core || cert.exit_overrides != self.exit_overrides {
            return Err("exit_core/exit_overrides mismatch".to_string());
        }
        let alt_match = match (&cert.alt_exit, &self.alt_exit) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a.postconditions == b.postconditions
                    && a.exit_core == b.exit_core
                    && a.exit_overrides == b.exit_overrides
            }
            _ => false,
        };
        if !alt_match {
            return Err("alt_exit mismatch".to_string());
        }
        Ok(())
    }

    /// Return the bitmask of Win64 non-volatile GPRs (`RBX, RBP, RSI, RDI, R12..R15`) that are
    /// pure callee-saved `PubExpr(Var(v))` registers in this contract (i.e. identical in
    /// `entry_core`/`exit_core`/`alt_exit` and NOT referenced by any region, precondition,
    /// postcondition, or memory override).
    pub fn preserved_nonvol_mask(&self) -> u16 {
        let mut mask = 0u16;
        for &r in &WIN64_NONVOLATILE_REGS {
            if self.is_pure_preserved_nonvol_reg(r) {
                mask |= 1u16 << r;
            }
        }
        mask
    }

    pub fn is_pure_preserved_nonvol_reg(&self, reg: u8) -> bool {
        let base = (reg as usize) * 8;
        let AbsByte::PubExpr { node, byte_idx: 0 } = self.entry_core.regs[base] else {
            return false;
        };
        if !matches!(self.func_nodes.get(node as usize), Some(SymNode::Var(_))) {
            return false;
        }
        for k in 0..8usize {
            let expected = AbsByte::PubExpr {
                node,
                byte_idx: k as u8,
            };
            if self.entry_core.regs[base + k] != expected
                || self.exit_core.regs[base + k] != expected
            {
                return false;
            }
            if let Some(ref alt) = self.alt_exit {
                if alt.exit_core.regs[base + k] != expected {
                    return false;
                }
            }
        }
        // Ensure no other register, region, precondition, postcondition, or override uses `node`.
        for other_r in 0..16u8 {
            if other_r == reg {
                continue;
            }
            let ob = (other_r as usize) * 8;
            for k in 0..8usize {
                if matches!(self.entry_core.regs[ob + k], AbsByte::PubExpr { node: n, .. } if n == node)
                    || matches!(self.exit_core.regs[ob + k], AbsByte::PubExpr { node: n, .. } if n == node)
                {
                    return false;
                }
            }
        }
        if self
            .regions
            .iter()
            .any(|r| r.base_node == node || r.len_node == node)
        {
            return false;
        }
        if self
            .entry_pub_ranges
            .iter()
            .chain(self.exit_pub_ranges.iter())
            .chain(self.alt_exit_pub_ranges.iter())
            .any(|pr| pr.off_node == node || pr.len_node == node)
        {
            return false;
        }
        if self
            .entry_overrides
            .iter()
            .any(|o| matches!(o.val, AbsByte::PubExpr { node: n, .. } if n == node))
            || self
                .exit_overrides
                .iter()
                .any(|o| matches!(o.val, AbsByte::PubExpr { node: n, .. } if n == node))
        {
            return false;
        }
        let c_uses = |c: &Constraint| match *c {
            Constraint::Ule { a, b }
            | Constraint::Ult { a, b }
            | Constraint::Eq { a, b }
            | Constraint::Ne { a, b }
            | Constraint::NoOverflowAdd { a, b }
            | Constraint::RegionValid { base: a, len: b } => a == node || b == node,
            Constraint::Disjoint { b1, l1, b2, l2 } => {
                b1 == node || l1 == node || b2 == node || l2 == node
            }
            Constraint::FlagEq { flag_node, .. } => flag_node == node,
            Constraint::DivValid { lo, hi, div, .. } => lo == node || hi == node || div == node,
        };
        if self.preconditions.iter().any(c_uses) || self.postconditions.iter().any(c_uses) {
            return false;
        }
        true
    }

    /// Return a Verus-WF projection of `self` that drops pure callee-saved non-volatile GPRs
    /// not in `keep_nv_mask` from `PubExpr(v_cs)` to `AbsByte::Secret` (leaving all argument
    /// bindings, regions, preconditions, stack budget, and postconditions 100% intact).
    pub fn project_nonvol_mask(&self, keep_nv_mask: u16) -> DeclaredFnSpec {
        let mut out = self.clone();
        for &r in &WIN64_NONVOLATILE_REGS {
            if (keep_nv_mask & (1u16 << r)) == 0 && self.is_pure_preserved_nonvol_reg(r) {
                let base = (r as usize) * 8;
                for k in 0..8usize {
                    out.entry_core.regs[base + k] = AbsByte::Secret;
                    out.exit_core.regs[base + k] = AbsByte::Secret;
                    if let Some(ref mut alt) = out.alt_exit {
                        alt.exit_core.regs[base + k] = AbsByte::Secret;
                    }
                }
            }
        }
        out
    }

    /// Returns whether `Var(var_id)` is referenced anywhere in `entry_core`, `entry_overrides`,
    /// `regions`, `preconditions`, `postconditions`, `exit_core`, `exit_overrides`, or `alt_exit`.
    pub fn var_is_referenced(&self, var_id: u16) -> bool {
        let Some(vn_usize) = self
            .func_nodes
            .iter()
            .position(|&n| n == SymNode::Var(var_id))
        else {
            return false;
        };
        let node = vn_usize as u16;
        let check_regs = |regs: &[AbsByte; 128]| {
            regs.iter()
                .any(|b| matches!(*b, AbsByte::PubExpr { node: n, .. } if n == node))
        };
        let check_ovs = |ovs: &[TrackedMemByte]| {
            ovs.iter()
                .any(|o| matches!(o.val, AbsByte::PubExpr { node: n, .. } if n == node))
        };
        if check_regs(&self.entry_core.regs)
            || check_regs(&self.exit_core.regs)
            || check_ovs(&self.entry_overrides)
            || check_ovs(&self.exit_overrides)
        {
            return true;
        }
        if let Some(ref alt) = self.alt_exit {
            if check_regs(&alt.exit_core.regs) || check_ovs(&alt.exit_overrides) {
                return true;
            }
        }
        if self
            .regions
            .iter()
            .any(|r| r.base_node == node || r.len_node == node)
        {
            return true;
        }
        if self
            .entry_pub_ranges
            .iter()
            .chain(self.exit_pub_ranges.iter())
            .chain(self.alt_exit_pub_ranges.iter())
            .any(|pr| pr.off_node == node || pr.len_node == node)
        {
            return true;
        }
        if self.ret_addr_node == node {
            return true;
        }
        let c_uses = |c: &Constraint| match *c {
            Constraint::Ule { a, b }
            | Constraint::Ult { a, b }
            | Constraint::Eq { a, b }
            | Constraint::Ne { a, b }
            | Constraint::NoOverflowAdd { a, b }
            | Constraint::RegionValid { base: a, len: b } => a == node || b == node,
            Constraint::Disjoint { b1, l1, b2, l2 } => {
                b1 == node || l1 == node || b2 == node || l2 == node
            }
            Constraint::FlagEq { flag_node, .. } => flag_node == node,
            Constraint::DivValid { lo, hi, div, .. } => lo == node || hi == node || div == node,
        };
        if self.preconditions.iter().any(c_uses) || self.postconditions.iter().any(c_uses) {
            return true;
        }
        let flag_pub_uses = |f: AbsFlagPub| matches!(f, AbsFlagPub::Sym(n) if n == node);
        let flag_uses = |f: AbsFlag| matches!(f, AbsFlag::Sym(n) if n == node);
        let byte_pub_uses =
            |b: AbsBytePub| matches!(b, AbsBytePub::SymByte { node: bn, .. } if bn == node);
        // Also check compound DAG nodes that reference `node`.
        self.func_nodes.iter().any(|nd| match *nd {
            SymNode::Const(_) | SymNode::Var(_) => false,
            SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
                a == node || b == node || flag_pub_uses(cf_in)
            }
            SymNode::MulLo { a, b, .. }
            | SymNode::MulHi { a, b, .. }
            | SymNode::MulOvf { a, b, .. } => a == node || b == node,
            SymNode::ShiftVal { a, cnt, .. } | SymNode::ShiftFlag { a, cnt, .. } => {
                a == node || cnt == node
            }
            SymNode::DoubleShiftVal { dst, src, cnt, .. }
            | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
                dst == node || src == node || cnt == node
            }
            SymNode::UnaryVal { a, .. }
            | SymNode::UnaryFlag { a, .. }
            | SymNode::SignExt { a, .. }
            | SymNode::CqoVal { a, .. } => a == node,
            SymNode::BitSetVal { a, bit_off, .. } | SymNode::BtCf { a, bit_off, .. } => {
                a == node || bit_off == node
            }
            SymNode::AddrVal { base, index, .. } => base == Some(node) || index == Some(node),
            SymNode::Ite { cond, t_val, f_val } => {
                flag_pub_uses(cond) || t_val == node || f_val == node
            }
            SymNode::SetccVal { cond } => flag_pub_uses(cond),
            SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
                lo == node || hi == node || div == node
            }
            SymNode::LoadPub { addr, .. } => addr == node,
            SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } => [b0, b1, b2, b3, b4, b5, b6, b7]
                .into_iter()
                .any(byte_pub_uses),
            SymNode::CondCode {
                cf, pf, zf, sf, of, ..
            } => [cf, pf, zf, sf, of].into_iter().any(flag_uses),
        })
    }
}

/// Declared contract for a single steady-state unikernel module boundary.
#[derive(Clone, Debug)]
pub struct BoundaryModuleContract {
    pub id: BoundaryModuleId,
    pub fn_suffix: &'static str,
    pub entry_rip: u64,
    pub max_stack_bytes: u32,
    /// Primary canonical `FnSpec` for this module boundary.
    pub spec: DeclaredFnSpec,
    /// Optional additional `FnSpec` variants when a module's read-only `&[u8]` slice parameter
    /// can legally originate from either `.rdata` (`PublicRo`) or stack/heap (`StackArgRo`).
    pub alt_specs: Vec<DeclaredFnSpec>,
}

impl BoundaryModuleContract {
    pub fn new(id: BoundaryModuleId, spec: DeclaredFnSpec) -> Self {
        Self {
            id,
            fn_suffix: id.fn_suffix(),
            entry_rip: spec.entry_rip,
            max_stack_bytes: spec.max_stack_bytes,
            spec,
            alt_specs: Vec::new(),
        }
    }

    pub fn spec_variant(&self, variant: usize) -> Option<&DeclaredFnSpec> {
        if variant == 0 {
            Some(&self.spec)
        } else {
            self.alt_specs.get(variant - 1)
        }
    }

    pub fn num_variants(&self) -> usize {
        1 + self.alt_specs.len()
    }
}

/// Recorded compositional call discharged at a declared module boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryCallEdge {
    pub caller_name: String,
    pub callee_id: BoundaryModuleId,
    pub callee_rip: u64,
    pub spec_variant: usize,
    pub nonvol_mask: u16,
    pub caller_stack_len: u32,
    pub call_stack_headroom: u32,
    pub callee_max_stack_bytes: u32,
}

/// Table of declared M2 module contracts indexed by both `BoundaryModuleId` and entry RIP.
#[derive(Clone, Debug)]
pub struct BoundaryContractTable {
    pub m3_mode: bool,
    pub stack_top: u64,
    pub placement: uws_ct_dag::pe::SteadyStatePlacement,
    pub contracts: Vec<BoundaryModuleContract>,
    by_rip: HashMap<u64, usize>,
    by_id: HashMap<BoundaryModuleId, usize>,
}

impl Default for BoundaryContractTable {
    fn default() -> Self {
        Self::with_placement(uws_ct_dag::pe::SteadyStatePlacement::synthetic_default())
    }
}

impl BoundaryContractTable {
    #[allow(dead_code)]
    pub fn new(stack_top: u64) -> Self {
        Self::with_placement(uws_ct_dag::pe::SteadyStatePlacement {
            stack_top,
            ..uws_ct_dag::pe::SteadyStatePlacement::synthetic_default()
        })
    }

    pub fn with_placement(placement: uws_ct_dag::pe::SteadyStatePlacement) -> Self {
        Self {
            m3_mode: false,
            stack_top: placement.stack_top,
            placement,
            contracts: Vec::new(),
            by_rip: HashMap::new(),
            by_id: HashMap::new(),
        }
    }

    pub fn insert(&mut self, contract: BoundaryModuleContract) {
        let idx = self.contracts.len();
        self.by_rip.insert(contract.entry_rip, idx);
        self.by_id.insert(contract.id, idx);
        self.contracts.push(contract);
    }

    pub fn lookup_by_rip(&self, rip: u64) -> Option<&BoundaryModuleContract> {
        self.by_rip.get(&rip).map(|&idx| &self.contracts[idx])
    }

    pub fn lookup_by_id(&self, id: BoundaryModuleId) -> Option<&BoundaryModuleContract> {
        self.by_id.get(&id).map(|&idx| &self.contracts[idx])
    }

    #[allow(dead_code)]
    pub fn len(&self) -> usize {
        self.contracts.len()
    }

    #[allow(dead_code)]
    pub fn is_empty(&self) -> bool {
        self.contracts.is_empty()
    }
}

/// Standalone certified unit (either a declared module variant or `run_network` root)
/// along with its internal non-boundary helper certs and boundary stub references.
#[derive(Clone, Debug)]
pub struct CompositionalUnitCert {
    pub key: (u64, usize, u16),
    pub name: String,
    pub root_cert: OwnedFuncCert,
    /// Non-stub internal callees in `partial_funcs[1..]` (excluding ISR and boundary stubs).
    /// Keyed by their local index in `partial_funcs`.
    pub internal_callees: HashMap<u16, OwnedFuncCert>,
    /// Local `callee_idx` in `partial_funcs` -> `(boundary_rip, spec_variant, nonvol_mask)` for opaque stubs.
    pub stub_targets: HashMap<u16, (u64, usize, u16)>,
    /// Local `isr_idx` in `partial_funcs` (if ISR was present).
    pub local_isr_idx: Option<u16>,
    /// Boundary call edges discharged during certification of this unit.
    pub boundary_calls: Vec<BoundaryCallEdge>,
    /// Declared `FnSpec` for this unit (`None` for diverging root `run_network`).
    pub declared_spec: Option<DeclaredFnSpec>,
    /// Certified M3 root function certificate when synthesized in M3 mode.
    pub m3_root_cert: Option<OwnedFuncReleaseCert>,
    /// Internal non-boundary callee M3 certificates aligned by local index in `partial_funcs`.
    pub m3_internal_callees: HashMap<u16, OwnedFuncReleaseCert>,
}

/// Result of certifying a single M2 module against its declared contract (`verify_safety_module_on_pe`).
#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct ModuleCertResult {
    pub module_id: BoundaryModuleId,
    pub symbol_name: String,
    pub entry_rip: u64,
    pub elapsed_ms: u128,
    pub blocks: usize,
    pub internal_funcs: usize,
    pub declared_stack_bytes: u32,
    pub observed_stack_bytes: u32,
    pub boundary_calls: Vec<BoundaryCallEdge>,
    pub unit: CompositionalUnitCert,
    pub alt_units: Vec<CompositionalUnitCert>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_m3_module_timeout_secs_defaults_and_validates() {
        assert_eq!(
            parse_secrecy_module_timeout_secs(None).unwrap(),
            DEFAULT_MODULE_DEADLINE_SECS
        );
        assert_eq!(
            parse_secrecy_module_timeout_secs(Some("")).unwrap(),
            DEFAULT_MODULE_DEADLINE_SECS
        );
        assert_eq!(
            parse_secrecy_module_timeout_secs(Some("   ")).unwrap(),
            DEFAULT_MODULE_DEADLINE_SECS
        );
        assert_eq!(parse_secrecy_module_timeout_secs(Some("450")).unwrap(), 450);
        assert_eq!(
            parse_secrecy_module_timeout_secs(Some(" 600 \n")).unwrap(),
            600
        );
        assert!(parse_secrecy_module_timeout_secs(Some("0")).is_err());
        assert!(parse_secrecy_module_timeout_secs(Some("-5")).is_err());
        assert!(parse_secrecy_module_timeout_secs(Some("abc")).is_err());
    }
}
