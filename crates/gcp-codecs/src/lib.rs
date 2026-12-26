//! Verus-verified constant-time Base64 (RFC 4648) decoder, JSON string field
//! extractor, `TlsSecretBundle` v2 (`UWSTLS02`) codec, HTTP/1.1 response
//! de-framer, and GCP Metadata / Secret Manager HTTP/1.1 request builders.
//!
//! Operates in `#![no_std]` with zero heap allocations and `#![forbid(unsafe_code)]`.

#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_braces)]
#![allow(
    clippy::too_many_arguments,
    clippy::question_mark,
    clippy::manual_range_contains,
    clippy::implicit_saturating_add,
    clippy::len_zero,
    clippy::needless_lifetimes,
    clippy::assign_op_pattern,
    clippy::collapsible_if,
    clippy::new_without_default,
    clippy::manual_rotate,
    clippy::int_plus_one,
    clippy::identity_op,
    clippy::erasing_op,
    clippy::needless_range_loop,
    clippy::manual_memcpy,
    clippy::unreadable_literal,
    clippy::manual_is_multiple_of,
    clippy::manual_clamp,
    clippy::manual_map,
    clippy::implicit_saturating_sub,
    clippy::unnecessary_cast
)]

pub mod base64;
pub mod bundle;
pub mod ct;
pub mod gcp_http;
pub mod http_deframe;
pub mod json;

#[cfg(test)]
mod tests;

pub use base64::{b64std_decode_byte_ct, base64_decode_strict_ct};
pub use bundle::{
    TlsSecretBundleHeaderV2, cert_entries_contain_staging_ca, encode_tls_secret_bundle_v2,
    parse_tls_secret_bundle_v2, sm_bundle_v2_public_ranges, validate_tls_secret_bundle_hdr_v2_ct,
};
pub use ct::{
    ct_and_bool, ct_and1, ct_eq_u8, ct_eq_u16, ct_eq_usize, ct_in_range_u8, ct_lt_u8, ct_lt_u16,
    ct_lt_usize, ct_not1, ct_or1, ct_select_u8, ct_select_u16, ct_select_usize,
};
pub use gcp_http::{
    ascii_to_lower, build_metadata_guest_attr_put_request, build_metadata_token_request,
    build_secret_manager_access_request, contains_ascii_case_insensitive, format_u64_dec,
    format_usize_dec, hex_nibble,
};
pub use http_deframe::{
    HttpFramingDesc, MAX_HTTP_CHUNKS, MAX_HTTP_RESP_LEN, http_copy_body_from_desc, http_deframe_ct,
};
pub use json::{JSON_CT_EMPTY_SHIFT, json_extract_string_field_ct};

#[cfg(verus_only)]
pub use base64::{
    spec_b64std_char, spec_b64std_val, spec_b64url_char, spec_base64_decode_strict,
    spec_base64_decode_strict_byte, spec_base64_decode_strict_len, spec_base64_decode_strict_valid,
    spec_base64_quartet_valid,
};
#[cfg(verus_only)]
pub use gcp_http::spec_http_status_code;
#[cfg(verus_only)]
pub use http_deframe::spec::{
    SpecHttpFraming, SpecHttpState, lemma_spec_http_deframe_complete_sound, spec_ascii_to_lower,
    spec_chunked_word, spec_cl_prefix, spec_concat_chunks, spec_hex_nibble, spec_http_chunk_step,
    spec_http_deframe, spec_http_finalize, spec_http_hdr_step, spec_http_init_state, spec_http_run,
    spec_http_status_step, spec_http_step, spec_http_with_status, spec_http1_lit,
    spec_step_chunked_word, spec_step_prefix_15, spec_step_prefix_18, spec_sum_chunk_lens,
    spec_te_prefix,
};
#[cfg(verus_only)]
pub use http_deframe::{spec_http_geom_ok, spec_status_prefix_ok};
#[cfg(verus_only)]
pub use json::{
    SpecJsonState, spec_compaction_slot, spec_is_json_ws, spec_json_extract_string_field,
    spec_json_run, spec_json_step, spec_pow2,
};
