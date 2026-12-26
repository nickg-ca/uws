//! Verus-verified HTTP/1.1 request parser, path resolver, content-encoding /
//! ETag negotiator, and zero-copy response streamer for `uws`.
//!
//! # Design
//!
//! * `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation.
//! * Verified with Verus (`cargo xtask verify`):
//!   - [`find_header_end`] locates `\r\n\r\n` iff present and proves in-bounds offsets.
//!   - [`parse_request`] parses `GET` / `HEAD` HTTP/1.x requests, strips query
//!     strings, rejects path traversal (`..`), and parses `Accept-Encoding` and
//!     `If-None-Match` headers without panic, overflow, or out-of-bounds access.
//!   - [`plan_response`] resolves exact paths and directory index paths (`/`,
//!     `/posts/slug/`, `/posts/slug` -> `/posts/slug/index.html`) against a
//!     verified [`uws_content_format::Content`] table, negotiates `br` / `gzip`
//!     / `identity`, handles `If-None-Match` -> `304 Not Modified`, and formats
//!     `Content-Length`.
//!   - [`ResponsePlan::copy_range`] streams arbitrary byte windows `[offset..]`
//!     of the response directly from `.rodata` into a caller buffer (such as a
//!     TCP segment payload or TLS record) with proven bounds and progress.

#![no_std]
#![forbid(unsafe_code)]
#![allow(
    unused_braces,
    clippy::too_many_arguments,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::manual_range_contains,
    clippy::len_zero,
    clippy::needless_lifetimes,
    clippy::assign_op_pattern,
    clippy::len_without_is_empty
)]

use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub const MAX_HEADER_BYTES: usize = 16384;
pub const MAX_INDEX_PATH_LEN: usize = 256;

pub const METHOD_GET: u8 = 1;
pub const METHOD_HEAD: u8 = 2;

pub const ENC_IDENTITY: u8 = 0;
pub const ENC_GZIP: u8 = 1;
pub const ENC_BR: u8 = 2;

pub const PARSE_INCOMPLETE: u8 = 0;
pub const PARSE_OK: u8 = 1;
pub const PARSE_BAD_REQUEST: u8 = 2;
pub const PARSE_METHOD_NOT_ALLOWED: u8 = 3;

} // verus!

mod auth;
mod parse;
mod response;

pub use auth::{
    authenticate_and_redact_origin_verify_ct, ct_barrier_u8, ct_barrier_usize,
    verify_origin_token_64_ct, verify_origin_token_ct,
};
#[cfg(verus_only)]
pub use auth::{
    spec_first_crlfcrlf, spec_has_crlfcrlf, spec_is_crlfcrlf_at, spec_is_ows,
    spec_is_wf_xov_line_eq, spec_is_wf_xov_val_at, spec_is_xov_header_colon,
    spec_is_xov_header_prefix, spec_is_xov_header_prefix_at, spec_is_xov_value_byte,
    spec_xov_authenticated, spec_xov_authenticated_at, spec_xov_authenticated_ls,
    spec_xov_first_wf_inv, spec_xov_limit, spec_xov_name_byte, spec_xov_wf_progress,
};

pub use parse::{
    ParsedRequest, ParsedRequestRange, ascii_lower, contains_subslice,
    contains_subslice_ignore_ascii_case, find_byte, find_crlf, find_header_end, has_dotdot,
    is_visible_ascii_slice, parse_request, parse_request_ranges, slice_eq,
    slice_eq_ignore_ascii_case, trim_ascii_ws,
};
#[cfg(verus_only)]
pub use parse::{spec_ascii_lower, spec_is_crlf_crlf, spec_is_dotdot_at, spec_is_visible_ascii};

pub use response::{
    BODY_ENC_BR, BODY_ENC_GZIP, BODY_ENC_IDENTITY, CACHED_HDR_CAP, CachedResponse, ResponsePlan,
    etag_matches_inm, extract_etag, format_content_length_header,
    format_content_length_header_into, plan_cached_response, plan_cached_response_authenticated,
    plan_cached_response_from_ranges, plan_cached_response_from_ranges_preauth,
    plan_cached_response_from_ranges_preauth_into, plan_response, plan_response_authenticated,
    resolve_content_entry,
};

#[cfg(test)]
mod tests;
