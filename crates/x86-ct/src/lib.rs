//! Verus-verified `x86_64` machine-code constant-time (non-interference) verifier.

#![no_std]
#![forbid(unsafe_code)]
#![allow(
    unused_braces,
    unused_imports,
    unused_variables,
    unused_assignments,
    non_shorthand_field_patterns
)]
#![allow(
    clippy::too_many_arguments,
    clippy::question_mark,
    clippy::manual_range_contains,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::match_like_matches_macro,
    clippy::needless_return,
    clippy::needless_range_loop,
    clippy::unreadable_literal,
    clippy::manual_map,
    clippy::manual_is_multiple_of,
    clippy::len_zero,
    clippy::type_complexity,
    clippy::int_plus_one,
    clippy::if_same_then_else,
    clippy::needless_bool
)]

pub mod concrete;
pub mod isa;
pub mod symbolic;

#[cfg(test)]
mod tests;
