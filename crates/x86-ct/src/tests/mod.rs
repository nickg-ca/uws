pub(super) const CODE_BASE: u64 = 0x1000_0000;
pub(super) const RDATA_BASE: u64 = 0x2000_0000;
pub(super) const STACK_BASE: u64 = 0x3000_0000;
pub(super) const ARENA_BASE: u64 = 0x4000_0000;
pub(super) const SENTINEL_RIP: u64 = 0xDEAD_0000;

mod concrete;
mod isa_formal_corners;
mod safety_cfi;
mod secrecy;
mod symbolic;
