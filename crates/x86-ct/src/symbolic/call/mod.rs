//! Unified interprocedural `Call` checker (`push` -> callee entry -> return transfer/wipe -> resume).

pub mod bind;
pub mod release_entry;
pub mod release_ret;
pub mod release_wipe;
pub mod transfer;

pub use bind::*;
pub use release_entry::*;
pub use release_ret::*;
pub use release_wipe::*;
pub use transfer::*;

pub(crate) use bind::{
    check_call_entry_region_invs_exec, check_call_region_invs_exec, check_callee_entry_overrides,
    check_callee_entry_regs, check_single_callee_region_bind,
};
pub(crate) use release_ret::check_m3_term_call;
pub(crate) use transfer::{
    apply_callee_mem_transfers_exec, callee_ret_map_flags_exec, map_callee_exit_regs_exec,
    prepare_call_arrays_exec,
};
#[cfg(verus_only)]
pub(crate) use transfer::{
    lemma_callee_ret_flag_eq, lemma_callee_ret_mem_perms_eq, lemma_callee_ret_single_addr_matches,
    lemma_term_call_flags_same_sym, spec_callee_ret_map_flag,
    spec_caller_invs_preserved_across_callee, trig_term_call_push,
};
