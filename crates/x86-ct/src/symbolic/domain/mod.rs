//! Symbolic relational abstract domain, unified expression/flag DAG, memory region
//! partition model, and arithmetic/bitvector proof-step checker for `uws-x86-ct`.

pub mod dag;
pub mod invariants;
pub mod proof_lemmas;
pub mod proof_rules_adv;
pub mod proof_rules_basic;
pub mod regions;

pub use dag::*;
pub use invariants::*;
pub use proof_lemmas::*;
pub use proof_rules_adv::*;
pub use proof_rules_basic::*;
pub use regions::*;

#[cfg(verus_only)]
pub(crate) use invariants::lemma_region_invs_hold_region_eq;
