//! Verus-verified `#![no_std]` 4-level `x86_64` `W^X` page-table builder.
//!
//! Replaces the ad-hoc page-table construction previously inside the unverified
//! `crates/kernel/src/mmu.rs` boot shim so that only the minimal `CR0`/`CR3`/`CR4`/
//! `EFER`/`CPUID`/`invlpg` hardware register transitions and PE header volatile reads
//! remain in `H-BOOT-1`.
//!
//! # Key Machine-Checked Theorems
//!
//! * **Global `W^X`** (`lemma_wf_implies_global_wx`): for every `vaddr: u64`,
//!   [`spec_translate_4level_arena`] never produces `writable && executable`.
//! * **Supervisor-only & bounded physical address** (`lemma_wf_implies_supervisor_only`):
//!   every mapped translation has `user == false` (justifying `CR4.SMEP` / `CR4.SMAP`),
//!   `global == false` (ensuring `invlpg` invalidation), `phys != 0`, and
//!   `phys < spec_phys_limit(max_phys_bits)` (no reserved PTE bits).
//! * **Null & stack guard pages unmapped**: `build_kernel_page_tables` ensures
//!   `0x0..0x1000`, `k_guard`, `k_top_guard`, and `df_guard` all translate to `None`.
//! * **Exact section, stack, notify-page, and ISR-page permissions**: PE headers and `.rdata`
//!   map identity `R--`, `.text` maps identity `R-X`, `.data`/`.bss`/usable stacks
//!   map identity `RW- | NX`, `map_notify_page_fixed_checked` maps
//!   `MMIO_NOTIFY_BASE` (`0x1_6000_0000..+4096`) to the requested physical page, and
//!   `map_isr_page_fixed_checked` maps `MMIO_ISR_BASE` (`0x1_6000_1000..+4096`) as
//!   read-only, non-executable, supervisor-only (uncacheable when requested, with no
//!   `PTE_WRITABLE` or `PTE_DIRTY`) without disturbing `W^X`, guard pages, or any other
//!   virtual page.
//! * **Arena memory safety & non-aliasing**: every allocated table index stays in
//!   `0..pool_used <= PT_POOL_PAGES`, with unique parent ownership across strictly
//!   decreasing levels (`PML4 -> PDPT -> PD -> PT`).
//! * **2 MiB hugepage splitting soundness** (`lemma_split_2mb_preserves_translation`):
//!   models `PTE_PS` in [`spec_translate_4level`] and proves splitting a 2 MiB leaf
//!   into 512 4 KiB leaves with a permissive parent PDE (`P | W`, `NX = 0`, `PS = 0`)
//!   preserves every 4 KiB translation identically.

#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_braces)]
#![allow(
    clippy::too_many_arguments,
    clippy::question_mark,
    clippy::manual_range_contains,
    clippy::len_zero,
    clippy::collapsible_if
)]

use vstd::prelude::*;

verus! {

global size_of usize == 8;

} // verus!

mod builder;
mod pe;
mod smp;
mod walk;

#[cfg(test)]
mod tests;

pub use builder::{
    BuildSummary, KernelMemoryLayout, MAX_PE_SECTIONS, PageTableArena, PeSectionSpec,
    build_split_2mb_pt,
};
#[cfg(verus_only)]
pub use builder::{
    lemma_build_preserves_global_wx, lemma_isr_preserves_global_wx,
    lemma_notify_preserves_global_wx, lemma_split_2mb_preserves_translation,
    lemma_wf_implies_global_wx, lemma_wf_implies_supervisor_only, spec_flags_for_section,
    spec_isr_flags, spec_notify_flags, spec_page_in_range, spec_translate_4level_arena,
};
pub use pe::{
    IMAGE_DOS_MAGIC, IMAGE_NT_SIGNATURE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_WRITE,
    PE_HEADER_PAGE_BYTES, PE32_PLUS_MAGIC, is_pe32_plus_header_page, parse_pe32_plus_headers,
};
#[cfg(verus_only)]
pub use pe::{spec_is_pe32_plus_header_page, spec_read_u16_le, spec_read_u32_le};
pub use smp::{
    ApFixedMappings, ApRemapEntry, BuddyPodConfig, MAX_POD_VAULT_UNMAPPED_RANGES, MAX_SMP_CORES,
    PhysRange, PodVaultConfig, SingleWriterPage, SingleWriterRange, SmpVmaKind, VmaRange,
    build_ap_page_tables, lock_vma_range_ro, map_buddy_slabs_checked, unmap_vma_range,
    verify_buddy_pods_isolated_exec, verify_pod_vault_isolated_exec,
    verify_smp_arenas_isolated_exec,
};
#[cfg(verus_only)]
pub use smp::{
    spec_arena_ad_preset, spec_buddy_config_valid, spec_buddy_core_paired, spec_buddy_peer,
    spec_buddy_pods_isolated, spec_core_rx_slab_pa, spec_is_any_arena_pt_frame,
    spec_is_arena_pt_frame, spec_pa_in_buddy_slab, spec_phys_ranges_to_set,
    spec_pod_vault_config_valid, spec_pod_vault_isolated, spec_same_pod, spec_smp_arenas_isolated,
    spec_sw_ranges_to_seq, spec_vma_range_valid, theorem_smp_buddy_pod_isolation,
    theorem_smp_pod_vault_isolation, theorem_smp_same_vma_cr3_isolation,
};
pub use walk::{
    AP_ARENA_AUDIT_BASE, BOOT_SCRATCH_BASE, BOOT_SEED_BASE, BUDDY_CT_PAGES, BUDDY_GUARD_PAGES,
    BUDDY_GUARD_VMA, BUDDY_PUB_PAGES, BUDDY_RX_CT_VMA, BUDDY_RX_PUB_VMA, BUDDY_RX_SEC_VMA,
    BUDDY_SEC_PAGES, BUDDY_SLAB_BYTES, BUDDY_SLAB_PAGES, BUDDY_TX_CT_VMA, BUDDY_TX_PUB_VMA,
    BUDDY_TX_SEC_VMA, CANONICAL_LOWER_LIMIT, CANONICAL_UPPER_START, CORE0_CTRL_READ_BASE,
    CORE0_CTRL_WRITE_BASE, INTER_BASE_FLAGS, INTER_FLAGS, MAX_PHYS_BITS, MIN_PHYS_BITS,
    MMIO_ISR_BASE, MMIO_LAPIC_BASE, MMIO_NOTIFY_BASE, MMIO_NOTIFY_LEN, MmuError, PAGE_MASK,
    PAGE_SIZE, PD_HUGE_MASK, PD_HUGE_PAT_BIT, PD_HUGE_RSVD_MASK, PD_HUGE_RSVD_OR_PAT_MASK,
    PDPT_HUGE_MASK, PDPT_HUGE_RSVD_MASK, PT_ENTRIES, PT_POOL_PAGES, PTE_ACCESSED, PTE_DIRTY,
    PTE_GLOBAL, PTE_NX, PTE_PAT_4K, PTE_PCD, PTE_PRESENT, PTE_PS, PTE_PWT, PTE_USER, PTE_WRITABLE,
    PageTable, Translation,
};
#[cfg(verus_only)]
pub use walk::{
    NodeLevel, ParentRef, spec_arena_table_phys, spec_is_canonical_48, spec_is_canonical_lower,
    spec_leaf_wx_ok, spec_pd_idx, spec_pdpt_idx, spec_phys_limit, spec_phys_to_idx, spec_pml4_idx,
    spec_pt_idx, spec_translate_4level,
};
