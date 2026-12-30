//! Architectural `x86_64` 4-level page-table definitions, flag constants, and
//! pure translation specification (`spec_translate_4level`).
//!
//! Models canonical lower-half checks, `Present`, `Writable` (AND across levels),
//! `Executable` (`!NX` across levels), `User` (AND across levels), `PWT`, `PCD`,
//! `Global`, 1 GiB PDPTE hugepages (`PTE_PS`), 2 MiB PDE hugepages (`PTE_PS`),
//! and 4 KiB PTE leaves.

use vstd::prelude::*;

verus! {

pub const PAGE_SIZE: usize = 4096;
pub const PT_ENTRIES: usize = 512;

/// Number of 4 KiB intermediate page-table pages statically reserved in `.bss`.
///
/// Sizing analysis:
/// - The kernel maps only its contiguous PE image, up to two 64 KiB Virtio MMIO
///   windows (`common_cfg`, `device_cfg`), and the fixed 4 KiB pages starting at
///   `MMIO_NOTIFY_BASE` (`8 KiB` = 2 pages), `MMIO_ISR_BASE`, `MMIO_LAPIC_BASE`,
///   `BOOT_SEED_BASE`, `CORE0_CTRL_READ_BASE`, and `CORE0_CTRL_WRITE_BASE` (all
///   sharing the same PML4/PDPT/PD/PT page).
/// - Worst-case post-boot MMIO allocation consumes at most 15 tables (two 64 KiB
///   BARs each straddling a 512 GiB boundary = 2 * 6, plus the fixed-VMA PT path
///   = 3, zero extra PT pool pages for adjacent fixed-VMA pages).
/// - Reserving 128 tables (512 KiB `.bss`, 0 bytes on disk) leaves >= 113 tables
///   for the PE image (> 200 MiB contiguous image even across 512 GiB boundaries).
pub const PT_POOL_PAGES: usize = 128;

/// Fixed virtual address for the 8 KiB Virtio-net notify window (`[H-1]`,
/// `0x1_6000_0000..0x1_6000_2000`: page 0 = RX notify, page 1 = TX notify),
/// matching `uws_ct_dag::pe::MMIO_NOTIFY_BASE`.
pub const MMIO_NOTIFY_BASE: usize = 0x1_6000_0000;

/// Length in bytes of the fixed Virtio-net notify window (`8 KiB`, 2 x 4 KiB pages).
pub const MMIO_NOTIFY_LEN: usize = 2 * PAGE_SIZE;

/// Fixed virtual address for the 4 KiB Virtio-net read-to-clear ISR status page,
/// immediately after the 8 KiB [`MMIO_NOTIFY_BASE`] window so all fixed-VMA pages
/// share the exact same PML4/PDPT/PD/PT page (0 extra `PT_POOL_PAGES`).
pub const MMIO_ISR_BASE: usize = 0x1_6000_2000;

/// Fixed virtual address for the 4 KiB Local APIC MMIO page (`RW- | UC | NX`),
/// sharing the same `PML4[0] -> PDPT[5] -> PD[0] -> PT` page as the Virtio MMIO pages.
pub const MMIO_LAPIC_BASE: usize = 0x1_6000_3000;

/// Fixed virtual address for the 4 KiB read-only public boot-seed page
/// (`R-- | NX`, containing zero secrets).
pub const BOOT_SEED_BASE: usize = 0x1_6000_4000;

/// Fixed virtual address for Core 0's read-only broadcast control page (`R-- | NX`),
/// readable by all cores via a lock-free seqlock.
pub const CORE0_CTRL_READ_BASE: usize = 0x1_6000_5000;

/// Fixed virtual address for Core 0's writable broadcast control alias (`RW- | NX`);
/// APs map an isolated per-core dummy page or leave this page unmapped.
pub const CORE0_CTRL_WRITE_BASE: usize = 0x1_6000_6000;

/// Fixed virtual address for the temporary boot-only AP cloning scratch window
/// (`0x1_6010_0000..+520 KiB`, inside `PD[256]`), unmapped before entering `serve_loop`.
pub const BOOT_SCRATCH_BASE: usize = 0x1_6010_0000;

/// Number of 4 KiB pages in each buddy slab's public header/control slice (`16 KiB`).
pub const BUDDY_PUB_PAGES: usize = 4;
/// Number of 4 KiB pages in each buddy slab's secret key/state slice (`8 KiB`).
pub const BUDDY_SEC_PAGES: usize = 2;
/// Number of 4 KiB pages in each buddy slab's ciphertext/DMA ring slice (`256 KiB`).
pub const BUDDY_CT_PAGES: usize = 64;
/// Total contiguous 4 KiB pages per core's buddy slab (`4 + 2 + 64 = 70` pages = `280 KiB`).
pub const BUDDY_SLAB_PAGES: usize = 70;
/// Total contiguous byte length of one core's buddy slab (`280 KiB` = `0x4_6000`).
pub const BUDDY_SLAB_BYTES: usize = 0x4_6000;

/// Fixed virtual address for a core's writable Buddy TX public slice
/// (`PML4[0] -> PDPT[5] -> PD[257]`, `16 KiB` = 4 pages, `RW- | NX`).
pub const BUDDY_TX_PUB_VMA: usize = 0x1_6020_0000;
/// Fixed virtual address for a core's writable Buddy TX secret slice (`8 KiB` = 2 pages, `RW- | NX`).
pub const BUDDY_TX_SEC_VMA: usize = 0x1_6020_4000;
/// Fixed virtual address for a core's writable Buddy TX ciphertext/DMA slice
/// (`256 KiB` = 64 pages, `RW- | NX`).
pub const BUDDY_TX_CT_VMA: usize = 0x1_6020_6000;

/// Start of the `1,768 KiB` (`442`-page) unmapped guard region separating TX and RX buddy slabs
/// (`0x1_6024_6000..0x1_6040_0000`, remaining entries of `PD[257]`).
pub const BUDDY_GUARD_VMA: usize = 0x1_6024_6000;
/// Number of unmapped 4 KiB guard pages between TX and RX buddy slabs (`512 - 70 = 442` pages).
pub const BUDDY_GUARD_PAGES: usize = 442;

/// Fixed virtual address for a core's read-only Buddy RX public slice
/// (`PML4[0] -> PDPT[5] -> PD[258]`, `16 KiB` = 4 pages, `R-- | NX`).
pub const BUDDY_RX_PUB_VMA: usize = 0x1_6040_0000;
/// Fixed virtual address for a core's read-only Buddy RX secret slice (`8 KiB` = 2 pages, `R-- | NX`).
pub const BUDDY_RX_SEC_VMA: usize = 0x1_6040_4000;
/// Fixed virtual address for a core's read-only Buddy RX ciphertext/DMA slice
/// (`256 KiB` = 64 pages, `R-- | NX`).
pub const BUDDY_RX_CT_VMA: usize = 0x1_6040_6000;

/// Fixed virtual address base for Core 0's read-only AP `PageTableArena` audit aliases
/// (`PML4[0] -> PDPT[5] -> PD[259]`), strictly disjoint from `BOOT_SCRATCH_BASE` (`PD[256]`)
/// and both buddy slabs (`PD[257]`/`PD[258]`).
pub const AP_ARENA_AUDIT_BASE: usize = 0x1_6060_0000;

/// Exclusive upper bound of lower-half canonical 48-bit virtual addresses (`1 << 47`).
/// Addresses in `[0x0000_8000_0000_0000, 0xffff_7fff_ffff_ffff]` are non-canonical
/// under 4-level `x86_64` paging and fault with `#GP` on dereference.
pub const CANONICAL_LOWER_LIMIT: u64 = 0x0000_8000_0000_0000;

/// Inclusive lower bound of upper-half canonical 48-bit virtual addresses.
/// Addresses in `[0xffff_8000_0000_0000, 0xffff_ffff_ffff_ffff]` (`PML4[256..512]`)
/// are canonical under 4-level `x86_64` paging and walked by hardware.
pub const CANONICAL_UPPER_START: u64 = 0xffff_8000_0000_0000;

/// Architectural minimum `MAXPHYADDR` assumed when `CPUID.80000008H` is absent.
pub const MIN_PHYS_BITS: u8 = 36;
/// Architectural maximum physical address width encoded in 4-level `x86_64` PTEs.
pub const MAX_PHYS_BITS: u8 = 52;

pub const PTE_PRESENT: u64 = 0x0000_0000_0000_0001;
pub const PTE_WRITABLE: u64 = 0x0000_0000_0000_0002;
pub const PTE_USER: u64 = 0x0000_0000_0000_0004;
pub const PTE_PWT: u64 = 0x0000_0000_0000_0008;
pub const PTE_PCD: u64 = 0x0000_0000_0000_0010;
/// Bit 5: `A` (Accessed) bit, set by hardware on page-table walks when initially 0.
pub const PTE_ACCESSED: u64 = 0x0000_0000_0000_0020;
/// Bit 6: `D` (Dirty) bit, set by hardware on writes to a writable leaf entry when initially 0.
pub const PTE_DIRTY: u64 = 0x0000_0000_0000_0040;
/// Bit 7: `PS` (Page Size) in PDPTE (1 GiB) / PDE (2 MiB); `PAT` in 4 KiB PTE.
pub const PTE_PS: u64 = 0x0000_0000_0000_0080;
/// Alias for bit 7 on a 4 KiB leaf PTE (`PAT`).
pub const PTE_PAT_4K: u64 = 0x0000_0000_0000_0080;
pub const PTE_GLOBAL: u64 = 0x0000_0000_0000_0100;
pub const PTE_NX: u64 = 0x8000_0000_0000_0000;

/// Bits 51:12 — physical page-frame address mask in a 4 KiB PTE or table pointer.
pub const PAGE_MASK: u64 = 0x000f_ffff_ffff_f000;
/// Bits 51:21 — physical page-frame address mask in a 2 MiB PDE (`PTE_PS == 1`).
pub const PD_HUGE_MASK: u64 = 0x000f_ffff_ffe0_0000;
/// Bits 51:30 — physical page-frame address mask in a 1 GiB PDPTE (`PTE_PS == 1`).
pub const PDPT_HUGE_MASK: u64 = 0x000f_ffff_c000_0000;
/// Bits 29:13 — reserved must-be-zero bits in a 1 GiB `PTE_PS` PDPTE (Intel SDM Vol. 3A Table 4-15).
pub const PDPT_HUGE_RSVD_MASK: u64 = 0x0000_0000_3fff_e000;
/// Bits 20:13 — reserved must-be-zero bits in a 2 MiB `PTE_PS` PDE (Intel SDM Vol. 3A Table 4-17).
pub const PD_HUGE_RSVD_MASK: u64 = 0x0000_0000_001f_e000;
/// Bit 12 — `PAT` bit in a 1 GiB PDPTE or 2 MiB PDE (`PTE_PS == 1`).
pub const PD_HUGE_PAT_BIT: u64 = 0x0000_0000_0000_1000;
/// Combined reserved (20:13) and `PAT` (12) bits in a 2 MiB `PTE_PS` PDE.
pub const PD_HUGE_RSVD_OR_PAT_MASK: u64 = 0x0000_0000_001f_f000;

/// Base supervisor-only flags required on intermediate PML4/PDPT/PD entries
/// (ignoring hardware-managed `PTE_ACCESSED` and `PTE_DIRTY` bits).
pub const INTER_BASE_FLAGS: u64 = 0x0000_0000_0000_0003; // PTE_PRESENT | PTE_WRITABLE

/// Permissive supervisor-only flags installed on intermediate PML4/PDPT/PD entries.
/// Pre-sets `PTE_ACCESSED` so hardware page walks perform zero writes to `ARENA`
/// (Intel SDM Vol. 3A §4.8). Leaf 4 KiB PTEs determine effective `Writable`, `NX`, `PWT`, and `PCD`.
pub const INTER_FLAGS: u64 = 0x0000_0000_0000_0023; // PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED

/// Allowed non-address flag bits for a valid 4 KiB leaf PTE in this builder.
/// Includes hardware-managed `PTE_ACCESSED` (`0x20`) and `PTE_DIRTY` (`0x40`).
pub const ALLOWED_LEAF_FLAGS: u64 = 0x8000_0000_0000_007b; // P | W | PWT | PCD | A | D | NX

/// A single 4 KiB-aligned `x86_64` page-table page containing 512 64-bit entries.
#[repr(C, align(4096))]
pub struct PageTable {
    pub entries: [u64; PT_ENTRIES],
}

impl PageTable {
    /// Compile-time zero-initialized page table suitable for `.bss` placement.
    pub const fn zeroed() -> (pt: PageTable)
        ensures
            forall|i: int| 0 <= i < PT_ENTRIES ==> pt.entries@[i] == 0u64,
    {
        PageTable { entries: [0u64; PT_ENTRIES] }
    }
}

/// Level of an allocated intermediate table inside `PageTableArena::pool`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NodeLevel {
    Pdpt,
    Pd,
    Pt,
}

/// Ghost ownership record proving every allocated pool slot has a unique parent slot.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ParentRef {
    pub level: NodeLevel,
    /// Ignored (`-1`) for `Pdpt` (whose parent is `pml4`); pool index for `Pd`/`Pt`.
    pub parent_idx: int,
    /// Entry slot index (`0..512`) within the parent table.
    pub slot: int,
}

/// Effective result of an `x86_64` 4-level page-table walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Translation {
    pub phys: u64,
    pub writable: bool,
    pub executable: bool,
    pub user: bool,
    pub pwt: bool,
    pub pcd: bool,
    pub global: bool,
    /// True when terminated by a 1 GiB PDPTE or 2 MiB PDE (`PTE_PS == 1`).
    pub is_huge: bool,
}

/// Explicit failure reasons returned by the verified page-table builder.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MmuError {
    InvalidPoolBase,
    InvalidPhysBits,
    PoolExhausted,
    NonCanonicalAddress,
    PhysOutOfRange,
    UnalignedAddress,
    AddressOverflow,
    InvalidFlags,
    WxViolation,
    OverlapsNullPage,
    OverlapsGuardPage,
    OverlapsKernelImage,
    OverlapsNotifyPage,
    OverlapsIsrPage,
    OverlapsUnexpectedMapping,
    RwxSection,
    OverlappingSections,
    InvalidPeLayout,
    InvalidNotifyLength,
    InvalidIsrLength,
    HugePageEncountered,
    VerificationFailed,
}

pub open spec fn spec_is_canonical_lower(vaddr: u64) -> bool {
    vaddr < CANONICAL_LOWER_LIMIT
}

/// True iff `vaddr` is a canonical 48-bit `x86_64` virtual address (lower or upper half).
pub open spec fn spec_is_canonical_48(vaddr: u64) -> bool {
    vaddr < CANONICAL_LOWER_LIMIT || vaddr >= CANONICAL_UPPER_START
}

/// Exclusive upper bound `2^bits` for physical addresses given `bits` in `36..=52`.
pub open spec fn spec_phys_limit(bits: u8) -> int {
    (1u64 << (bits as u64)) as int
}

pub open spec fn spec_pml4_idx(vaddr: u64) -> int {
    ((vaddr >> 39u64) & 0x1ffu64) as int
}

pub open spec fn spec_pdpt_idx(vaddr: u64) -> int {
    ((vaddr >> 30u64) & 0x1ffu64) as int
}

pub open spec fn spec_pd_idx(vaddr: u64) -> int {
    ((vaddr >> 21u64) & 0x1ffu64) as int
}

pub open spec fn spec_pt_idx(vaddr: u64) -> int {
    ((vaddr >> 12u64) & 0x1ffu64) as int
}

pub open spec fn spec_page_off_4k(vaddr: u64) -> u64 {
    vaddr & 0xfffu64
}

pub open spec fn spec_page_off_2m(vaddr: u64) -> u64 {
    vaddr & 0x1f_ffffu64
}

pub open spec fn spec_page_off_1g(vaddr: u64) -> u64 {
    vaddr & 0x3fff_ffffu64
}

pub open spec fn spec_arena_table_phys(pool_base: u64, idx: int) -> u64 {
    (pool_base as int + idx * 4096) as u64
}

pub open spec fn spec_phys_to_idx(pool_base: u64, phys: u64) -> int {
    (phys as int - pool_base as int) / 4096
}

/// A leaf entry obeys `W^X` iff it is not simultaneously writable and executable (`!NX`).
pub open spec fn spec_leaf_wx_ok(entry: u64) -> bool {
    !(((entry & PTE_WRITABLE) != 0) && ((entry & PTE_NX) == 0))
}

/// Check that leaf flags are valid, supervisor-only, non-global, non-PAT, and strictly `W^X`.
pub open spec fn spec_valid_leaf_flags(flags: u64) -> bool {
    &&& (flags & PTE_PRESENT) != 0
    &&& (flags & !ALLOWED_LEAF_FLAGS) == 0
    &&& spec_leaf_wx_ok(flags)
}

/// Full architectural 4-level `x86_64` page-table walk over `(pml4, pool)`.
///
/// Handles 48-bit canonical (lower and upper half) filtering, `PTE_PS` 1 GiB/2 MiB
/// hugepages (including `#PF(RSVD)` reserved-bit checks on bits 29:13 / 20:13), and
/// exact `x86_64` permission composition (`Writable = AND`, `User = AND`,
/// `Executable = !NX AND`).
pub open spec fn spec_translate_4level(
    pml4: &PageTable,
    pool: &[PageTable; PT_POOL_PAGES],
    pool_base: u64,
    pool_used: int,
    vaddr: u64,
) -> Option<Translation> {
    if !spec_is_canonical_48(vaddr) {
        None
    } else {
        let pml4e = pml4.entries@[spec_pml4_idx(vaddr)];
        if (pml4e & PTE_PRESENT) == 0 {
            None
        } else {
            let pdpt_idx = spec_phys_to_idx(pool_base, pml4e & PAGE_MASK);
            if !(0 <= pdpt_idx < pool_used) || (pml4e & PTE_PS) != 0 {
                None
            } else {
                let pdpte = pool@[pdpt_idx].entries@[spec_pdpt_idx(vaddr)];
                let w1 = (pml4e & PTE_WRITABLE) != 0;
                let u1 = (pml4e & PTE_USER) != 0;
                let x1 = (pml4e & PTE_NX) == 0;
                if (pdpte & PTE_PRESENT) == 0 {
                    None
                } else {
                    let w2 = w1 && ((pdpte & PTE_WRITABLE) != 0);
                    let u2 = u1 && ((pdpte & PTE_USER) != 0);
                    let x2 = x1 && ((pdpte & PTE_NX) == 0);
                    if (pdpte & PTE_PS) != 0 {
                        if (pdpte & PDPT_HUGE_RSVD_MASK) != 0 {
                            None
                        } else {
                            Some(
                                Translation {
                                    phys: ((pdpte & PDPT_HUGE_MASK) | spec_page_off_1g(vaddr)),
                                    writable: w2,
                                    executable: x2,
                                    user: u2,
                                    pwt: (pdpte & PTE_PWT) != 0,
                                    pcd: (pdpte & PTE_PCD) != 0,
                                    global: (pdpte & PTE_GLOBAL) != 0,
                                    is_huge: true,
                                },
                            )
                        }
                    } else {
                        let pd_idx = spec_phys_to_idx(pool_base, pdpte & PAGE_MASK);
                        if !(0 <= pd_idx < pool_used) {
                            None
                        } else {
                            let pde = pool@[pd_idx].entries@[spec_pd_idx(vaddr)];
                            if (pde & PTE_PRESENT) == 0 {
                                None
                            } else {
                                let w3 = w2 && ((pde & PTE_WRITABLE) != 0);
                                let u3 = u2 && ((pde & PTE_USER) != 0);
                                let x3 = x2 && ((pde & PTE_NX) == 0);
                                if (pde & PTE_PS) != 0 {
                                    if (pde & PD_HUGE_RSVD_MASK) != 0 {
                                        None
                                    } else {
                                        Some(
                                            Translation {
                                                phys: ((pde & PD_HUGE_MASK) | spec_page_off_2m(
                                                    vaddr,
                                                )),
                                                writable: w3,
                                                executable: x3,
                                                user: u3,
                                                pwt: (pde & PTE_PWT) != 0,
                                                pcd: (pde & PTE_PCD) != 0,
                                                global: (pde & PTE_GLOBAL) != 0,
                                                is_huge: true,
                                            },
                                        )
                                    }
                                } else {
                                    let pt_idx = spec_phys_to_idx(pool_base, pde & PAGE_MASK);
                                    if !(0 <= pt_idx < pool_used) {
                                        None
                                    } else {
                                        let pte = pool@[pt_idx].entries@[spec_pt_idx(vaddr)];
                                        if (pte & PTE_PRESENT) == 0 {
                                            None
                                        } else {
                                            Some(
                                                Translation {
                                                    phys: ((pte & PAGE_MASK) | spec_page_off_4k(
                                                        vaddr,
                                                    )),
                                                    writable: w3 && ((pte & PTE_WRITABLE) != 0),
                                                    executable: x3 && ((pte & PTE_NX) == 0),
                                                    user: u3 && ((pte & PTE_USER) != 0),
                                                    pwt: (pte & PTE_PWT) != 0,
                                                    pcd: (pte & PTE_PCD) != 0,
                                                    global: (pte & PTE_GLOBAL) != 0,
                                                    is_huge: false,
                                                },
                                            )
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Bit-vector helper: table indices extracted from any `vaddr: u64` stay in `0..512`.
pub proof fn lemma_indices_in_bounds(vaddr: u64)
    ensures
        0 <= spec_pml4_idx(vaddr) < 512,
        0 <= spec_pdpt_idx(vaddr) < 512,
        0 <= spec_pd_idx(vaddr) < 512,
        0 <= spec_pt_idx(vaddr) < 512,
        spec_page_off_4k(vaddr) < 4096,
{
    assert(0 <= ((vaddr >> 39u64) & 0x1ffu64) < 512) by (bit_vector);
    assert(0 <= ((vaddr >> 30u64) & 0x1ffu64) < 512) by (bit_vector);
    assert(0 <= ((vaddr >> 21u64) & 0x1ffu64) < 512) by (bit_vector);
    assert(0 <= ((vaddr >> 12u64) & 0x1ffu64) < 512) by (bit_vector);
    assert((vaddr & 0xfffu64) < 4096) by (bit_vector);
}

/// Bit-vector helper: lower-half canonical addresses index `PML4[0..256]`.
pub proof fn lemma_lower_canonical_pml4_lt_256(vaddr: u64)
    requires
        spec_is_canonical_lower(vaddr),
    ensures
        spec_pml4_idx(vaddr) < 256,
{
    assert(vaddr < 0x0000_8000_0000_0000u64
        ==> ((vaddr >> 39u64) & 0x1ffu64) < 256u64) by (bit_vector);
}

/// Bit-vector helper: upper-half canonical addresses index `PML4[256..512]`.
pub proof fn lemma_upper_canonical_pml4_ge_256(vaddr: u64)
    requires
        vaddr >= CANONICAL_UPPER_START,
    ensures
        spec_pml4_idx(vaddr) >= 256,
{
    assert(vaddr >= 0xffff_8000_0000_0000u64
        ==> ((vaddr >> 39u64) & 0x1ffu64) >= 256u64) by (bit_vector);
}

/// Bit-vector helper: two canonical 48-bit addresses in distinct 4 KiB pages differ in at least one index.
pub proof fn lemma_distinct_pages_differ_in_index(a: u64, b: u64)
    requires
        spec_is_canonical_48(a),
        spec_is_canonical_48(b),
        (a >> 12u64) != (b >> 12u64),
    ensures
        spec_pml4_idx(a) != spec_pml4_idx(b)
        || spec_pdpt_idx(a) != spec_pdpt_idx(b)
        || spec_pd_idx(a) != spec_pd_idx(b)
        || spec_pt_idx(a) != spec_pt_idx(b),
{
    assert((a < 0x0000_8000_0000_0000u64 || a >= 0xffff_8000_0000_0000u64)
        && (b < 0x0000_8000_0000_0000u64 || b >= 0xffff_8000_0000_0000u64)
        && (a >> 12u64) != (b >> 12u64)
        ==> ((a >> 39u64) & 0x1ffu64) != ((b >> 39u64) & 0x1ffu64)
            || ((a >> 30u64) & 0x1ffu64) != ((b >> 30u64) & 0x1ffu64)
            || ((a >> 21u64) & 0x1ffu64) != ((b >> 21u64) & 0x1ffu64)
            || ((a >> 12u64) & 0x1ffu64) != ((b >> 12u64) & 0x1ffu64)) by (bit_vector);
}

/// Bit-vector helper: two virtual addresses in the same 4 KiB page share all four indices.
pub proof fn lemma_same_page_same_indices(a: u64, b: u64)
    requires
        (a >> 12u64) == (b >> 12u64),
    ensures
        spec_pml4_idx(a) == spec_pml4_idx(b),
        spec_pdpt_idx(a) == spec_pdpt_idx(b),
        spec_pd_idx(a) == spec_pd_idx(b),
        spec_pt_idx(a) == spec_pt_idx(b),
{
    assert((a >> 12u64) == (b >> 12u64)
        ==> ((a >> 39u64) & 0x1ffu64) == ((b >> 39u64) & 0x1ffu64)
            && ((a >> 30u64) & 0x1ffu64) == ((b >> 30u64) & 0x1ffu64)
            && ((a >> 21u64) & 0x1ffu64) == ((b >> 21u64) & 0x1ffu64)
            && ((a >> 12u64) & 0x1ffu64) == ((b >> 12u64) & 0x1ffu64)) by (bit_vector);
}

/// Bit-vector helper: masking and combining a 4 KiB-aligned physical address with allowed flags.
pub proof fn lemma_combine_phys_and_flags(phys: u64, flags: u64)
    requires
        (phys & 0xfffu64) == 0,
        phys < (1u64 << 52u64),
        (flags & !ALLOWED_LEAF_FLAGS) == 0,
    ensures
        ((phys | flags) & PAGE_MASK) == phys,
        ((phys | flags) & PTE_PRESENT) == (flags & PTE_PRESENT),
        ((phys | flags) & PTE_WRITABLE) == (flags & PTE_WRITABLE),
        ((phys | flags) & PTE_USER) == 0,
        ((phys | flags) & PTE_PWT) == (flags & PTE_PWT),
        ((phys | flags) & PTE_PCD) == (flags & PTE_PCD),
        ((phys | flags) & PTE_PS) == 0,
        ((phys | flags) & PTE_GLOBAL) == 0,
        ((phys | flags) & PTE_NX) == (flags & PTE_NX),
        ((phys | flags) & !ALLOWED_LEAF_FLAGS & !PAGE_MASK) == 0,
        (phys | flags) != 0 || (phys == 0 && flags == 0),
{
    assert((1u64 << 52u64) == 0x0010_0000_0000_0000u64) by (bit_vector);
    assert((phys & 0xfffu64) == 0 && phys < 0x0010_0000_0000_0000u64
        && (flags & !0x8000_0000_0000_007bu64) == 0
        ==> ((phys | flags) & 0x000f_ffff_ffff_f000u64) == phys
            && ((phys | flags) & 0x1u64) == (flags & 0x1u64)
            && ((phys | flags) & 0x2u64) == (flags & 0x2u64)
            && ((phys | flags) & 0x4u64) == 0
            && ((phys | flags) & 0x8u64) == (flags & 0x8u64)
            && ((phys | flags) & 0x10u64) == (flags & 0x10u64)
            && ((phys | flags) & 0x80u64) == 0
            && ((phys | flags) & 0x100u64) == 0
            && ((phys | flags) & 0x8000_0000_0000_0000u64) == (flags & 0x8000_0000_0000_0000u64)
            && ((phys | flags) & !0x8000_0000_0000_007bu64 & !0x000f_ffff_ffff_f000u64) == 0
            && ((phys | flags) != 0 || (phys == 0 && flags == 0))) by (bit_vector);
}

/// Bit-vector helper: decode the fixed leaf flag constants used by `uws-mmu`.
pub proof fn lemma_fixed_leaf_flags()
    ensures
        spec_valid_leaf_flags(PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_NX),
        spec_valid_leaf_flags(PTE_PRESENT | PTE_WRITABLE | PTE_NX),
        spec_valid_leaf_flags(PTE_PRESENT | PTE_NX),
        spec_valid_leaf_flags(PTE_PRESENT),
        spec_valid_leaf_flags(PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX),
        spec_valid_leaf_flags(PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX),
        spec_valid_leaf_flags(PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX),
        spec_valid_leaf_flags(PTE_PRESENT | PTE_ACCESSED | PTE_NX),
        spec_valid_leaf_flags(PTE_PRESENT | PTE_ACCESSED),
        ((PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX) & PTE_WRITABLE) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX) & PTE_NX) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX) & PTE_PWT) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_DIRTY | PTE_NX) & PTE_PCD) != 0,
        ((PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX) & PTE_WRITABLE) == 0,
        ((PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX) & PTE_NX) != 0,
        ((PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX) & PTE_PWT) != 0,
        ((PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX) & PTE_PCD) != 0,
        ((PTE_PRESENT | PTE_PWT | PTE_PCD | PTE_ACCESSED | PTE_NX) & PTE_DIRTY) == 0,
        ((PTE_PRESENT | PTE_ACCESSED | PTE_NX) & PTE_WRITABLE) == 0,
        ((PTE_PRESENT | PTE_ACCESSED | PTE_NX) & PTE_NX) != 0,
        ((PTE_PRESENT | PTE_ACCESSED | PTE_NX) & PTE_PWT) == 0,
        ((PTE_PRESENT | PTE_ACCESSED | PTE_NX) & PTE_PCD) == 0,
        ((PTE_PRESENT | PTE_ACCESSED | PTE_NX) & PTE_DIRTY) == 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX) & PTE_WRITABLE) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX) & PTE_NX) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX) & PTE_PWT) == 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_ACCESSED | PTE_DIRTY | PTE_NX) & PTE_PCD) == 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_NX) & PTE_WRITABLE) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_NX) & PTE_NX) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_NX) & PTE_PWT) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_PWT | PTE_PCD | PTE_NX) & PTE_PCD) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_NX) & PTE_WRITABLE) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_NX) & PTE_NX) != 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_NX) & PTE_PWT) == 0,
        ((PTE_PRESENT | PTE_WRITABLE | PTE_NX) & PTE_PCD) == 0,
{
    assert((0x1u64 | 0x2u64 | 0x8u64 | 0x10u64 | 0x8000_0000_0000_0000u64)
        == 0x8000_0000_0000_001bu64) by (bit_vector);
    assert((0x1u64 | 0x2u64 | 0x8u64 | 0x10u64 | 0x20u64 | 0x40u64 | 0x8000_0000_0000_0000u64)
        == 0x8000_0000_0000_007bu64) by (bit_vector);
    assert((0x1u64 | 0x8u64 | 0x10u64 | 0x20u64 | 0x8000_0000_0000_0000u64)
        == 0x8000_0000_0000_0039u64) by (bit_vector);
    assert((0x1u64 | 0x2u64 | 0x8000_0000_0000_0000u64)
        == 0x8000_0000_0000_0003u64) by (bit_vector);
    assert((0x1u64 | 0x2u64 | 0x20u64 | 0x40u64 | 0x8000_0000_0000_0000u64)
        == 0x8000_0000_0000_0063u64) by (bit_vector);
    assert((0x1u64 | 0x8000_0000_0000_0000u64)
        == 0x8000_0000_0000_0001u64) by (bit_vector);
    assert((0x1u64 | 0x20u64 | 0x8000_0000_0000_0000u64)
        == 0x8000_0000_0000_0021u64) by (bit_vector);
    assert((0x1u64 | 0x20u64) == 0x21u64) by (bit_vector);
    assert((0x8000_0000_0000_007bu64 & 1u64) != 0
        && (0x8000_0000_0000_007bu64 & !0x8000_0000_0000_007bu64) == 0
        && (0x8000_0000_0000_007bu64 & 2u64) != 0
        && (0x8000_0000_0000_007bu64 & 8u64) != 0
        && (0x8000_0000_0000_007bu64 & 16u64) != 0
        && (0x8000_0000_0000_007bu64 & 0x8000_0000_0000_0000u64) != 0) by (bit_vector);
    assert((0x8000_0000_0000_0063u64 & 1u64) != 0
        && (0x8000_0000_0000_0063u64 & !0x8000_0000_0000_007bu64) == 0
        && (0x8000_0000_0000_0063u64 & 2u64) != 0
        && (0x8000_0000_0000_0063u64 & 8u64) == 0
        && (0x8000_0000_0000_0063u64 & 16u64) == 0
        && (0x8000_0000_0000_0063u64 & 0x8000_0000_0000_0000u64) != 0) by (bit_vector);
    assert((0x8000_0000_0000_0021u64 & 1u64) != 0
        && (0x8000_0000_0000_0021u64 & !0x8000_0000_0000_007bu64) == 0
        && (0x8000_0000_0000_0021u64 & 2u64) == 0
        && (0x8000_0000_0000_0021u64 & 8u64) == 0
        && (0x8000_0000_0000_0021u64 & 16u64) == 0
        && (0x8000_0000_0000_0021u64 & 64u64) == 0
        && (0x8000_0000_0000_0021u64 & 0x8000_0000_0000_0000u64) != 0) by (bit_vector);
    assert((0x8000_0000_0000_0039u64 & 1u64) != 0
        && (0x8000_0000_0000_0039u64 & !0x8000_0000_0000_007bu64) == 0
        && (0x8000_0000_0000_0039u64 & 2u64) == 0
        && (0x8000_0000_0000_0039u64 & 8u64) != 0
        && (0x8000_0000_0000_0039u64 & 16u64) != 0
        && (0x8000_0000_0000_0039u64 & 64u64) == 0
        && (0x8000_0000_0000_0039u64 & 0x8000_0000_0000_0000u64) != 0) by (bit_vector);
    assert((0x21u64 & 1u64) != 0
        && (0x21u64 & !0x8000_0000_0000_007bu64) == 0
        && (0x21u64 & 2u64) == 0) by (bit_vector);
    assert((0x8000_0000_0000_001bu64 & 1u64) != 0
        && (0x8000_0000_0000_001bu64 & !0x8000_0000_0000_007bu64) == 0
        && (0x8000_0000_0000_001bu64 & 2u64) != 0
        && (0x8000_0000_0000_001bu64 & 8u64) != 0
        && (0x8000_0000_0000_001bu64 & 16u64) != 0
        && (0x8000_0000_0000_001bu64 & 0x8000_0000_0000_0000u64) != 0) by (bit_vector);
    assert((0x8000_0000_0000_0003u64 & 1u64) != 0
        && (0x8000_0000_0000_0003u64 & !0x8000_0000_0000_007bu64) == 0
        && (0x8000_0000_0000_0003u64 & 2u64) != 0
        && (0x8000_0000_0000_0003u64 & 8u64) == 0
        && (0x8000_0000_0000_0003u64 & 16u64) == 0
        && (0x8000_0000_0000_0003u64 & 0x8000_0000_0000_0000u64) != 0) by (bit_vector);
    assert((0x8000_0000_0000_0001u64 & 1u64) != 0
        && (0x8000_0000_0000_0001u64 & !0x8000_0000_0000_007bu64) == 0
        && (0x8000_0000_0000_0001u64 & 2u64) == 0
        && (0x8000_0000_0000_0001u64 & 0x8000_0000_0000_0000u64) != 0) by (bit_vector);
    assert((0x1u64 & 1u64) != 0
        && (0x1u64 & !0x8000_0000_0000_007bu64) == 0
        && (0x1u64 & 2u64) == 0) by (bit_vector);
}

/// Bit-vector helper: intermediate entry flags decode to `P=1, W=1, U=0, PWT=0, PCD=0, A=1, D=0, PS=0, G=0, NX=0`.
pub proof fn lemma_combine_inter_flags(phys: u64)
    requires
        (phys & 0xfffu64) == 0,
        phys < (1u64 << 52u64),
    ensures
        ((phys | INTER_FLAGS) & PAGE_MASK) == phys,
        ((phys | INTER_FLAGS) & !(PTE_ACCESSED | PTE_DIRTY)) == (phys | INTER_BASE_FLAGS),
        ((phys | INTER_FLAGS) & PTE_PRESENT) != 0,
        ((phys | INTER_FLAGS) & PTE_WRITABLE) != 0,
        ((phys | INTER_FLAGS) & PTE_USER) == 0,
        ((phys | INTER_FLAGS) & PTE_PS) == 0,
        ((phys | INTER_FLAGS) & PTE_GLOBAL) == 0,
        ((phys | INTER_FLAGS) & PTE_NX) == 0,
{
    assert((1u64 << 52u64) == 0x0010_0000_0000_0000u64) by (bit_vector);
    assert((0x20u64 | 0x40u64) == 0x60u64) by (bit_vector);
    assert((phys & 0xfffu64) == 0 && phys < 0x0010_0000_0000_0000u64
        ==> ((phys | 0x23u64) & 0x000f_ffff_ffff_f000u64) == phys
            && ((phys | 0x23u64) & !0x60u64) == (phys | 0x3u64)
            && ((phys | 0x23u64) & 1u64) != 0
            && ((phys | 0x23u64) & 2u64) != 0
            && ((phys | 0x23u64) & 4u64) == 0
            && ((phys | 0x23u64) & 128u64) == 0
            && ((phys | 0x23u64) & 256u64) == 0
            && ((phys | 0x23u64) & 0x8000_0000_0000_0000u64) == 0) by (bit_vector);
}

/// Bit-vector helper: any intermediate entry matching `(phys | INTER_BASE_FLAGS)` up to
/// hardware-managed `PTE_ACCESSED | PTE_DIRTY` bits preserves `PAGE_MASK == phys`.
pub proof fn lemma_inter_entry_phys_mask(e: u64, phys: u64)
    requires
        (phys & 0xfffu64) == 0,
        phys < (1u64 << 52u64),
        (e & !(PTE_ACCESSED | PTE_DIRTY)) == (phys | INTER_BASE_FLAGS),
    ensures
        (e & PAGE_MASK) == phys,
{
    assert((1u64 << 52u64) == 0x0010_0000_0000_0000u64) by (bit_vector);
    assert((0x20u64 | 0x40u64) == 0x60u64) by (bit_vector);
    assert((phys & 0xfffu64) == 0 && phys < 0x0010_0000_0000_0000u64
        && (e & !0x60u64) == (phys | 0x3u64)
        ==> (e & 0x000f_ffff_ffff_f000u64) == phys) by (bit_vector);
}

/// Bit-vector helper: `phys_limit(bits)` is a multiple of 4096 for `bits` in `36..=52`.
pub proof fn lemma_phys_limit_mod_4k(bits: u8)
    requires
        MIN_PHYS_BITS <= bits <= MAX_PHYS_BITS,
    ensures
        spec_phys_limit(bits) % 4096 == 0,
{
    assert(36u8 <= bits && bits <= 52u8
        ==> (1u64 << (bits as u64)) % 4096u64 == 0u64) by (bit_vector);
}

/// Bit-vector helper: page-aligned `end_plus = (end + 4095) & !0xfff` satisfies `end <= end_plus`.
pub proof fn lemma_align_up_4k_ge(end: u64)
    requires
        end <= u64::MAX - 4095u64,
    ensures
        end <= (add(end, 4095u64) & !0xfffu64),
{
    assert(end <= u64::MAX - 4095u64
        ==> end <= (add(end, 4095u64) & !0xfffu64)) by (bit_vector);
}

/// Bit-vector helper: `phys_limit(bits)` fits in `1..=52` bits and is bounded by `1 << 52`.
pub proof fn lemma_phys_limit_bounds(bits: u8)
    requires
        MIN_PHYS_BITS <= bits <= MAX_PHYS_BITS,
    ensures
        spec_phys_limit(bits) >= (1u64 << 36u64) as int,
        spec_phys_limit(bits) <= (1u64 << 52u64) as int,
        (1u64 << (bits as u64)) <= (1u64 << 52u64),
{
    assert(36u8 <= bits && bits <= 52u8
        ==> (1u64 << 36u64) <= (1u64 << (bits as u64))
            && (1u64 << (bits as u64)) <= (1u64 << 52u64)) by (bit_vector);
}

/// Bit-vector helper: `phys | off == phys + off` when `phys` is 4 KiB-aligned and `off < 4096`.
pub proof fn lemma_or_eq_add_4k(phys: u64, off: u64)
    requires
        (phys & 0xfffu64) == 0,
        off < 4096,
    ensures
        (phys | off) == phys + off,
{
    assert((phys & 0xfffu64) == 0 && off < 4096 ==> (phys | off) == phys + off) by (bit_vector);
}

/// Bit-vector helper: `vaddr` decomposes into `(vaddr & !0xfff) + (vaddr & 0xfff)`.
pub proof fn lemma_align_down_4k_props(vaddr: u64)
    ensures
        ((vaddr & !0xfffu64) & 0xfffu64) == 0,
        (vaddr & !0xfffu64) <= vaddr,
        ((vaddr & !0xfffu64) >> 12u64) == (vaddr >> 12u64),
        (vaddr & !0xfffu64) + (vaddr & 0xfffu64) == vaddr,
{
    assert(((vaddr & !0xfffu64) & 0xfffu64) == 0
        && (vaddr & !0xfffu64) <= vaddr
        && ((vaddr & !0xfffu64) >> 12u64) == (vaddr >> 12u64)
        && (vaddr & !0xfffu64) + (vaddr & 0xfffu64) == vaddr) by (bit_vector);
}

/// Bit-vector helper: any entry with `PTE_PRESENT` set is nonzero.
pub proof fn lemma_present_nonzero(e: u64)
    requires
        (e & PTE_PRESENT) != 0,
    ensures
        e != 0u64,
{
    assert((e & 1u64) != 0 ==> e != 0u64) by (bit_vector);
}

/// Bit-vector helper: `(x & 0xfff) == 0` implies `x % 4096 == 0`.
pub proof fn lemma_aligned_mod_4k(x: u64)
    requires
        (x & 0xfffu64) == 0,
    ensures
        (x as int) % 4096 == 0,
{
    assert((x & 0xfffu64) == 0 ==> x % 4096u64 == 0u64) by (bit_vector);
}

/// Bit-vector helper: adding `< 4096` to a 4 KiB-aligned base stays in the same page.
pub proof fn lemma_add_off_same_page(base: u64, off: u64)
    requires
        (base & 0xfffu64) == 0,
        off < 4096,
        base + off <= u64::MAX,
    ensures
        (((base + off) as u64) >> 12u64) == (base >> 12u64),
        (((base + off) as u64) & 0xfffu64) == off,
{
    assert((base & 0xfffu64) == 0 && off < 4096 && base <= u64::MAX - off
        ==> (add(base, off) >> 12u64) == (base >> 12u64)
            && (add(base, off) & 0xfffu64) == off) by (bit_vector);
}

/// Exec helper: compute `1u64 << (bits as u64)` cleanly for `bits` in `36..=52`.
pub fn phys_limit_exec(bits: u8) -> (limit: u64)
    requires
        MIN_PHYS_BITS <= bits <= MAX_PHYS_BITS,
    ensures
        limit as int == spec_phys_limit(bits),
        limit <= (1u64 << 52u64),
{
    proof { lemma_phys_limit_bounds(bits); }
    1u64 << (bits as u64)
}

/// Exec helper: extract the 4 table indices `(pml4, pdpt, pd, pt)` for `vaddr`.
#[inline]
pub fn split_indices(vaddr: u64) -> (idxs: (usize, usize, usize, usize))
    ensures
        idxs.0 as int == spec_pml4_idx(vaddr),
        idxs.1 as int == spec_pdpt_idx(vaddr),
        idxs.2 as int == spec_pd_idx(vaddr),
        idxs.3 as int == spec_pt_idx(vaddr),
        idxs.0 < PT_ENTRIES,
        idxs.1 < PT_ENTRIES,
        idxs.2 < PT_ENTRIES,
        idxs.3 < PT_ENTRIES,
{
    proof { lemma_indices_in_bounds(vaddr); }
    let i4 = ((vaddr >> 39u64) & 0x1ffu64) as usize;
    let i3 = ((vaddr >> 30u64) & 0x1ffu64) as usize;
    let i2 = ((vaddr >> 21u64) & 0x1ffu64) as usize;
    let i1 = ((vaddr >> 12u64) & 0x1ffu64) as usize;
    (i4, i3, i2, i1)
}

/// Bit-vector helper for splitting a 2 MiB leaf entry into 512 4 KiB entries.
pub proof fn lemma_split_2mb_bits(pde: u64, vaddr: u64)
    requires
        (pde & PTE_PS) != 0,
        (pde & PTE_PRESENT) != 0,
    ensures
        ({
            let base = pde & PD_HUGE_MASK;
            let pt_idx = spec_pt_idx(vaddr) as u64;
            let sub_phys = (base + pt_idx * 4096u64) as u64;
            let flags = pde & 0x8000_0000_0000_011fu64;
            let new_pte = sub_phys | flags;
            &&& (base & 0x1f_ffffu64) == 0
            &&& base + pt_idx * 4096u64 < 0x0010_0000_0000_0000u64
            &&& (sub_phys & 0xfffu64) == 0
            &&& sub_phys < 0x0010_0000_0000_0000u64
            &&& (new_pte & PTE_PRESENT) != 0
            &&& ((new_pte & PTE_WRITABLE) != 0) == ((pde & PTE_WRITABLE) != 0)
            &&& ((new_pte & PTE_USER) != 0) == ((pde & PTE_USER) != 0)
            &&& ((new_pte & PTE_PWT) != 0) == ((pde & PTE_PWT) != 0)
            &&& ((new_pte & PTE_PCD) != 0) == ((pde & PTE_PCD) != 0)
            &&& ((new_pte & PTE_GLOBAL) != 0) == ((pde & PTE_GLOBAL) != 0)
            &&& ((new_pte & PTE_NX) == 0) == ((pde & PTE_NX) == 0)
            &&& ((new_pte & PAGE_MASK) | spec_page_off_4k(vaddr))
                == ((pde & PD_HUGE_MASK) | spec_page_off_2m(vaddr))
        }),
{
    assert((pde & 0x000f_ffff_ffe0_0000u64) < 0x0010_0000_0000_0000u64) by (bit_vector);
    assert(((vaddr >> 12u64) & 0x1ffu64) < 512u64) by (bit_vector);
    assert((pde & 0x000f_ffff_ffe0_0000u64) + ((vaddr >> 12u64) & 0x1ffu64) * 4096u64
        < 0x0010_0000_0000_0000u64) by (bit_vector);
    assert((pde & 0x80u64) != 0 && (pde & 1u64) != 0 ==> ({
        let base = pde & 0x000f_ffff_ffe0_0000u64;
        let pt_idx = (vaddr >> 12u64) & 0x1ffu64;
        let sub_phys = add(base, mul(pt_idx, 4096u64));
        let flags = pde & 0x8000_0000_0000_011fu64;
        let new_pte = sub_phys | flags;
        (base & 0x1f_ffffu64) == 0
            && (sub_phys & 0xfffu64) == 0
            && sub_phys < 0x0010_0000_0000_0000u64
            && (new_pte & 1u64) != 0
            && ((new_pte & 2u64) != 0) == ((pde & 2u64) != 0)
            && ((new_pte & 4u64) != 0) == ((pde & 4u64) != 0)
            && ((new_pte & 8u64) != 0) == ((pde & 8u64) != 0)
            && ((new_pte & 16u64) != 0) == ((pde & 16u64) != 0)
            && ((new_pte & 256u64) != 0) == ((pde & 256u64) != 0)
            && ((new_pte & 0x8000_0000_0000_0000u64) == 0) == ((pde & 0x8000_0000_0000_0000u64) == 0)
            && ((new_pte & 0x000f_ffff_ffff_f000u64) | (vaddr & 0xfffu64))
                == (base | (vaddr & 0x1f_ffffu64))
    })) by (bit_vector);
}

} // verus!
