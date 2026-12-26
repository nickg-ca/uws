//! Verus-verified `#![no_std]` PE32+ image header and section-table parser.
//!
//! Replaces the unverified volatile PE32+ parsing logic previously in
//! `crates/kernel/src/mmu.rs` so the boot shim only snapshots a 4 KiB header page
//! via `read_volatile` and delegates all magic, alignment, bounds, and overflow
//! checks to `uws-mmu`.

use vstd::prelude::*;

use crate::builder::{MAX_PE_SECTIONS, PeSectionSpec};
use crate::walk::{MmuError, PAGE_SIZE};

verus! {

pub const PE_HEADER_PAGE_BYTES: usize = PAGE_SIZE;
pub const IMAGE_DOS_MAGIC: u16 = 0x5a4d;
pub const IMAGE_NT_SIGNATURE: u32 = 0x0000_4550;
pub const PE32_PLUS_MAGIC: u16 = 0x020b;
pub const IMAGE_SCN_MEM_EXECUTE: u32 = 0x2000_0000;
pub const IMAGE_SCN_MEM_WRITE: u32 = 0x8000_0000;

/// Little-endian 16-bit read specification.
pub open spec fn spec_read_u16_le(bytes: Seq<u8>, off: int) -> u16
    recommends
        0 <= off && off + 2 <= bytes.len(),
{
    (bytes[off] as u16) | ((bytes[off + 1] as u16) << 8u16)
}

/// Little-endian 32-bit read specification.
pub open spec fn spec_read_u32_le(bytes: Seq<u8>, off: int) -> u32
    recommends
        0 <= off && off + 4 <= bytes.len(),
{
    (bytes[off] as u32)
        | ((bytes[off + 1] as u32) << 8u32)
        | ((bytes[off + 2] as u32) << 16u32)
        | ((bytes[off + 3] as u32) << 24u32)
}

/// Specification predicate matching a valid PE32+ image header page (`MZ` + `PE\0\0` + `0x020b`).
pub open spec fn spec_is_pe32_plus_header_page(bytes: Seq<u8>) -> bool {
    &&& bytes.len() >= PE_HEADER_PAGE_BYTES
    &&& spec_read_u16_le(bytes, 0) == IMAGE_DOS_MAGIC
    &&& {
        let lfanew_u32 = spec_read_u32_le(bytes, 0x3c);
        let lfanew = lfanew_u32 as int;
        &&& 0x40 <= lfanew && lfanew < 0x800
        &&& (lfanew_u32 & 3u32) == 0u32
        &&& spec_read_u32_le(bytes, lfanew) == IMAGE_NT_SIGNATURE
        &&& spec_read_u16_le(bytes, lfanew + 4 + 20) == PE32_PLUS_MAGIC
    }
}

#[inline]
fn read_u16_le(bytes: &[u8], off: usize) -> (v: u16)
    requires
        off + 2 <= bytes@.len(),
    ensures
        v == spec_read_u16_le(bytes@, off as int),
{
    let b0 = bytes[off] as u16;
    let b1 = bytes[off + 1] as u16;
    b0 | (b1 << 8)
}

#[inline]
fn read_u32_le(bytes: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= bytes@.len(),
    ensures
        v == spec_read_u32_le(bytes@, off as int),
{
    let b0 = bytes[off] as u32;
    let b1 = bytes[off + 1] as u32;
    let b2 = bytes[off + 2] as u32;
    let b3 = bytes[off + 3] as u32;
    b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
}

/// Verified check that a 4 KiB page snapshot begins with a valid PE32+ image header
/// (`MZ`, 4-byte-aligned `0x40 <= e_lfanew < 0x800`, `PE\0\0`, and optional magic `0x020b`).
pub fn is_pe32_plus_header_page(page_bytes: &[u8; 4096]) -> (ok: bool)
    ensures
        ok == spec_is_pe32_plus_header_page(page_bytes@),
{
    if read_u16_le(page_bytes, 0) != IMAGE_DOS_MAGIC {
        return false;
    }
    let lfanew_u32 = read_u32_le(page_bytes, 0x3c);
    if lfanew_u32 < 0x40 || lfanew_u32 >= 0x800 || (lfanew_u32 & 3u32) != 0 {
        return false;
    }
    let lfanew = lfanew_u32 as usize;
    let pe_sig = read_u32_le(page_bytes, lfanew);
    let opt_magic = read_u16_le(page_bytes, lfanew + 4 + 20);
    pe_sig == IMAGE_NT_SIGNATURE && opt_magic == PE32_PLUS_MAGIC
}

/// Parse and validate PE32+ headers and section table entries from a byte snapshot.
///
/// On `Ok((size_of_headers, sections, num_sections))`, proves:
/// - `1 <= num_sections <= MAX_PE_SECTIONS`,
/// - `size_of_headers <= hdr_bytes@.len()`,
/// - the entire section table (`[lfanew + 24 + opt_hdr_size .. + num_sections * 40)`) lies
///   within `size_of_headers`, and
/// - every non-empty section has overflow-free `sec.start == image_base + virt_rva` and
///   `sec.start + sec.len <= usize::MAX`.
pub fn parse_pe32_plus_headers(
    hdr_bytes: &[u8],
    image_base: usize,
) -> (res: Result<(usize, [PeSectionSpec; MAX_PE_SECTIONS], usize), MmuError>)
    ensures
        match res {
            Err(_) => true,
            Ok((size_of_headers, sections, num_sections)) => {
                &&& hdr_bytes@.len() >= 0x40
                &&& spec_read_u16_le(hdr_bytes@, 0) == IMAGE_DOS_MAGIC
                &&& {
                    let lfanew_u32 = spec_read_u32_le(hdr_bytes@, 0x3c);
                    let lfanew = lfanew_u32 as int;
                    &&& 0x40 <= lfanew && lfanew < 0x800
                    &&& (lfanew_u32 & 3u32) == 0u32
                    &&& lfanew + 4 + 20 + 64 <= hdr_bytes@.len()
                    &&& spec_read_u32_le(hdr_bytes@, lfanew) == IMAGE_NT_SIGNATURE
                    &&& spec_read_u16_le(hdr_bytes@, lfanew + 4 + 20) == PE32_PLUS_MAGIC
                    &&& {
                        let opt_hdr_size_u16 = spec_read_u16_le(hdr_bytes@, lfanew + 4 + 16);
                        let opt_hdr_size = opt_hdr_size_u16 as int;
                        let sec_table_off = lfanew + 4 + 20 + opt_hdr_size;
                        &&& opt_hdr_size >= 64
                        &&& (opt_hdr_size_u16 & 3u16) == 0u16
                        &&& num_sections == spec_read_u16_le(hdr_bytes@, lfanew + 4 + 2) as usize
                        &&& 1 <= num_sections && num_sections <= MAX_PE_SECTIONS
                        &&& size_of_headers
                            == spec_read_u32_le(hdr_bytes@, lfanew + 4 + 20 + 60) as usize
                        &&& size_of_headers <= hdr_bytes@.len()
                        &&& sec_table_off + (num_sections as int) * 40 <= size_of_headers as int
                        &&& forall|i: int| 0 <= i < num_sections as int ==> {
                            let sh = sec_table_off + i * 40;
                            let virt_size = spec_read_u32_le(hdr_bytes@, sh + 8) as usize;
                            let virt_rva = spec_read_u32_le(hdr_bytes@, sh + 12) as usize;
                            let raw_size = spec_read_u32_le(hdr_bytes@, sh + 16) as usize;
                            let chars = spec_read_u32_le(hdr_bytes@, sh + 36);
                            let sec_len = if virt_size > 0 { virt_size } else { raw_size };
                            let sec = #[trigger] sections@[i];
                            &&& sec.len == sec_len
                            &&& sec.is_exec == ((chars & IMAGE_SCN_MEM_EXECUTE) != 0)
                            &&& sec.is_write == ((chars & IMAGE_SCN_MEM_WRITE) != 0)
                            &&& if sec.len > 0 {
                                (image_base as int) + (virt_rva as int) <= usize::MAX as int
                                    && sec.start == (image_base + virt_rva) as usize
                                    && (sec.start as int) + (sec.len as int) <= usize::MAX as int
                            } else {
                                sec.start == 0
                            }
                        }
                        &&& forall|i: int| num_sections as int <= i < MAX_PE_SECTIONS as int ==> {
                            let sec = #[trigger] sections@[i];
                            sec.start == 0 && sec.len == 0 && !sec.is_exec && !sec.is_write
                        }
                    }
                }
            }
        },
{
    if hdr_bytes.len() < 0x40 {
        return Err(MmuError::InvalidPeLayout);
    }
    if read_u16_le(hdr_bytes, 0) != IMAGE_DOS_MAGIC {
        return Err(MmuError::InvalidPeLayout);
    }
    let lfanew_u32 = read_u32_le(hdr_bytes, 0x3c);
    if lfanew_u32 < 0x40 || lfanew_u32 >= 0x800 || (lfanew_u32 & 3u32) != 0 {
        return Err(MmuError::InvalidPeLayout);
    }
    let lfanew = lfanew_u32 as usize;
    if lfanew + 4 + 20 + 64 > hdr_bytes.len() {
        return Err(MmuError::InvalidPeLayout);
    }
    if read_u32_le(hdr_bytes, lfanew) != IMAGE_NT_SIGNATURE {
        return Err(MmuError::InvalidPeLayout);
    }
    let coff = lfanew + 4;
    let num_sections = read_u16_le(hdr_bytes, coff + 2) as usize;
    let opt_hdr_size_u16 = read_u16_le(hdr_bytes, coff + 16);
    if opt_hdr_size_u16 < 64 || (opt_hdr_size_u16 & 3u16) != 0 {
        return Err(MmuError::InvalidPeLayout);
    }
    let opt_hdr_size = opt_hdr_size_u16 as usize;
    let opt = coff + 20;
    if read_u16_le(hdr_bytes, opt) != PE32_PLUS_MAGIC {
        return Err(MmuError::InvalidPeLayout);
    }
    let size_of_headers = read_u32_le(hdr_bytes, opt + 60) as usize;
    if size_of_headers > hdr_bytes.len() {
        return Err(MmuError::InvalidPeLayout);
    }
    if num_sections == 0 || num_sections > MAX_PE_SECTIONS {
        return Err(MmuError::InvalidPeLayout);
    }
    let sec_table_off = opt + opt_hdr_size;
    let sec_table_bytes = num_sections * 40;
    let sec_table_end = sec_table_off + sec_table_bytes;
    if sec_table_end > size_of_headers {
        return Err(MmuError::InvalidPeLayout);
    }

    let mut sections = [PeSectionSpec {
        start: 0,
        len: 0,
        is_exec: false,
        is_write: false,
    }; MAX_PE_SECTIONS];

    let mut i: usize = 0;
    while i < num_sections
        invariant
            0 <= i <= num_sections,
            1 <= num_sections <= MAX_PE_SECTIONS,
            sec_table_off == lfanew + 4 + 20 + opt_hdr_size,
            sec_table_off + num_sections * 40 <= size_of_headers,
            size_of_headers <= hdr_bytes@.len(),
            forall|j: int| 0 <= j < i as int ==> {
                let sh = (sec_table_off as int) + j * 40;
                let virt_size = spec_read_u32_le(hdr_bytes@, sh + 8) as usize;
                let virt_rva = spec_read_u32_le(hdr_bytes@, sh + 12) as usize;
                let raw_size = spec_read_u32_le(hdr_bytes@, sh + 16) as usize;
                let chars = spec_read_u32_le(hdr_bytes@, sh + 36);
                let sec_len = if virt_size > 0 { virt_size } else { raw_size };
                let sec = #[trigger] sections@[j];
                &&& sec.len == sec_len
                &&& sec.is_exec == ((chars & IMAGE_SCN_MEM_EXECUTE) != 0)
                &&& sec.is_write == ((chars & IMAGE_SCN_MEM_WRITE) != 0)
                &&& if sec.len > 0 {
                    (image_base as int) + (virt_rva as int) <= usize::MAX as int
                        && sec.start == (image_base + virt_rva) as usize
                        && (sec.start as int) + (sec.len as int) <= usize::MAX as int
                } else {
                    sec.start == 0
                }
            },
            forall|j: int| i as int <= j < MAX_PE_SECTIONS as int ==> {
                let sec = #[trigger] sections@[j];
                sec.start == 0 && sec.len == 0 && !sec.is_exec && !sec.is_write
            },
        decreases num_sections - i,
    {
        let sh = sec_table_off + i * 40;
        let virt_size = read_u32_le(hdr_bytes, sh + 8) as usize;
        let virt_rva = read_u32_le(hdr_bytes, sh + 12) as usize;
        let raw_size = read_u32_le(hdr_bytes, sh + 16) as usize;
        let chars = read_u32_le(hdr_bytes, sh + 36);
        let sec_len = if virt_size > 0 { virt_size } else { raw_size };
        let sec_start = if sec_len > 0 {
            if image_base > usize::MAX - virt_rva {
                return Err(MmuError::AddressOverflow);
            }
            let start = image_base + virt_rva;
            if start > usize::MAX - sec_len {
                return Err(MmuError::AddressOverflow);
            }
            start
        } else {
            0
        };
        sections[i] = PeSectionSpec {
            start: sec_start,
            len: sec_len,
            is_exec: (chars & IMAGE_SCN_MEM_EXECUTE) != 0,
            is_write: (chars & IMAGE_SCN_MEM_WRITE) != 0,
        };
        i += 1;
    }

    Ok((size_of_headers, sections, num_sections))
}

} // verus!
