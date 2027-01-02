//! PE32+ section extraction, LLD map symbol parsing, and shared layout constants.

#[derive(Clone)]
pub struct PeSections {
    pub image_base: u64,
    pub entry_point: u64,
    pub code_base: u64,
    pub code: Vec<u8>,
    pub rdata_base: u64,
    pub rdata: Vec<u8>,
    pub reloc_ranges: Vec<(u64, usize)>,
    pub rw_ranges: Vec<(u64, u64)>,
    /// 1-based PE section headers: `(sec_idx, name, rva, alloc_len)`.
    pub section_rvas: Vec<(u16, String, u64, u64)>,
}

impl PeSections {
    /// Apply all PE32+ `IMAGE_REL_BASED_DIR64` base relocations to relocate the image to `new_image_base`.
    #[allow(dead_code)]
    pub fn relocated_at(&self, new_image_base: u64) -> Result<Self, String> {
        let delta = new_image_base.wrapping_sub(self.image_base);
        let mut out = Self {
            image_base: new_image_base,
            entry_point: self.entry_point.wrapping_add(delta),
            code_base: self.code_base.wrapping_add(delta),
            code: self.code.clone(),
            rdata_base: self.rdata_base.wrapping_add(delta),
            rdata: self.rdata.clone(),
            reloc_ranges: self
                .reloc_ranges
                .iter()
                .map(|&(vma, len)| (vma.wrapping_add(delta), len))
                .collect(),
            rw_ranges: self
                .rw_ranges
                .iter()
                .map(|&(vma, len)| (vma.wrapping_add(delta), len))
                .collect(),
            section_rvas: self.section_rvas.clone(),
        };
        let code_end = self.code_base + (self.code.len() as u64);
        let rdata_end = self.rdata_base + (self.rdata.len() as u64);
        for &(vma, len) in &self.reloc_ranges {
            if len != 8 {
                return Err(format!("unexpected relocation width {len} at {vma:#x}"));
            }
            if vma >= self.code_base && vma + 8 <= code_end {
                let off = (vma - self.code_base) as usize;
                let cur = read_le_u64(&out.code, off)?;
                out.code[off..off + 8].copy_from_slice(&cur.wrapping_add(delta).to_le_bytes());
            } else if vma >= self.rdata_base && vma + 8 <= rdata_end {
                let off = (vma - self.rdata_base) as usize;
                let cur = read_le_u64(&out.rdata, off)?;
                out.rdata[off..off + 8].copy_from_slice(&cur.wrapping_add(delta).to_le_bytes());
            }
        }
        Ok(out)
    }
}

fn read_le_u64(buf: &[u8], off: usize) -> Result<u64, String> {
    let bytes: [u8; 8] = buf
        .get(off..off + 8)
        .ok_or_else(|| format!("read_le_u64 out of bounds at {off}"))?
        .try_into()
        .map_err(|_| format!("read_le_u64 slice error at {off}"))?;
    Ok(u64::from_le_bytes(bytes))
}

pub const STEADY_STATE_STACK_BYTES: u64 = 512 * 1024;
/// Concrete fallback `stack_top` for `H-BOOT-1` (2 GiB, cleanly disjoint from PE32+ image
/// `0x140000000..` and `MMIO_NOTIFY_BASE`).
pub const STEADY_STATE_STACK_TOP: u64 = 0x0000_0000_8000_0000;
pub const NIC_STRUCT_BASE: u64 = 0x0000_0000_7000_0000;
pub const NIC_STRUCT_LEN: u64 = 400; // `size_of::<VirtioNet>()` = 0x190
pub const CONTENT_REF_BASE: u64 = 0x0000_0000_7000_1000;
pub const CONTENT_REF_LEN: u64 = 24; // `size_of::<Content<'static>>()` = 0x18 (`blob: &[u8]` + `count: usize`)
pub const MMIO_NOTIFY_BASE: u64 = 0x1_6000_0000;
pub const MMIO_NOTIFY_LEN: u64 = 8192; // 8 KiB Modern Virtio 1.0 MMIO notify window (RX + TX)
pub const MMIO_ISR_BASE: u64 = 0x1_6000_2000;
pub const MMIO_ISR_LEN: u64 = 4096; // 4 KiB Modern Virtio 1.0 MMIO read-to-clear ISR status window
pub const MMIO_LAPIC_BASE: u64 = 0x1_6000_3000;
pub const MMIO_LAPIC_LEN: u64 = 4096; // 4 KiB Local APIC MMIO register window (RW- | UC | NX)
pub const BOOT_SEED_BASE: u64 = 0x1_6000_4000;
pub const BOOT_SEED_LEN: u64 = 4096; // 4 KiB read-only public BootSeedPage (R-- | NX)
pub const CORE0_CTRL_READ_BASE: u64 = 0x1_6000_5000;
pub const CORE0_CTRL_READ_LEN: u64 = 4096; // 4 KiB read-only Core0CtrlPage alias (R-- | NX)
pub const CORE0_CTRL_WRITE_BASE: u64 = 0x1_6000_6000;
pub const CORE0_CTRL_WRITE_LEN: u64 = 4096; // 4 KiB writable Core0CtrlPage alias (RW- | NX)
pub const BUDDY_TX_PUB_BASE: u64 = 0x1_6020_0000;
pub const BUDDY_TX_PUB_LEN: u64 = 16_384; // 4 pages (RW- | NX, sink=true, dma=false)
pub const BUDDY_TX_SEC_BASE: u64 = 0x1_6020_4000;
pub const BUDDY_TX_SEC_LEN: u64 = 8_192; // 2 pages (RW- | NX, Secret, sink=false, dma=false)
pub const BUDDY_TX_CT_BASE: u64 = 0x1_6020_6000;
pub const BUDDY_TX_CT_LEN: u64 = 262_144; // 64 pages (RW- | NX, sink=true, dma=false)
pub const BUDDY_RX_PUB_BASE: u64 = 0x1_6040_0000;
pub const BUDDY_RX_PUB_LEN: u64 = 16_384; // 4 pages (R-- | NX, sink=false, dma=true)
pub const BUDDY_RX_SEC_BASE: u64 = 0x1_6040_4000;
pub const BUDDY_RX_SEC_LEN: u64 = 8_192; // 2 pages (R-- | NX, Secret, sink=false, dma=false)
pub const BUDDY_RX_CT_BASE: u64 = 0x1_6040_6000;
pub const BUDDY_RX_CT_LEN: u64 = 262_144; // 64 pages (R-- | NX, sink=false, dma=true)
pub const SG_TX_HDRS_BYTES: u64 = 2_048; // `[[u8; 128]; 16]` (aligned 4096 in `.bss`)
pub const LIVE_BUDDY_STATE_BYTES: u64 = 15_208; // `size_of::<BuddyRuntimeState>()`

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SteadyStatePlacement {
    pub stack_top: u64,
    pub nic_base: u64,
    pub content_base: u64,
    pub mmio_notify_base: u64,
    pub mmio_isr_base: u64,
}

impl SteadyStatePlacement {
    pub const fn synthetic_default() -> Self {
        Self {
            stack_top: STEADY_STATE_STACK_TOP,
            nic_base: NIC_STRUCT_BASE,
            content_base: CONTENT_REF_BASE,
            mmio_notify_base: MMIO_NOTIFY_BASE,
            mmio_isr_base: MMIO_ISR_BASE,
        }
    }
}

/// True iff `target` is the entry of a dead Rust panic/unwind handler that is unreachable in verified CFGs.
pub fn is_dead_panic_symbol(symbols: &[(u64, String)], target: u64) -> bool {
    let Some((_, sym)) = symbols.iter().find(|(vma, _)| *vma == target) else {
        return false;
    };
    sym.contains("panicking")
        || sym.contains("panic_bounds_check")
        || sym.contains("panic_fmt")
        || sym.contains("slice_index_fail")
        || sym.contains("slice_end_index_len_fail")
        || sym.contains("slice_index_order_fail")
        || sym.contains("panic_cannot_unwind")
        || sym.contains("panic_nounwind")
        || sym.contains("unwrap_failed")
        || sym.contains("rust_begin_unwind")
}

pub fn extract_pe32_plus_sections(pe: &[u8]) -> Result<PeSections, String> {
    if pe.len() < 0x40 || &pe[0..2] != b"MZ" {
        return Err("invalid MZ header in BOOTX64.EFI".into());
    }
    let e_lfanew = read_le_u32(pe, 0x3c)? as usize;
    if pe.get(e_lfanew..e_lfanew + 4) != Some(b"PE\0\0") {
        return Err("missing PE\\0\\0 signature in BOOTX64.EFI".into());
    }
    let coff = e_lfanew + 4;
    let num_sections = read_le_u16(pe, coff + 2)? as usize;
    let opt_hdr_size = read_le_u16(pe, coff + 16)? as usize;
    let opt = coff + 20;
    let magic = read_le_u16(pe, opt)?;
    if magic != 0x020b {
        return Err(format!("expected PE32+ magic 0x020b, got {magic:#x}"));
    }
    let entry_point_rva = read_le_u32(pe, opt + 16)? as u64;
    let image_base = read_le_u64(pe, opt + 24)?;
    let entry_point = image_base.wrapping_add(entry_point_rva);
    let num_rva_and_sizes = if opt_hdr_size >= 112 {
        read_le_u32(pe, opt + 108)? as usize
    } else {
        0
    };
    let (reloc_dir_rva, reloc_dir_size) = if num_rva_and_sizes > 5 && opt_hdr_size >= 112 + 6 * 8 {
        (
            read_le_u32(pe, opt + 112 + 5 * 8)? as u64,
            read_le_u32(pe, opt + 112 + 5 * 8 + 4)? as usize,
        )
    } else {
        (0, 0)
    };
    let sec_table = opt + opt_hdr_size;

    let mut text_sec: Option<(u64, Vec<u8>)> = None;
    let mut rdata_sec: Option<(u64, Vec<u8>)> = None;
    let mut all_secs: Vec<(u64, usize, usize, usize)> = Vec::with_capacity(num_sections);
    let mut section_rvas: Vec<(u16, String, u64, u64)> = Vec::with_capacity(num_sections);
    let mut rw_ranges: Vec<(u64, u64)> = Vec::new();

    for i in 0..num_sections {
        let sh = sec_table + i * 40;
        let name_bytes = pe
            .get(sh..sh + 8)
            .ok_or_else(|| format!("section header {i} truncated"))?;
        let end = name_bytes
            .iter()
            .position(|&c| c == 0)
            .unwrap_or(name_bytes.len());
        let name = std::str::from_utf8(&name_bytes[..end]).unwrap_or("");
        let vsize = read_le_u32(pe, sh + 8)? as usize;
        let vaddr = read_le_u32(pe, sh + 12)? as u64;
        let raw_size = read_le_u32(pe, sh + 16)? as usize;
        let raw_ptr = read_le_u32(pe, sh + 20)? as usize;
        let characteristics = read_le_u32(pe, sh + 36)?;
        all_secs.push((vaddr, vsize, raw_size, raw_ptr));
        section_rvas.push((
            (i + 1) as u16,
            name.to_string(),
            vaddr,
            vsize.max(raw_size) as u64,
        ));
        if (characteristics & 0x8000_0000) != 0 {
            let alloc_len = vsize.max(raw_size) as u64;
            if alloc_len > 0 {
                rw_ranges.push((image_base + vaddr, alloc_len));
            }
        }

        if name == ".text" || name == ".rdata" {
            let alloc_len = vsize.max(raw_size);
            let copy_len = raw_size.min(alloc_len);
            let raw_slice = pe.get(raw_ptr..raw_ptr + copy_len).ok_or_else(|| {
                format!("section {name} raw range {raw_ptr:#x}..+{copy_len:#x} out of bounds")
            })?;
            let mut buf = vec![0u8; alloc_len];
            buf[..copy_len].copy_from_slice(raw_slice);
            if name == ".text" {
                text_sec = Some((image_base + vaddr, buf));
            } else {
                rdata_sec = Some((image_base + vaddr, buf));
            }
        }
    }

    let mut reloc_ranges: Vec<(u64, usize)> = Vec::new();
    if reloc_dir_rva != 0 && reloc_dir_size != 0 {
        let Some(&(sec_vaddr, sec_vsize, sec_raw_size, sec_raw_ptr)) =
            all_secs.iter().find(|&&(va, vs, rs, _)| {
                let span = vs.max(rs) as u64;
                reloc_dir_rva >= va && reloc_dir_rva + (reloc_dir_size as u64) <= va + span
            })
        else {
            return Err(format!(
                "PE32+ base relocation directory RVA {reloc_dir_rva:#x}..+{reloc_dir_size:#x} not covered by any section"
            ));
        };
        let sec_rel = (reloc_dir_rva - sec_vaddr) as usize;
        if sec_rel + reloc_dir_size > sec_raw_size.max(sec_vsize)
            || sec_rel + reloc_dir_size > sec_raw_size
        {
            return Err("PE32+ .reloc directory exceeds raw section data".into());
        }
        let reloc_bytes = pe
            .get(sec_raw_ptr + sec_rel..sec_raw_ptr + sec_rel + reloc_dir_size)
            .ok_or("PE32+ .reloc raw bytes out of bounds")?;
        let mut pos = 0usize;
        while pos < reloc_bytes.len() {
            if pos + 8 > reloc_bytes.len() {
                return Err("PE32+ .reloc block header truncated".into());
            }
            let page_rva = read_le_u32(reloc_bytes, pos)? as u64;
            let block_size = read_le_u32(reloc_bytes, pos + 4)? as usize;
            if block_size < 8
                || !block_size.is_multiple_of(2)
                || pos + block_size > reloc_bytes.len()
            {
                return Err(format!(
                    "invalid PE32+ .reloc block_size {block_size} at offset {pos:#x}"
                ));
            }
            let mut e_off = pos + 8;
            while e_off < pos + block_size {
                let entry = read_le_u16(reloc_bytes, e_off)?;
                let ty = entry >> 12;
                let off = (entry & 0x0fff) as u64;
                match ty {
                    0 => {} // IMAGE_REL_BASED_ABSOLUTE (alignment padding no-op)
                    10 => {
                        // IMAGE_REL_BASED_DIR64 (8-byte absolute pointer fixup)
                        reloc_ranges.push((image_base + page_rva + off, 8));
                    }
                    other => {
                        return Err(format!(
                            "unsupported PE32+ base relocation type {other} at RVA {:#x}",
                            page_rva + off
                        ));
                    }
                }
                e_off += 2;
            }
            pos += block_size;
        }
    }

    let (code_base, code) = text_sec.ok_or("missing .text section in BOOTX64.EFI")?;
    let (rdata_base, rdata) = rdata_sec.ok_or("missing .rdata section in BOOTX64.EFI")?;
    Ok(PeSections {
        image_base,
        entry_point,
        code_base,
        code,
        rdata_base,
        rdata,
        reloc_ranges,
        rw_ranges,
        section_rvas,
    })
}

pub fn parse_lld_map_symbols(
    map_text: &str,
    pe_image_base: u64,
) -> Result<Vec<(u64, String)>, String> {
    let mut map_base: u64 = pe_image_base;
    let mut symbols: Vec<(u64, String)> = Vec::new();

    for line in map_text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Preferred load address is ")
            && let Ok(v) = u64::from_str_radix(rest.trim(), 16)
        {
            map_base = v;
            continue;
        }
        // Symbol lines in LLD /MAP format:
        //  0001:00014761       _RNvCs..._7uws_tls19derive_traffic_keys 0000000140015761     uws_kernel-...
        let mut cols = trimmed.split_whitespace();
        let Some(sec_off) = cols.next() else {
            continue;
        };
        let Some(sym_name) = cols.next() else {
            continue;
        };
        let Some(vma_hex) = cols.next() else {
            continue;
        };
        let is_text = sec_off.starts_with("0001:");
        let is_named_data = (sec_off.starts_with("0002:") || sec_off.starts_with("0003:"))
            && !sym_name.starts_with("anon.");
        if (!is_text && !is_named_data) || vma_hex.len() < 8 {
            continue;
        }
        if let Ok(raw_vma) = u64::from_str_radix(vma_hex, 16) {
            let vma = raw_vma.wrapping_sub(map_base).wrapping_add(pe_image_base);
            symbols.push((vma, sym_name.to_string()));
        }
    }

    if symbols.is_empty() {
        return Err("parsed zero .text symbols from build/uws-kernel.map".into());
    }
    symbols.sort_by_key(|(vma, _)| *vma);
    symbols.dedup();
    Ok(symbols)
}

/// Cross-check LLD `/MAP` section RVAs and entry point VMA against `BOOTX64.EFI` PE headers,
/// returning the parsed symbol table only if the map file matches the PE binary.
pub fn parse_lld_map_symbols_checked(
    map_text: &str,
    pe: &PeSections,
) -> Result<Vec<(u64, String)>, String> {
    let mut map_base: u64 = pe.image_base;
    let mut saw_entry_check = false;
    let mut checked_secs: std::collections::HashSet<u16> = std::collections::HashSet::new();

    for line in map_text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Preferred load address is ")
            && let Ok(v) = u64::from_str_radix(rest.trim(), 16)
        {
            map_base = v;
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("entry point at") {
            let loc = rest.trim();
            if let Some((sec_hex, off_hex)) = loc.split_once(':')
                && let (Ok(sec_idx), Ok(ep_off)) = (
                    u16::from_str_radix(sec_hex, 16),
                    u64::from_str_radix(off_hex, 16),
                )
            {
                let &(_, _, sec_rva, _) = pe
                    .section_rvas
                    .iter()
                    .find(|&&(idx, _, _, _)| idx == sec_idx)
                    .ok_or_else(|| {
                        format!(
                            "uws-kernel.map entry point section {sec_idx:04x} missing from PE headers"
                        )
                    })?;
                let map_ep = pe.image_base.wrapping_add(sec_rva).wrapping_add(ep_off);
                if map_ep != pe.entry_point {
                    return Err(format!(
                        "uws-kernel.map entry point {map_ep:#x} != BOOTX64.EFI AddressOfEntryPoint {:#x} (stale map file?)",
                        pe.entry_point
                    ));
                }
                saw_entry_check = true;
            }
            continue;
        }
        let mut cols = trimmed.split_whitespace();
        let Some(sec_off_str) = cols.next() else {
            continue;
        };
        let Some(sym_name) = cols.next() else {
            continue;
        };
        let Some(vma_hex) = cols.next() else {
            continue;
        };
        let is_text = sec_off_str.starts_with("0001:");
        let is_named_data = (sec_off_str.starts_with("0002:") || sec_off_str.starts_with("0003:"))
            && !sym_name.starts_with("anon.");
        if (!is_text && !is_named_data) || vma_hex.len() < 8 {
            continue;
        }
        if let Some((sec_hex, off_hex)) = sec_off_str.split_once(':')
            && let (Ok(sec_idx), Ok(sec_off), Ok(raw_vma)) = (
                u16::from_str_radix(sec_hex, 16),
                u64::from_str_radix(off_hex, 16),
                u64::from_str_radix(vma_hex, 16),
            )
        {
            let &(_, ref pe_sec_name, pe_rva, pe_len) = pe
                .section_rvas
                .iter()
                .find(|&&(idx, _, _, _)| idx == sec_idx)
                .ok_or_else(|| {
                    format!(
                        "uws-kernel.map symbol `{sym_name}` references section {sec_idx:04x} absent from PE headers"
                    )
                })?;
            let implied_rva = raw_vma.wrapping_sub(map_base).wrapping_sub(sec_off);
            if implied_rva != pe_rva {
                return Err(format!(
                    "uws-kernel.map section {sec_idx:04x} ({pe_sec_name}) implied RVA {implied_rva:#x} != PE header RVA {pe_rva:#x} at `{sym_name}` (stale map file?)"
                ));
            }
            if sec_off > pe_len {
                return Err(format!(
                    "uws-kernel.map symbol `{sym_name}` offset {sec_off:#x} exceeds PE section {pe_sec_name} size {pe_len:#x}"
                ));
            }
            checked_secs.insert(sec_idx);
            let vma = raw_vma.wrapping_sub(map_base).wrapping_add(pe.image_base);
            if sym_name == "efi_main" {
                if vma != pe.entry_point {
                    return Err(format!(
                        "uws-kernel.map `efi_main` VMA {vma:#x} != BOOTX64.EFI AddressOfEntryPoint {:#x} (stale map file?)",
                        pe.entry_point
                    ));
                }
                saw_entry_check = true;
            }
        }
    }

    if !checked_secs.contains(&1) {
        return Err(
            "uws-kernel.map missing .text (0001) section symbols matching PE headers".into(),
        );
    }
    if !saw_entry_check {
        return Err(
            "uws-kernel.map missing entry point (`entry point at` / `efi_main`) cross-check against PE AddressOfEntryPoint"
                .into(),
        );
    }

    parse_lld_map_symbols(map_text, pe.image_base)
}

pub fn find_crate_symbol(
    symbols: &[(u64, String)],
    crate_name: &str,
    module_or_type: &str,
    fn_name: &str,
) -> Result<u64, String> {
    let crate_tag = format!("{}{}", crate_name.len(), crate_name);
    let fn_tag = format!("{}{}", fn_name.len(), fn_name);
    let fn_tag_inh = format!("{fn_tag}E");
    let mod_tag = if module_or_type.is_empty() {
        String::new()
    } else {
        format!("{}{}", module_or_type.len(), module_or_type)
    };

    let mut matches: Vec<u64> = Vec::new();
    for (vma, sym) in symbols {
        let base = sym.split(".llvm.").next().unwrap_or(sym.as_str());
        if !base.contains(&crate_tag) || (!base.ends_with(&fn_tag) && !base.ends_with(&fn_tag_inh))
        {
            continue;
        }
        if !mod_tag.is_empty() && !base.contains(&mod_tag) {
            continue;
        }
        if !matches.contains(vma) {
            matches.push(*vma);
        }
    }

    let qual = if module_or_type.is_empty() {
        format!("{crate_name}::{fn_name}")
    } else {
        format!("{crate_name}::{module_or_type}::{fn_name}")
    };
    match matches.as_slice() {
        [vma] => Ok(*vma),
        [] => Err(format!(
            "required cryptographic symbol `{qual}` missing from build/uws-kernel.map"
        )),
        many => Err(format!(
            "ambiguous cryptographic symbol `{qual}` matched multiple VMAs in build/uws-kernel.map: {many:x?}"
        )),
    }
}

pub fn find_tls_symbol(
    symbols: &[(u64, String)],
    module: &str,
    fn_name: &str,
) -> Result<u64, String> {
    find_crate_symbol(symbols, "uws_tls", module, fn_name)
}

pub fn format_rip_symbol(symbols: &[(u64, String)], rip: u64) -> String {
    match symbols.binary_search_by_key(&rip, |(vma, _)| *vma) {
        Ok(idx) => format!("{}+0x0", symbols[idx].1),
        Err(0) => format!("{rip:#x}"),
        Err(idx) => {
            let (sym_vma, ref name) = symbols[idx - 1];
            format!("{name}+{:#x}", rip - sym_vma)
        }
    }
}

pub fn find_origin_verify_token_vma(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<u64, String> {
    let tok_vma = symbols
        .iter()
        .find(|(_, name)| name == "RAW_ORIGIN_VERIFY_TOKEN")
        .map(|(vma, _)| *vma)
        .ok_or_else(|| {
            "missing `RAW_ORIGIN_VERIFY_TOKEN` symbol in build/uws-kernel.map".to_string()
        })?;
    let rdata_end = pe.rdata_base + (pe.rdata.len() as u64);
    if tok_vma < pe.rdata_base || tok_vma + ORIGIN_VERIFY_TOKEN_LEN > rdata_end {
        return Err(format!(
            "`RAW_ORIGIN_VERIFY_TOKEN` VMA {tok_vma:#x}..+64 falls outside .rdata [{:#x}, {rdata_end:#x})",
            pe.rdata_base
        ));
    }
    Ok(tok_vma)
}

pub const ORIGIN_VERIFY_TOKEN_LEN: u64 = 64;

pub fn read_le_u16(buf: &[u8], off: usize) -> Result<u16, String> {
    let bytes: [u8; 2] = buf
        .get(off..off + 2)
        .ok_or_else(|| format!("read_le_u16 out of bounds at {off}"))?
        .try_into()
        .map_err(|_| format!("read_le_u16 slice error at {off}"))?;
    Ok(u16::from_le_bytes(bytes))
}

pub fn read_le_u32(buf: &[u8], off: usize) -> Result<u32, String> {
    let bytes: [u8; 4] = buf
        .get(off..off + 4)
        .ok_or_else(|| format!("read_le_u32 out of bounds at {off}"))?
        .try_into()
        .map_err(|_| format!("read_le_u32 slice error at {off}"))?;
    Ok(u32::from_le_bytes(bytes))
}

#[derive(Clone, Copy, Debug)]
pub struct StaticGlobalRegion {
    pub name: &'static str,
    pub base: u64,
    pub len: u64,
    pub is_dma: bool,
    pub is_sink: bool,
}

fn find_symbol_vma(symbols: &[(u64, String)], needle: &str) -> Result<u64, String> {
    symbols
        .iter()
        .find(|(_, n)| n == needle || n.ends_with(needle))
        .map(|(v, _)| *v)
        .ok_or_else(|| format!("symbol `{needle}` not found"))
}

impl SteadyStatePlacement {
    pub fn from_kernel_map(symbols: &[(u64, String)]) -> Result<Self, String> {
        let k_base = find_symbol_vma(symbols, "12KERNEL_STACK")
            .or_else(|_| find_symbol_vma(symbols, "KERNEL_STACK"))?;
        let nic_base = find_symbol_vma(symbols, "8LIVE_NIC")
            .or_else(|_| find_symbol_vma(symbols, "LIVE_NIC"))?;
        let content_base = find_symbol_vma(symbols, "12LIVE_CONTENT")
            .or_else(|_| find_symbol_vma(symbols, "LIVE_CONTENT"))?;
        let stack_top = k_base
            .checked_add(4096 + STEADY_STATE_STACK_BYTES)
            .ok_or_else(|| "KERNEL_STACK address overflow".to_string())?;
        let placement = Self {
            stack_top,
            nic_base,
            content_base,
            mmio_notify_base: MMIO_NOTIFY_BASE,
            mmio_isr_base: MMIO_ISR_BASE,
        };
        placement.validate_basic()?;
        Ok(placement)
    }

    pub fn non_isr_stack_floor(self) -> u64 {
        (self.stack_top - STEADY_STATE_STACK_BYTES) + 128
    }

    pub fn validate_basic(self) -> Result<(), String> {
        if self.stack_top < STEADY_STATE_STACK_BYTES + 4096 {
            return Err(format!(
                "SteadyStatePlacement invalid stack_top {:#x} (< 512 KiB + 4 KiB)",
                self.stack_top
            ));
        }
        if self.nic_base < 4096
            || self.content_base < 4096
            || self.mmio_notify_base < 4096
            || self.mmio_isr_base < 4096
        {
            return Err("SteadyStatePlacement base address < 4096".to_string());
        }
        for (label, addr) in [
            ("stack_top", self.stack_top),
            ("nic_base", self.nic_base),
            ("content_base", self.content_base),
            ("mmio_notify_base", self.mmio_notify_base),
            ("mmio_isr_base", self.mmio_isr_base),
        ] {
            if !addr.is_multiple_of(16) {
                return Err(format!(
                    "SteadyStatePlacement `{label}` ({addr:#x}) is not 16-byte aligned"
                ));
            }
        }
        let stack_start = self.stack_top - STEADY_STATE_STACK_BYTES;
        let nic_end = self
            .nic_base
            .checked_add(NIC_STRUCT_LEN)
            .ok_or_else(|| "LIVE_NIC end overflow".to_string())?;
        let content_end = self
            .content_base
            .checked_add(CONTENT_REF_LEN)
            .ok_or_else(|| "LIVE_CONTENT end overflow".to_string())?;
        let mmio_end = self
            .mmio_notify_base
            .checked_add(MMIO_NOTIFY_LEN)
            .ok_or_else(|| "MMIO_NOTIFY end overflow".to_string())?;
        let isr_end = self
            .mmio_isr_base
            .checked_add(MMIO_ISR_LEN)
            .ok_or_else(|| "MMIO_ISR end overflow".to_string())?;
        let spans = [
            ("KERNEL_STACK", stack_start, self.stack_top + 32),
            ("LIVE_NIC", self.nic_base, nic_end),
            ("LIVE_CONTENT", self.content_base, content_end),
            ("MMIO_NOTIFY", self.mmio_notify_base, mmio_end),
            ("MMIO_ISR", self.mmio_isr_base, isr_end),
        ];
        for i in 0..spans.len() {
            for j in (i + 1)..spans.len() {
                let (na, sa, ea) = spans[i];
                let (nb, sb, eb) = spans[j];
                if sa < eb && sb < ea {
                    return Err(format!(
                        "SteadyStatePlacement overlap between {na} [{sa:#x}, {ea:#x}) and {nb} [{sb:#x}, {eb:#x})"
                    ));
                }
            }
        }
        Ok(())
    }

    pub fn validate_disjoint_with_image(
        self,
        pe: &PeSections,
        globals: &[StaticGlobalRegion],
    ) -> Result<(), String> {
        self.validate_basic()?;
        let placement_spans = [
            (
                "KERNEL_STACK",
                self.stack_top - STEADY_STATE_STACK_BYTES,
                self.stack_top + 32,
            ),
            ("LIVE_NIC", self.nic_base, self.nic_base + NIC_STRUCT_LEN),
            (
                "LIVE_CONTENT",
                self.content_base,
                self.content_base + CONTENT_REF_LEN,
            ),
            (
                "MMIO_NOTIFY",
                self.mmio_notify_base,
                self.mmio_notify_base + MMIO_NOTIFY_LEN,
            ),
            (
                "MMIO_ISR",
                self.mmio_isr_base,
                self.mmio_isr_base + MMIO_ISR_LEN,
            ),
        ];
        for (p_name, ps, pe_end) in placement_spans {
            if !pe.rdata.is_empty() {
                let rs = pe.rdata_base;
                let re = rs + (pe.rdata.len() as u64);
                if ps < re && rs < pe_end {
                    return Err(format!(
                        "SteadyStatePlacement {p_name} [{ps:#x}, {pe_end:#x}) overlaps .rdata [{rs:#x}, {re:#x})"
                    ));
                }
            }
            for g in globals {
                let gs = g.base;
                let ge = gs + g.len;
                if ps < ge && gs < pe_end {
                    return Err(format!(
                        "SteadyStatePlacement {p_name} [{ps:#x}, {pe_end:#x}) overlaps {} [{gs:#x}, {ge:#x})",
                        g.name
                    ));
                }
            }
        }
        Ok(())
    }
}
