//! Pure-Rust MSF 7.00 PDB C13 line-table parser for `uws_kernel.pdb`.
//!
//! Resolves `0x...` VMAs in M2/M3 verification errors to `crates/.../file.rs:<line>`.

use std::collections::HashMap;
use std::path::Path;

const MSF7_MAGIC: &[u8; 32] = b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0";

#[derive(Clone, Debug)]
struct LineEntry {
    rva_start: u32,
    rva_end: u32,
    file_idx: u32,
    line: u32,
}

pub struct PdbLineIndex {
    entries: Vec<LineEntry>,
    files: Vec<String>,
}

fn r_u16(b: &[u8], off: usize) -> Option<u16> {
    let s = b.get(off..off + 2)?;
    Some(u16::from_le_bytes([s[0], s[1]]))
}

fn r_u32(b: &[u8], off: usize) -> Option<u32> {
    let s = b.get(off..off + 4)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn r_i32(b: &[u8], off: usize) -> Option<i32> {
    let s = b.get(off..off + 4)?;
    Some(i32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn read_msf_stream(
    data: &[u8],
    block_size: usize,
    blocks: &[u32],
    byte_len: usize,
) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(byte_len);
    for &blk in blocks {
        let off = (blk as usize).checked_mul(block_size)?;
        let end = (off + block_size).min(data.len());
        if off >= data.len() {
            return None;
        }
        let take = (byte_len - out.len()).min(end - off);
        out.extend_from_slice(&data[off..off + take]);
        if out.len() >= byte_len {
            break;
        }
    }
    if out.len() < byte_len {
        return None;
    }
    Some(out)
}

fn parse_msf7_streams(data: &[u8]) -> Option<Vec<Vec<u8>>> {
    if data.len() < 56 || &data[0..32] != MSF7_MAGIC {
        return None;
    }
    let block_size = r_u32(data, 32)? as usize;
    let _num_blocks = r_u32(data, 40)? as usize;
    let dir_bytes = r_u32(data, 44)? as usize;
    let dir_map_block = r_u32(data, 52)? as usize;
    if block_size == 0 || !block_size.is_power_of_two() {
        return None;
    }
    let num_dir_blocks = dir_bytes.div_ceil(block_size);
    let map_off = dir_map_block.checked_mul(block_size)?;
    let mut dir_blocks = Vec::with_capacity(num_dir_blocks);
    for i in 0..num_dir_blocks {
        dir_blocks.push(r_u32(data, map_off + i * 4)?);
    }
    let dir = read_msf_stream(data, block_size, &dir_blocks, dir_bytes)?;
    let num_streams = r_u32(&dir, 0)? as usize;
    let mut pos = 4 + num_streams * 4;
    let mut streams = Vec::with_capacity(num_streams);
    for s_idx in 0..num_streams {
        let len = r_u32(&dir, 4 + s_idx * 4)?;
        if len == u32::MAX || len == 0 {
            streams.push(Vec::new());
            continue;
        }
        let len = len as usize;
        let n_blks = len.div_ceil(block_size);
        let mut blks = Vec::with_capacity(n_blks);
        for _ in 0..n_blks {
            blks.push(r_u32(&dir, pos)?);
            pos += 4;
        }
        streams.push(read_msf_stream(data, block_size, &blks, len)?);
    }
    Some(streams)
}

fn parse_names_stream(pdb_stream: &[u8], streams: &[Vec<u8>]) -> Option<Vec<u8>> {
    // PDB Info stream (stream 1): header 28 bytes, then named stream map.
    if pdb_stream.len() < 36 {
        return None;
    }
    let str_bytes_len = r_u32(pdb_stream, 28)? as usize;
    let str_buf = pdb_stream.get(32..32 + str_bytes_len)?;
    let mut off = 32 + str_bytes_len;
    let _count = r_u32(pdb_stream, off)?;
    let cap = r_u32(pdb_stream, off + 4)? as usize;
    off += 8;
    // Present bitvector: u32 word_count + words
    let present_words = r_u32(pdb_stream, off)? as usize;
    off += 4;
    let present_off = off;
    off += present_words * 4;
    // Deleted bitvector: u32 word_count + words
    let deleted_words = r_u32(pdb_stream, off)? as usize;
    off += 4 + deleted_words * 4;
    for bucket in 0..cap {
        let word = r_u32(pdb_stream, present_off + (bucket / 32) * 4).unwrap_or(0);
        if (word & (1u32 << (bucket % 32))) != 0 {
            let name_off = r_u32(pdb_stream, off)? as usize;
            let stream_idx = r_u32(pdb_stream, off + 4)? as usize;
            off += 8;
            let end = str_buf[name_off..]
                .iter()
                .position(|&b| b == 0)
                .map(|p| name_off + p)?;
            if &str_buf[name_off..end] == b"/names" {
                return streams.get(stream_idx).cloned();
            }
        }
    }
    None
}

fn cstr_at(buf: &[u8], off: usize) -> Option<&str> {
    if off >= buf.len() {
        return None;
    }
    let end = buf[off..]
        .iter()
        .position(|&b| b == 0)
        .map(|p| off + p)
        .unwrap_or(buf.len());
    std::str::from_utf8(&buf[off..end]).ok()
}

fn normalize_path(p: &str) -> String {
    if let Some(pos) = p.find("crates/") {
        p[pos..].to_string()
    } else if let Some(pos) = p.find("crates\\") {
        p[pos..].replace('\\', "/")
    } else {
        p.replace('\\', "/")
    }
}

impl PdbLineIndex {
    pub fn load_for_efi(efi_path: &Path) -> Option<Self> {
        let pdb_path = efi_path.with_file_name("uws_kernel.pdb");
        let data = std::fs::read(pdb_path).ok()?;
        Self::from_pdb_bytes(&data)
    }

    pub fn from_pdb_bytes(data: &[u8]) -> Option<Self> {
        let streams = parse_msf7_streams(data)?;
        let pdb_stream = streams.get(1)?;
        let names_stream = parse_names_stream(pdb_stream, &streams)?;
        if names_stream.len() < 12 || r_u32(&names_stream, 0)? != 0xEFFE_EFFE {
            return None;
        }
        let names_len = r_u32(&names_stream, 8)? as usize;
        let names_buf = names_stream.get(12..12 + names_len)?;

        let dbi = streams.get(3)?;
        if dbi.len() < 64 {
            return None;
        }
        let mod_info_size = r_i32(dbi, 24)?.max(0) as usize;
        let sec_contrib_size = r_i32(dbi, 28)?.max(0) as usize;
        let sec_map_size = r_i32(dbi, 32)?.max(0) as usize;
        let src_info_size = r_i32(dbi, 36)?.max(0) as usize;
        let type_srv_size = r_i32(dbi, 40)?.max(0) as usize;
        let ec_size = r_i32(dbi, 52)?.max(0) as usize;
        let dbg_hdr_off = 64
            + mod_info_size
            + sec_contrib_size
            + sec_map_size
            + src_info_size
            + type_srv_size
            + ec_size;
        // DBI Optional Debug Header: index 5 (offset +20) is Section Header stream.
        let sec_hdr_stream_idx = r_u16(dbi, dbg_hdr_off + 5 * 2)? as usize;
        let sec_hdrs = streams.get(sec_hdr_stream_idx)?;
        let mut sec_rvas: Vec<u32> = Vec::new();
        for i in 0..(sec_hdrs.len() / 40) {
            // IMAGE_SECTION_HEADER.VirtualAddress is at offset 12.
            sec_rvas.push(r_u32(sec_hdrs, i * 40 + 12)?);
        }

        let mut files: Vec<String> = Vec::new();
        let mut file_map: HashMap<String, u32> = HashMap::new();
        let mut entries: Vec<LineEntry> = Vec::new();

        // Walk DBI ModInfo records (starting at offset 64).
        let mut pos = 64usize;
        let mod_end = 64 + mod_info_size;
        while pos + 64 <= mod_end {
            let mod_stream = r_u16(dbi, pos + 34)? as usize;
            let _sym_bytes = r_i32(dbi, pos + 36)?.max(0) as usize;
            let c11_bytes = r_i32(dbi, pos + 40)?.max(0) as usize;
            let c13_bytes = r_i32(dbi, pos + 44)?.max(0) as usize;
            pos += 64;
            // Skip ModuleName + ObjFileName (two NUL-terminated strings), then align to 4 bytes.
            for _ in 0..2 {
                while pos < mod_end && dbi[pos] != 0 {
                    pos += 1;
                }
                pos += 1;
            }
            pos = (pos + 3) & !3;

            if c13_bytes == 0 || mod_stream == 0xFFFF {
                continue;
            }
            let Some(ms) = streams.get(mod_stream) else {
                continue;
            };
            let c13_start = _sym_bytes + c11_bytes;
            let Some(c13) = ms.get(c13_start..c13_start + c13_bytes) else {
                continue;
            };

            // Pass 1: collect DEBUG_S_FILECHKSMS (0xF4) mapping checksum_off -> file_idx.
            let mut chksms: HashMap<u32, u32> = HashMap::new();
            let mut cpos = 0usize;
            while cpos + 8 <= c13.len() {
                let kind = r_u32(c13, cpos)?;
                let len = r_u32(c13, cpos + 4)? as usize;
                cpos += 8;
                let sub_end = (cpos + len).min(c13.len());
                if kind == 0xF4 {
                    let mut fpos = cpos;
                    while fpos + 8 <= sub_end {
                        let rel_off = (fpos - cpos) as u32;
                        let name_off = r_u32(c13, fpos)? as usize;
                        let hash_len = c13[fpos + 4] as usize;
                        if let Some(raw_name) = cstr_at(names_buf, name_off) {
                            let norm = normalize_path(raw_name);
                            let idx = if let Some(&id) = file_map.get(&norm) {
                                id
                            } else {
                                let id = files.len() as u32;
                                files.push(norm.clone());
                                file_map.insert(norm, id);
                                id
                            };
                            chksms.insert(rel_off, idx);
                        }
                        fpos += (6 + hash_len + 3) & !3;
                    }
                }
                cpos = (sub_end + 3) & !3;
            }

            // Pass 2: collect DEBUG_S_LINES (0xF2).
            let mut cpos = 0usize;
            while cpos + 8 <= c13.len() {
                let kind = r_u32(c13, cpos)?;
                let len = r_u32(c13, cpos + 4)? as usize;
                cpos += 8;
                let sub_end = (cpos + len).min(c13.len());
                if kind == 0xF2 && cpos + 12 <= sub_end {
                    let off_con = r_u32(c13, cpos)?;
                    let seg_con = r_u16(c13, cpos + 4)? as usize;
                    let flags = r_u16(c13, cpos + 6)?;
                    let _cb_con = r_u32(c13, cpos + 8)?;
                    let has_cols = (flags & 1) != 0;
                    if seg_con > 0 && seg_con <= sec_rvas.len() {
                        let base_rva = sec_rvas[seg_con - 1].saturating_add(off_con);
                        let mut lpos = cpos + 12;
                        while lpos + 12 <= sub_end {
                            let file_off = r_u32(c13, lpos)?;
                            let n_lines = r_u32(c13, lpos + 4)? as usize;
                            let cb_block = r_u32(c13, lpos + 8)? as usize;
                            let block_end = (lpos + cb_block).min(sub_end);
                            let file_idx = chksms.get(&file_off).copied().unwrap_or(0);
                            let mut line_off = lpos + 12;
                            let mut prev_rva: Option<(u32, u32)> = None;
                            for _ in 0..n_lines {
                                if line_off + 8 > block_end {
                                    break;
                                }
                                let off = r_u32(c13, line_off)?;
                                let flags_line = r_u32(c13, line_off + 4)?;
                                let line_no = flags_line & 0x00FF_FFFF;
                                let rva = base_rva.saturating_add(off);
                                if let Some((pr, pl)) = prev_rva {
                                    if rva > pr {
                                        entries.push(LineEntry {
                                            rva_start: pr,
                                            rva_end: rva,
                                            file_idx,
                                            line: pl,
                                        });
                                    }
                                }
                                prev_rva = Some((rva, line_no));
                                line_off += 8;
                            }
                            if let Some((pr, pl)) = prev_rva {
                                entries.push(LineEntry {
                                    rva_start: pr,
                                    rva_end: base_rva
                                        .saturating_add(_cb_con)
                                        .max(pr.saturating_add(1)),
                                    file_idx,
                                    line: pl,
                                });
                            }
                            let _ = has_cols;
                            if block_end <= lpos {
                                break;
                            }
                            lpos = block_end;
                        }
                    }
                }
                cpos = (sub_end + 3) & !3;
            }
        }

        entries.sort_by_key(|e| (e.rva_start, e.rva_end));
        Some(Self { entries, files })
    }

    pub fn resolve_vma(&self, image_base: u64, vma: u64) -> Option<(&str, u32)> {
        let rva = u32::try_from(vma.checked_sub(image_base)?).ok()?;
        let idx = self.entries.partition_point(|e| e.rva_start <= rva);
        if idx == 0 {
            return None;
        }
        let e = &self.entries[idx - 1];
        if rva < e.rva_end {
            let file = self.files.get(e.file_idx as usize)?;
            Some((file.as_str(), e.line))
        } else {
            None
        }
    }

    pub fn annotate_message(&self, image_base: u64, msg: &str) -> String {
        let mut out = String::with_capacity(msg.len() + 64);
        let bytes = msg.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if i + 2 < bytes.len()
                && bytes[i] == b'0'
                && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X')
            {
                let start = i;
                let mut j = i + 2;
                while j < bytes.len() && bytes[j].is_ascii_hexdigit() {
                    j += 1;
                }
                let tok = &msg[start..j];
                out.push_str(tok);
                if j > i + 2 {
                    if let Ok(vma) = u64::from_str_radix(&msg[i + 2..j], 16) {
                        if let Some((file, line)) = self.resolve_vma(image_base, vma) {
                            out.push_str(&format!(" ({file}:{line})"));
                        }
                    }
                }
                i = j;
            } else {
                let ch = msg[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
            }
        }
        out
    }
}
