//! Content-addressed disk cache for generated M2/M3 compositional unit certificates.
//!
//! Cache keys are SHA-256 hashes over:
//! - mode (`M2` or `M3`) + `GENERATOR_VERSION`
//! - `pe.text_base`, `pe.rdata_base`, `sha256(pe.rdata)`, `isr_entry_rip`
//! - `.text` bytes of the unit's root function and all internal callees reachable without
//!   crossing a contracted boundary
//! - canonical encoding of the unit's `DeclaredFnSpec` and all reachable boundary callees' specs
//! - for M3: all `ReleasePointSpec`s whose `rip` lies inside the unit's reachable `.text` bytes
//!
//! Cached certificates are **untrusted** until re-checked by the Verus-verified checker
//! (`check_m2_bundle` / `check_m3_bundle` / `check_m3_partial_unit`).

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};

use uws_tls::sha256::sha256;
use uws_x86_ct::isa::model::ReleasePointSpec;

use crate::cert_codec::encode_declared_fn_spec;
use crate::contracts::BoundaryContractTable;
use uws_ct_dag::pe::PeSections;
use uws_ct_dag::pe::is_dead_panic_symbol;

pub const GENERATOR_VERSION: u32 = 6;
const CACHE_MAGIC: &[u8; 8] = b"UWSCERT1";

pub fn cache_enabled(no_cache_flag: bool) -> bool {
    !no_cache_flag && std::env::var_os("UWS_NO_CERT_CACHE").is_none()
}

pub fn cache_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("UWS_CERT_CACHE_DIR") {
        PathBuf::from(dir)
    } else {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .unwrap_or_else(|| Path::new("."))
            .join("build/cert-cache")
    }
}

pub fn hex_key(key: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for &b in key {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

/// Hasher helper accumulating canonical bytes into a `Vec<u8>` and hashing with `uws_tls::sha256`.
pub struct CacheKeyBuilder {
    buf: Vec<u8>,
}

impl CacheKeyBuilder {
    pub fn new(mode_tag: &[u8]) -> Self {
        let mut buf = Vec::with_capacity(4096);
        buf.extend_from_slice(CACHE_MAGIC);
        buf.extend_from_slice(&GENERATOR_VERSION.to_le_bytes());
        buf.extend_from_slice(&(mode_tag.len() as u32).to_le_bytes());
        buf.extend_from_slice(mode_tag);
        Self { buf }
    }

    pub fn push_u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn push_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    pub fn push_bytes(&mut self, bytes: &[u8]) {
        self.push_u64(bytes.len() as u64);
        self.buf.extend_from_slice(bytes);
    }

    pub fn finish(self) -> [u8; 32] {
        sha256(&self.buf)
    }
}

/// Collect the `.text` bytes of `root_rip` and all internal functions reachable from it
/// without crossing any `boundary_rips` (and also return the sorted list of reachable
/// boundary RIPs).
pub fn collect_reachable_code_and_boundaries(
    pe: &PeSections,
    symbols: &[(u64, String)],
    root_rip: u64,
    boundary_rips: &HashSet<u64>,
) -> (Vec<(u64, Vec<u8>)>, Vec<u64>) {
    let mut visited_funcs: HashSet<u64> = HashSet::new();
    let mut func_bytes: BTreeMap<u64, Vec<u8>> = BTreeMap::new();
    let mut hit_boundaries: HashSet<u64> = HashSet::new();
    let mut queue: VecDeque<u64> = VecDeque::new();
    visited_funcs.insert(root_rip);
    queue.push_back(root_rip);

    while let Some(f_rip) = queue.pop_front() {
        let mut bb_visited: HashSet<u64> = HashSet::new();
        let mut bb_queue: VecDeque<u64> = VecDeque::new();
        let mut min_rip = f_rip;
        let mut max_rip = f_rip;
        bb_visited.insert(f_rip);
        bb_queue.push_back(f_rip);

        while let Some(mut rip) = bb_queue.pop_front() {
            loop {
                if rip < pe.code_base {
                    break;
                }
                let off = (rip - pe.code_base) as usize;
                if off >= pe.code.len() {
                    break;
                }
                let Ok((inst, inst_len)) =
                    super::explorer::decode_at_rip(pe.code_base, &pe.code, rip)
                else {
                    break;
                };
                let next_rip = rip + (inst_len as u64);
                if rip < min_rip {
                    min_rip = rip;
                }
                if next_rip > max_rip {
                    max_rip = next_rip;
                }
                match inst {
                    uws_x86_ct::isa::model::X86Inst::Ret | uws_x86_ct::isa::model::X86Inst::Hlt => {
                        break;
                    }
                    uws_x86_ct::isa::model::X86Inst::Jmp { target } => {
                        if bb_visited.insert(target) {
                            bb_queue.push_back(target);
                        }
                        break;
                    }
                    uws_x86_ct::isa::model::X86Inst::Jcc { target, .. } => {
                        if bb_visited.insert(target) {
                            bb_queue.push_back(target);
                        }
                        rip = next_rip;
                    }
                    uws_x86_ct::isa::model::X86Inst::Call { target } => {
                        if is_dead_panic_symbol(symbols, target) {
                            // Dead panic stub: never traversed.
                        } else if boundary_rips.contains(&target) {
                            hit_boundaries.insert(target);
                        } else if visited_funcs.insert(target) {
                            queue.push_back(target);
                        }
                        rip = next_rip;
                    }
                    _ => {
                        rip = next_rip;
                    }
                }
            }
        }

        if max_rip > min_rip && min_rip >= pe.code_base {
            let s = (min_rip - pe.code_base) as usize;
            let e = (max_rip - pe.code_base) as usize;
            if e <= pe.code.len() {
                func_bytes.insert(min_rip, pe.code[s..e].to_vec());
            }
        }
    }

    let mut bounds: Vec<u64> = hit_boundaries.into_iter().collect();
    bounds.sort_unstable();
    (func_bytes.into_iter().collect(), bounds)
}

/// Build a content-addressed SHA-256 cache key for a compositional unit (`M2_UNIT`, `M3_UNIT`,
/// `M2_ROOT`, or `M3_ROOT`) from its reachable `.text` bytes, its own contract/layout bytes,
/// all reachable boundary callees' contracts, and (for M3) release points inside its reachable
/// `.text` ranges.
#[allow(clippy::too_many_arguments)]
pub fn build_unit_cache_key(
    mode_tag: &[u8],
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    isr_entry_rip: u64,
    root_rip: u64,
    spec_bytes: &[u8],
    rps: Option<&[ReleasePointSpec]>,
) -> [u8; 32] {
    let boundary_rips: HashSet<u64> = table.contracts.iter().map(|c| c.entry_rip).collect();
    let (func_bytes, bounds) =
        collect_reachable_code_and_boundaries(pe, symbols, root_rip, &boundary_rips);

    let mut kb = CacheKeyBuilder::new(mode_tag);
    kb.push_u64(pe.code_base);
    kb.push_u64(pe.rdata_base);
    kb.push_bytes(&sha256(&pe.rdata));
    kb.push_u64(isr_entry_rip);
    kb.push_u64(table.stack_top);
    kb.push_u64(table.placement.nic_base);

    kb.push_u32(func_bytes.len() as u32);
    for (min_rip, bytes) in &func_bytes {
        kb.push_u64(*min_rip);
        kb.push_bytes(bytes);
    }

    kb.push_bytes(spec_bytes);

    kb.push_u32(bounds.len() as u32);
    for b_rip in bounds {
        kb.push_u64(b_rip);
        if let Some(c) = table.lookup_by_rip(b_rip) {
            kb.push_bytes(&encode_declared_fn_spec(&c.spec));
            kb.push_u32(c.alt_specs.len() as u32);
            for alt in &c.alt_specs {
                kb.push_bytes(&encode_declared_fn_spec(alt));
            }
        } else {
            kb.push_u32(0);
        }
    }

    if let Some(rps) = rps {
        let mut local_rps: Vec<(u32, &ReleasePointSpec)> = rps
            .iter()
            .enumerate()
            .filter(|(_, rp)| {
                func_bytes
                    .iter()
                    .any(|(min_rip, b)| rp.rip >= *min_rip && rp.rip < *min_rip + b.len() as u64)
            })
            .map(|(i, rp)| (i as u32, rp))
            .collect();
        local_rps.sort_by_key(|&(i, rp)| (rp.rip, i));
        kb.push_u32(local_rps.len() as u32);
        for (i, rp) in local_rps {
            kb.push_u32(i);
            let dbg = format!("{rp:?}");
            kb.push_bytes(dbg.as_bytes());
        }
    }

    kb.finish()
}

/// Atomically write `payload` to `dir/<hex>.bin` using a temp file + rename.
pub fn write_cached_bytes(dir: &Path, key: &[u8; 32], payload: &[u8]) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    let hex = hex_key(key);
    let final_path = dir.join(format!("{hex}.bin"));
    let tmp_path = dir.join(format!(
        "{hex}.{:?}.{}.tmp",
        std::thread::current().id(),
        std::process::id()
    ));
    let mut out = Vec::with_capacity(CACHE_MAGIC.len() + 4 + 32 + 8 + payload.len());
    out.extend_from_slice(CACHE_MAGIC);
    out.extend_from_slice(&GENERATOR_VERSION.to_le_bytes());
    out.extend_from_slice(key);
    out.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    out.extend_from_slice(payload);
    std::fs::write(&tmp_path, &out)?;
    std::fs::rename(&tmp_path, &final_path)?;
    Ok(())
}

/// Read `dir/<hex>.bin` and verify its magic, version, and embedded key.
pub fn read_cached_bytes(dir: &Path, key: &[u8; 32]) -> Option<Vec<u8>> {
    let hex = hex_key(key);
    let path = dir.join(format!("{hex}.bin"));
    let data = std::fs::read(path).ok()?;
    let hdr_len = CACHE_MAGIC.len() + 4 + 32 + 8;
    if data.len() < hdr_len {
        return None;
    }
    if &data[0..8] != CACHE_MAGIC {
        return None;
    }
    let ver = u32::from_le_bytes(data[8..12].try_into().ok()?);
    if ver != GENERATOR_VERSION {
        return None;
    }
    if &data[12..44] != key {
        return None;
    }
    let len = u64::from_le_bytes(data[44..52].try_into().ok()?) as usize;
    if data.len() != hdr_len + len {
        return None;
    }
    Some(data[hdr_len..].to_vec())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cert_cache_roundtrip_and_key_sensitivity() {
        let dir = std::env::temp_dir().join(format!("uws_cert_cache_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);

        let mut b1 = CacheKeyBuilder::new(b"M3");
        b1.push_u64(0x140001000);
        b1.push_bytes(&[0x90, 0xc3]);
        let k1 = b1.finish();

        let mut b2 = CacheKeyBuilder::new(b"M3");
        b2.push_u64(0x140001000);
        b2.push_bytes(&[0x90, 0xc2]); // 1-byte code mutation
        let k2 = b2.finish();
        assert_ne!(k1, k2);

        let mut b3 = CacheKeyBuilder::new(b"M2"); // mode mutation
        b3.push_u64(0x140001000);
        b3.push_bytes(&[0x90, 0xc3]);
        let k3 = b3.finish();
        assert_ne!(k1, k3);

        let payload = b"test-cert-payload-bytes";
        write_cached_bytes(&dir, &k1, payload).expect("write cache");
        assert_eq!(read_cached_bytes(&dir, &k1).as_deref(), Some(&payload[..]));
        assert_eq!(read_cached_bytes(&dir, &k2), None);

        // Corrupt cache file -> fail-safe None.
        let path = dir.join(format!("{}.bin", hex_key(&k1)));
        let mut bad = std::fs::read(&path).unwrap();
        bad[0] ^= 0xff;
        std::fs::write(&path, &bad).unwrap();
        assert_eq!(read_cached_bytes(&dir, &k1), None);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn build_unit_cache_key_hashes_rdata() {
        let mut pe = PeSections {
            image_base: 0x14000_0000,
            entry_point: 0x14000_1000,
            code_base: 0x14000_1000,
            code: vec![0x90, 0xc3],
            rdata_base: 0x14000_2000,
            rdata: vec![0x11, 0x22, 0x33, 0x44],
            reloc_ranges: Vec::new(),
            rw_ranges: Vec::new(),
            section_rvas: Vec::new(),
        };
        let symbols = vec![(0x14000_1000, "test_fn".to_string())];
        let table = BoundaryContractTable::with_placement(
            uws_ct_dag::pe::SteadyStatePlacement::synthetic_default(),
        );
        let k1 = build_unit_cache_key(
            b"M3_UNIT",
            &pe,
            &symbols,
            &table,
            0x14000_1000,
            0x14000_1000,
            b"spec",
            None,
        );
        pe.rdata[2] ^= 0x01;
        let k2 = build_unit_cache_key(
            b"M3_UNIT",
            &pe,
            &symbols,
            &table,
            0x14000_1000,
            0x14000_1000,
            b"spec",
            None,
        );
        assert_ne!(k1, k2, "mutating pe.rdata must change build_unit_cache_key");
    }
}
