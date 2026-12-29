//! Content-scoped, relocatable, content-addressed disk cache for generated M2/M3
//! compositional unit certificates.
//!
//! Cache keys are SHA-256 hashes over:
//! - mode (`M2_UNIT`, `M3_UNIT`, `M2_ROOT`, or `M3_ROOT`) + `GENERATOR_VERSION`
//! - normalized reachable `.text` instructions (masking `call rel32` and `rip+disp32`
//!   displacements to canonical internal-DFS-index / `BoundaryModuleId` / global-symbol /
//!   `.rdata`-reference identities)
//! - **referenced-only** `.rdata` bytes (never hashing the entire `.rdata` section or
//!   unreferenced `CONTENT` blob bytes)
//! - canonicalized encoding of the unit's `DeclaredFnSpec` or `OwnedSteadyStateLayout`
//!   (normalizing `ImageRdata`/`SecretRo` base+len, global bases, stack/nic/content/mmio/
//!   sentinel/ISR/root addresses)
//! - canonicalized reachable boundary callees' contracts (keyed by `BoundaryModuleId`, not RIP)
//! - for M3: canonicalized `ReleasePointSpec`s inside the unit's reachable `.text`
//!   (keyed by `(dfs_func_idx, off_in_func, id, what)`)
//!
//! Cached entries carry a `RelocManifest` recording the old build's concrete addresses so
//! `load_and_rebase_cached_unit` can safely rebase a cached `CompositionalUnitCert` onto a
//! shifted PE image (or resized `.rdata` / shifted globals).
//!
//! Cached certificates are **always untrusted** until re-checked fail-closed by the
//! Verus-verified checker (`reconstruct_and_check_cached_{safety,secrecy}_unit`,
//! `check_m2_bundle`, and `check_m3_bundle`).

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use uws_ct_dag::pe::{
    CONTENT_REF_LEN, MMIO_ISR_LEN, MMIO_NOTIFY_LEN, NIC_STRUCT_LEN, PeSections,
    STEADY_STATE_STACK_BYTES, is_dead_panic_symbol,
};
use uws_tls::sha256::sha256;
use uws_x86_ct::isa::model::{
    AluOp, MulForm, Operand, RegOrMem, ReleaseId, ReleasePointSpec, ReleaseValSource, ReleaseWhat,
    ShiftCount, ShiftOp, UnaryOp, Width, X86Inst,
};
use uws_x86_ct::isa::simd::{SimdElemWidth, SimdInst};
use uws_x86_ct::symbolic::cert::ReleaseWitness;
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlagPub, Constraint, ProofRule, RegionKind, SymNode, TrackedMemByte, VerifiedStep,
};
use uws_x86_ct::symbolic::step::SymCoreState;

use crate::cert_codec::{
    Reader, Writer, decode_declared_fn_spec, decode_unit_cert, encode_unit_cert, r_module_id,
    r_width, w_abs_byte, w_constraint, w_mem_region_spec, w_module_id, w_pub_mem_range,
    w_region_val_inv, w_sym_flags, w_sym_node, w_tracked_mem_byte, w_verified_step, w_width,
};
use crate::contracts::{
    BoundaryContractTable, BoundaryModuleId, CompositionalUnitCert, DeclaredFnSpec,
};
use crate::explorer::{
    OwnedBlockCert, OwnedBlockReleaseCert, OwnedFuncCert, OwnedFuncReleaseCert,
    OwnedSteadyStateLayout,
};

pub const GENERATOR_VERSION: u32 = 8;
const CACHE_MAGIC: &[u8; 8] = b"UWSCERT1";
const UNIT_ENVELOPE_MAGIC: &[u8; 4] = b"URMB";
const UNIT_ENVELOPE_VERSION: u32 = 1;

/// Minimum address threshold below which raw integers are never treated as relocatable pointers.
const MIN_RELOC_ADDR: u64 = 0x1000_0000;
/// Maximum byte span hashed for an `LEA` targeting a non-`CONTENT` `.rdata` address when the
/// next named `.rdata` symbol boundary is further away.
const MAX_LEA_RDATA_HASH_BYTES: usize = 1024;

// Lightweight process-wide cache telemetry (resettable for tests/benchmarks).
static CACHE_HITS: AtomicUsize = AtomicUsize::new(0);
static CACHE_REBASED_HITS: AtomicUsize = AtomicUsize::new(0);
static CACHE_MISSES: AtomicUsize = AtomicUsize::new(0);
static CACHE_REBASE_FAILURES: AtomicUsize = AtomicUsize::new(0);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CertCacheStats {
    pub hits: usize,
    pub rebased_hits: usize,
    pub misses: usize,
    pub rebase_failures: usize,
}

pub fn reset_cache_stats() {
    CACHE_HITS.store(0, Ordering::Relaxed);
    CACHE_REBASED_HITS.store(0, Ordering::Relaxed);
    CACHE_MISSES.store(0, Ordering::Relaxed);
    CACHE_REBASE_FAILURES.store(0, Ordering::Relaxed);
}

pub fn cache_stats() -> CertCacheStats {
    CertCacheStats {
        hits: CACHE_HITS.load(Ordering::Relaxed),
        rebased_hits: CACHE_REBASED_HITS.load(Ordering::Relaxed),
        misses: CACHE_MISSES.load(Ordering::Relaxed),
        rebase_failures: CACHE_REBASE_FAILURES.load(Ordering::Relaxed),
    }
}

pub fn record_cache_hit(rebased: bool) {
    CACHE_HITS.fetch_add(1, Ordering::Relaxed);
    if rebased {
        CACHE_REBASED_HITS.fetch_add(1, Ordering::Relaxed);
    }
}

pub fn record_cache_miss() {
    CACHE_MISSES.fetch_add(1, Ordering::Relaxed);
}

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

    pub fn push_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    pub fn push_u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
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

// ============================================================================
// Relocation Manifest & Canonical Address Resolution
// ============================================================================

/// Old-build concrete address anchors recorded alongside each cached unit certificate so it can
/// be safely rebased onto a shifted PE image or resized `.rdata`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelocManifest {
    pub root_rip: u64,
    pub isr_entry_rip: u64,
    pub sentinel_rip: u64,
    pub stack_top: u64,
    pub nic_base: u64,
    pub content_base: u64,
    pub mmio_notify_base: u64,
    pub mmio_isr_base: u64,
    /// Ordered by DFS discovery: `(entry_rip, min_rip, max_rip)`.
    pub func_entries: Vec<(u64, u64, u64)>,
    /// Ordered by DFS discovery: `(dfs_func_idx, bb_entry_rip)`.
    pub bb_rips: Vec<(u32, u64)>,
    /// Ordered by DFS discovery: `(dfs_func_idx, call_return_rip)`.
    pub call_ret_rips: Vec<(u32, u64)>,
    /// First-seen order of RIP-relative targets inside `.rdata`.
    pub rdata_refs: Vec<u64>,
    /// First-seen order of RIP-relative targets outside `.rdata` (globals / code / other).
    pub data_refs: Vec<u64>,
    /// `(is_secret_ro, base, len)` for each `ImageRdata`/`SecretRo` region in the unit spec/layout.
    pub rdata_regions: Vec<(bool, u64, u64)>,
    /// `(sym_name, sym_off, len, base)` for each named static `.data`/`.bss` region in the unit spec/layout.
    pub global_regions: Vec<(String, u64, u64, u64)>,
    /// Sorted reachable boundary callees: `(BoundaryModuleId, entry_rip)`.
    pub boundaries: Vec<(BoundaryModuleId, u64)>,
    /// Reachable M3 release points: `(old_rp_idx, id, dfs_func_idx, off_in_func, what)`.
    pub local_rps: Vec<(u16, ReleaseId, u32, u64, ReleaseWhat)>,
}

impl RelocManifest {
    pub fn same_addresses(&self, other: &Self) -> bool {
        self == other
    }
}

fn release_id_to_u8(id: ReleaseId) -> u8 {
    match id {
        ReleaseId::Rp1 => 1,
        ReleaseId::Rp2 => 2,
        ReleaseId::Rp3 => 3,
        ReleaseId::Rp4 => 4,
        ReleaseId::Rp5 => 5,
        ReleaseId::Rp6 => 6,
        ReleaseId::Rp7 => 7,
        ReleaseId::Rp8 => 8,
        ReleaseId::Rp9 => 9,
        ReleaseId::Rp10 => 10,
    }
}

fn release_id_from_u8(v: u8) -> Result<ReleaseId, String> {
    match v {
        1 => Ok(ReleaseId::Rp1),
        2 => Ok(ReleaseId::Rp2),
        3 => Ok(ReleaseId::Rp3),
        4 => Ok(ReleaseId::Rp4),
        5 => Ok(ReleaseId::Rp5),
        6 => Ok(ReleaseId::Rp6),
        7 => Ok(ReleaseId::Rp7),
        8 => Ok(ReleaseId::Rp8),
        9 => Ok(ReleaseId::Rp9),
        10 => Ok(ReleaseId::Rp10),
        _ => Err(format!("cert_cache: invalid ReleaseId {v}")),
    }
}

fn w_release_val_source(w: &mut Writer, s: ReleaseValSource) {
    match s {
        ReleaseValSource::Const(v) => {
            w.u8(0);
            w.u64(v);
        }
        ReleaseValSource::Reg { reg, width } => {
            w.u8(1);
            w.u8(reg);
            w_width(w, width);
        }
        ReleaseValSource::StackSlot { disp, width } => {
            w.u8(2);
            w.u32(disp);
            w_width(w, width);
        }
        ReleaseValSource::StackAddr { disp } => {
            w.u8(3);
            w.u32(disp);
        }
    }
}

fn r_release_val_source(r: &mut Reader<'_>) -> Result<ReleaseValSource, String> {
    match r.u8()? {
        0 => Ok(ReleaseValSource::Const(r.u64()?)),
        1 => Ok(ReleaseValSource::Reg {
            reg: r.u8()?,
            width: r_width(r)?,
        }),
        2 => Ok(ReleaseValSource::StackSlot {
            disp: r.u32()?,
            width: r_width(r)?,
        }),
        3 => Ok(ReleaseValSource::StackAddr { disp: r.u32()? }),
        v => Err(format!("cert_cache: invalid ReleaseValSource {v}")),
    }
}

fn w_release_what(w: &mut Writer, what: ReleaseWhat) {
    match what {
        ReleaseWhat::Reg { reg, width } => {
            w.u8(0);
            w.u8(reg);
            w_width(w, width);
        }
        ReleaseWhat::MemSlice {
            ptr_src,
            len_src,
            max_len,
        } => {
            w.u8(1);
            w_release_val_source(w, ptr_src);
            w_release_val_source(w, len_src);
            w.u64(max_len);
        }
    }
}

fn r_release_what(r: &mut Reader<'_>) -> Result<ReleaseWhat, String> {
    match r.u8()? {
        0 => Ok(ReleaseWhat::Reg {
            reg: r.u8()?,
            width: r_width(r)?,
        }),
        1 => Ok(ReleaseWhat::MemSlice {
            ptr_src: r_release_val_source(r)?,
            len_src: r_release_val_source(r)?,
            max_len: r.u64()?,
        }),
        v => Err(format!("cert_cache: invalid ReleaseWhat {v}")),
    }
}

fn encode_reloc_manifest(m: &RelocManifest) -> Vec<u8> {
    let mut w = Writer::new();
    w.u64(m.root_rip);
    w.u64(m.isr_entry_rip);
    w.u64(m.sentinel_rip);
    w.u64(m.stack_top);
    w.u64(m.nic_base);
    w.u64(m.content_base);
    w.u64(m.mmio_notify_base);
    w.u64(m.mmio_isr_base);
    w.vec(&m.func_entries, |w, &(e, mn, mx)| {
        w.u64(e);
        w.u64(mn);
        w.u64(mx);
    });
    w.vec(&m.bb_rips, |w, &(fi, rip)| {
        w.u32(fi);
        w.u64(rip);
    });
    w.vec(&m.call_ret_rips, |w, &(fi, rip)| {
        w.u32(fi);
        w.u64(rip);
    });
    w.vec(&m.rdata_refs, |w, &a| w.u64(a));
    w.vec(&m.data_refs, |w, &a| w.u64(a));
    w.vec(&m.rdata_regions, |w, &(is_sec, base, len)| {
        w.bool(is_sec);
        w.u64(base);
        w.u64(len);
    });
    w.vec(&m.global_regions, |w, (sym, off, len, base)| {
        w.str(sym);
        w.u64(*off);
        w.u64(*len);
        w.u64(*base);
    });
    w.vec(&m.boundaries, |w, &(id, rip)| {
        w_module_id(w, id);
        w.u64(rip);
    });
    w.vec(&m.local_rps, |w, &(old_idx, id, fi, off, what)| {
        w.u16(old_idx);
        w.u8(release_id_to_u8(id));
        w.u32(fi);
        w.u64(off);
        w_release_what(w, what);
    });
    w.into_vec()
}

fn decode_reloc_manifest(r: &mut Reader<'_>) -> Result<RelocManifest, String> {
    Ok(RelocManifest {
        root_rip: r.u64()?,
        isr_entry_rip: r.u64()?,
        sentinel_rip: r.u64()?,
        stack_top: r.u64()?,
        nic_base: r.u64()?,
        content_base: r.u64()?,
        mmio_notify_base: r.u64()?,
        mmio_isr_base: r.u64()?,
        func_entries: r.vec(|r| Ok((r.u64()?, r.u64()?, r.u64()?)))?,
        bb_rips: r.vec(|r| Ok((r.u32()?, r.u64()?)))?,
        call_ret_rips: r.vec(|r| Ok((r.u32()?, r.u64()?)))?,
        rdata_refs: r.vec(Reader::u64)?,
        data_refs: r.vec(Reader::u64)?,
        rdata_regions: r.vec(|r| Ok((r.bool()?, r.u64()?, r.u64()?)))?,
        global_regions: r.vec(|r| Ok((r.string()?, r.u64()?, r.u64()?, r.u64()?)))?,
        boundaries: r.vec(|r| Ok((r_module_id(r)?, r.u64()?)))?,
        local_rps: r.vec(|r| {
            Ok((
                r.u16()?,
                release_id_from_u8(r.u8()?)?,
                r.u32()?,
                r.u64()?,
                r_release_what(r)?,
            ))
        })?,
    })
}

// ============================================================================
// Symbol Index & Content-Blob Detection
// ============================================================================

struct SymbolIndex<'a> {
    rdata_syms: Vec<(u64, &'a str)>,
    /// Named `.data`/`.bss` symbols strictly after `.rdata` (and outside `.text`).
    data_syms: Vec<(u64, &'a str)>,
    /// Sorted byte offsets within `pe.rdata` of 8-byte `DIR64` base relocations.
    rdata_relocs: Vec<usize>,
    content_blob: Option<(u64, u64)>,
    /// Start byte offset within `pe.rdata` of trailing PE Debug Directory / CodeView `RSDS`
    /// metadata (and adjacent `.rdata -> .text` unwind RVAs) excluded from `LEA` tail hashing.
    debug_tail_off: Option<usize>,
}

impl<'a> SymbolIndex<'a> {
    fn new(pe: &PeSections, symbols: &'a [(u64, String)]) -> Self {
        let rdata_start = pe.rdata_base;
        let rdata_end = pe.rdata_base.saturating_add(pe.rdata.len() as u64);
        let code_start = pe.code_base;
        let code_end = pe.code_base.saturating_add(pe.code.len() as u64);

        let mut rdata_syms = Vec::new();
        let mut data_syms = Vec::new();
        for (vma, name) in symbols {
            if *vma >= rdata_start && *vma < rdata_end {
                rdata_syms.push((*vma, name.as_str()));
            } else if !(*vma >= code_start && *vma < code_end) {
                data_syms.push((*vma, name.as_str()));
            }
        }
        rdata_syms.sort_by_key(|&(v, n)| (v, n));
        data_syms.sort_by_key(|&(v, n)| (v, n));
        let mut rdata_relocs: Vec<usize> = pe
            .reloc_ranges
            .iter()
            .filter_map(|&(vma, len)| {
                if len == 8 && vma >= rdata_start && vma.saturating_add(8) <= rdata_end {
                    Some((vma - rdata_start) as usize)
                } else {
                    None
                }
            })
            .collect();
        rdata_relocs.sort_unstable();
        let content_blob = find_content_blob_slice_opt(pe, symbols);
        let debug_tail_off = find_rdata_debug_tail_off(pe, &rdata_relocs);
        Self {
            rdata_syms,
            data_syms,
            rdata_relocs,
            content_blob,
            debug_tail_off,
        }
    }

    /// True if `pe.rdata[off..off + 24]` is a Rust `core::panic::Location<'static>` struct:
    /// `{ file_ptr: DIR64 -> .rdata "*.rs", file_len: 1..=256, line: u32, col: u32 }`.
    fn is_panic_location(&self, pe: &PeSections, off: usize) -> bool {
        if off + 24 > pe.rdata.len() {
            return false;
        }
        if self.rdata_relocs.binary_search(&off).is_err() {
            return false;
        }
        let ptr = u64::from_le_bytes(pe.rdata[off..off + 8].try_into().unwrap());
        let len = u64::from_le_bytes(pe.rdata[off + 8..off + 16].try_into().unwrap());
        if len < 3 || len > 256 {
            return false;
        }
        let Some(str_off) = ptr.checked_sub(pe.rdata_base) else {
            return false;
        };
        let Ok(str_off) = usize::try_from(str_off) else {
            return false;
        };
        let len = len as usize;
        if str_off.saturating_add(len) > pe.rdata.len() {
            return false;
        }
        &pe.rdata[str_off + len - 3..str_off + len] == b".rs"
    }

    fn nearest_data_sym(&self, addr: u64) -> Option<(&'a str, u64)> {
        let idx = self.data_syms.partition_point(|&(v, _)| v <= addr);
        if idx == 0 {
            return None;
        }
        let (sym_vma, sym_name) = self.data_syms[idx - 1];
        // Ignore symbols wildly far away (> 64 MiB) to avoid bogus matches against stack/MMIO.
        let off = addr.checked_sub(sym_vma)?;
        if off > 64 * 1024 * 1024 {
            return None;
        }
        Some((sym_name, off))
    }

    fn next_rdata_sym_after(&self, addr: u64) -> Option<u64> {
        let idx = self.rdata_syms.partition_point(|&(v, _)| v <= addr);
        self.rdata_syms.get(idx).map(|&(v, _)| v)
    }
}

fn find_content_blob_slice_opt(pe: &PeSections, symbols: &[(u64, String)]) -> Option<(u64, u64)> {
    let rdata_end = pe.rdata_base.checked_add(pe.rdata.len() as u64)?;
    if let Some(&(vma, _)) = symbols.iter().find(|(_, s)| s.contains("7CONTENT0"))
        && vma >= pe.rdata_base
        && vma + 16 <= rdata_end
    {
        let off = (vma - pe.rdata_base) as usize;
        if &pe.rdata[off..off + 4] == b"UWSC" {
            let len = (rdata_end - vma).min(compute_uwsc_blob_len(&pe.rdata[off..]) as u64);
            return Some((vma, len));
        }
    }
    for off in (0..pe.rdata.len().saturating_sub(16)).step_by(4) {
        if &pe.rdata[off..off + 4] == b"UWSC"
            && u32::from_le_bytes(pe.rdata[off + 4..off + 8].try_into().unwrap()) == 1
        {
            let len = compute_uwsc_blob_len(&pe.rdata[off..]) as u64;
            return Some((pe.rdata_base + (off as u64), len));
        }
    }
    None
}

fn compute_uwsc_blob_len(slice: &[u8]) -> usize {
    if slice.len() < 16 {
        return slice.len();
    }
    let count = u32::from_le_bytes(slice[8..12].try_into().unwrap()) as usize;
    let table_end = 16usize.saturating_add(count.saturating_mul(40));
    let mut max_end = table_end.min(slice.len());
    for i in 0..count {
        let eb = 16 + i * 40;
        if eb + 40 > slice.len() {
            break;
        }
        for r in 0..5 {
            let ro = eb + r * 8;
            let off = u32::from_le_bytes(slice[ro..ro + 4].try_into().unwrap()) as usize;
            let len = u32::from_le_bytes(slice[ro + 4..ro + 8].try_into().unwrap()) as usize;
            let end = off.saturating_add(len);
            if end <= slice.len() && end > max_end {
                max_end = end;
            }
        }
    }
    max_end
}

// ============================================================================
// x86_64 RIP-Relative Instruction Inspection & Normalization
// ============================================================================

fn simd_elem_bytes(elem: SimdElemWidth) -> usize {
    match elem {
        SimdElemWidth::B8 => 1,
        SimdElemWidth::W16 => 2,
        SimdElemWidth::D32 => 4,
        SimdElemWidth::Q64 => 8,
    }
}

/// If `inst` contains a `rip_rel: true` `MemAddr`, return `(disp, disp_byte_offset_in_raw, read_len)`.
/// `read_len == None` indicates `LEA` (address-only reference with statically unknown slice length).
fn find_rip_rel_disp(inst: &X86Inst, raw: &[u8]) -> Option<(i64, usize, Option<usize>)> {
    #[derive(Clone, Copy)]
    enum ImmSpec {
        None,
        Exact(usize),
        Imm8OrWidth(u64, usize),
        ShiftImm(u8),
    }

    let check_rm = |rm: RegOrMem| -> Option<i64> {
        match rm {
            RegOrMem::Mem(a) if a.rip_rel => Some(a.disp),
            _ => None,
        }
    };
    let check_op = |op: Operand| -> Option<i64> {
        match op {
            Operand::Mem(a) if a.rip_rel => Some(a.disp),
            _ => None,
        }
    };
    let width_imm_len = |w: Width| -> usize {
        match w {
            Width::W8 => 1,
            Width::W16 => 2,
            Width::W32 | Width::W64 => 4,
        }
    };

    let (disp, imm_spec, read_len): (i64, ImmSpec, Option<usize>) = match *inst {
        X86Inst::Mov {
            width, dst, src_op, ..
        } => {
            if let Some(d) = check_rm(dst) {
                let imm = match src_op {
                    Operand::Imm(_) => ImmSpec::Exact(width_imm_len(width)),
                    _ => ImmSpec::None,
                };
                (d, imm, Some(width.byte_len()))
            } else {
                (check_op(src_op)?, ImmSpec::None, Some(width.byte_len()))
            }
        }
        X86Inst::Movzx { src_width, src, .. } | X86Inst::Movsx { src_width, src, .. } => {
            (check_rm(src)?, ImmSpec::None, Some(src_width.byte_len()))
        }
        X86Inst::Lea { addr, .. } => {
            if !addr.rip_rel {
                return None;
            }
            (addr.disp, ImmSpec::None, None)
        }
        X86Inst::AluBin {
            width, dst, src_op, ..
        } => {
            if let Some(d) = check_rm(dst) {
                let imm = match src_op {
                    Operand::Imm(v) => match width {
                        Width::W8 => ImmSpec::Exact(1),
                        _ => ImmSpec::Imm8OrWidth(v, width_imm_len(width)),
                    },
                    _ => ImmSpec::None,
                };
                (d, imm, Some(width.byte_len()))
            } else {
                (check_op(src_op)?, ImmSpec::None, Some(width.byte_len()))
            }
        }
        X86Inst::AluUnary { width, dst, .. } => {
            (check_rm(dst)?, ImmSpec::None, Some(width.byte_len()))
        }
        X86Inst::Shift {
            width, dst, count, ..
        } => {
            let imm = match count {
                ShiftCount::Imm(n) => ImmSpec::ShiftImm(n),
                ShiftCount::Cl => ImmSpec::None,
            };
            (check_rm(dst)?, imm, Some(width.byte_len()))
        }
        X86Inst::DoubleShift {
            width, dst, count, ..
        } => {
            let imm = match count {
                ShiftCount::Imm(_) => ImmSpec::Exact(1),
                ShiftCount::Cl => ImmSpec::None,
            };
            (check_rm(dst)?, imm, Some(width.byte_len()))
        }
        X86Inst::BitTest {
            width,
            base,
            bit_off,
            ..
        } => {
            let imm = match bit_off {
                Operand::Imm(_) => ImmSpec::Exact(1),
                _ => ImmSpec::None,
            };
            (check_rm(base)?, imm, Some(width.byte_len()))
        }
        X86Inst::Mul { width, form, .. } => {
            let (src, imm) = match form {
                MulForm::OneOp { src } | MulForm::TwoOp { src, .. } => (src, ImmSpec::None),
                MulForm::ThreeOp { src, imm, .. } => (
                    src,
                    match width {
                        Width::W8 => ImmSpec::Exact(1),
                        _ => ImmSpec::Imm8OrWidth(imm, width_imm_len(width)),
                    },
                ),
            };
            (check_rm(src)?, imm, Some(width.byte_len()))
        }
        X86Inst::Mulx { width, src, .. }
        | X86Inst::Adcx { width, src, .. }
        | X86Inst::Adox { width, src, .. }
        | X86Inst::Div { width, src, .. }
        | X86Inst::Cmovcc { width, src, .. } => {
            (check_rm(src)?, ImmSpec::None, Some(width.byte_len()))
        }
        X86Inst::Setcc { dst, .. } => (check_rm(dst)?, ImmSpec::None, Some(1)),
        X86Inst::Push { src_op } => (check_op(src_op)?, ImmSpec::None, Some(8)),
        X86Inst::Xchg { width, rm, .. } => (check_rm(rm)?, ImmSpec::None, Some(width.byte_len())),
        X86Inst::Xadd { width, dst, .. } | X86Inst::Cmpxchg { width, dst, .. } => {
            (check_rm(dst)?, ImmSpec::None, Some(width.byte_len()))
        }
        X86Inst::Simd(s) => match s {
            SimdInst::VmovdquLoad { is_256, src, .. }
            | SimdInst::VmovdqaLoad { is_256, src, .. } => {
                if !src.rip_rel {
                    return None;
                }
                (src.disp, ImmSpec::None, Some(if is_256 { 32 } else { 16 }))
            }
            SimdInst::VmovdquStore { is_256, dst, .. }
            | SimdInst::VmovdqaStore { is_256, dst, .. } => {
                if !dst.rip_rel {
                    return None;
                }
                (dst.disp, ImmSpec::None, Some(if is_256 { 32 } else { 16 }))
            }
            SimdInst::VmovdToXmm { src, .. } => (check_rm(src)?, ImmSpec::None, Some(4)),
            SimdInst::VmovqToXmm { src, .. } => (check_rm(src)?, ImmSpec::None, Some(8)),
            SimdInst::VmovdFromXmm { dst, .. } => (check_rm(dst)?, ImmSpec::None, Some(4)),
            SimdInst::VmovqFromXmm { dst, .. } => (check_rm(dst)?, ImmSpec::None, Some(8)),
            SimdInst::Vpbroadcast {
                elem,
                src_is_mem,
                src_mem,
                ..
            } => {
                if !src_is_mem || !src_mem.rip_rel {
                    return None;
                }
                (src_mem.disp, ImmSpec::None, Some(simd_elem_bytes(elem)))
            }
            SimdInst::Vbroadcasti128 { src, .. } => {
                if !src.rip_rel {
                    return None;
                }
                (src.disp, ImmSpec::None, Some(16))
            }
            SimdInst::SimdBin {
                is_256,
                src2_is_mem,
                src2_mem,
                ..
            } => {
                if !src2_is_mem || !src2_mem.rip_rel {
                    return None;
                }
                (
                    src2_mem.disp,
                    ImmSpec::None,
                    Some(if is_256 { 32 } else { 16 }),
                )
            }
            SimdInst::SimdShuffleImm {
                is_256,
                src_is_mem,
                src_mem,
                ..
            } => {
                if !src_is_mem || !src_mem.rip_rel {
                    return None;
                }
                (
                    src_mem.disp,
                    ImmSpec::Exact(1),
                    Some(if is_256 { 32 } else { 16 }),
                )
            }
            SimdInst::SimdBinImm {
                is_256,
                src2_is_mem,
                src2_mem,
                ..
            } => {
                if !src2_is_mem || !src2_mem.rip_rel {
                    return None;
                }
                (
                    src2_mem.disp,
                    ImmSpec::Exact(1),
                    Some(if is_256 { 32 } else { 16 }),
                )
            }
            SimdInst::Vextracti128 {
                dst_is_mem,
                dst_mem,
                ..
            } => {
                if !dst_is_mem || !dst_mem.rip_rel {
                    return None;
                }
                (dst_mem.disp, ImmSpec::Exact(1), Some(16))
            }
            SimdInst::VmovdquReg { .. }
            | SimdInst::VmovdqaReg { .. }
            | SimdInst::PxorSse { .. }
            | SimdInst::SimdShiftImm { .. }
            | SimdInst::Vzeroupper
            | SimdInst::Vzeroall => return None,
        },
        X86Inst::Nop
        | X86Inst::Lfence
        | X86Inst::Cld
        | X86Inst::Std
        | X86Inst::Cdqe { .. }
        | X86Inst::Cqo { .. }
        | X86Inst::Bswap { .. }
        | X86Inst::Pop { .. }
        | X86Inst::Leave
        | X86Inst::Jmp { .. }
        | X86Inst::Jcc { .. }
        | X86Inst::Call { .. }
        | X86Inst::Ret
        | X86Inst::RepMovs { .. }
        | X86Inst::RepStos { .. }
        | X86Inst::PortIn { .. }
        | X86Inst::PortOut { .. }
        | X86Inst::Rdrand { .. }
        | X86Inst::Rdseed { .. }
        | X86Inst::Cpuid
        | X86Inst::Rdtsc
        | X86Inst::Sti
        | X86Inst::Cli
        | X86Inst::Hlt
        | X86Inst::Iretq
        | X86Inst::Ud2 => return None,
    };

    let disp32 = (disp as i32).to_le_bytes();
    let check_at = |imm_len: usize| -> Option<usize> {
        let end = raw.len().checked_sub(imm_len)?;
        let start = end.checked_sub(4)?;
        if raw[start..end] == disp32 {
            Some(start)
        } else {
            None
        }
    };

    let disp_pos = match imm_spec {
        ImmSpec::None => check_at(0)?,
        ImmSpec::Exact(n) => check_at(n)?,
        ImmSpec::Imm8OrWidth(v, w_len) => {
            if let Some(pos) = check_at(1)
                && let Some(&b) = raw.last()
                && (b as i8 as i64 as u64) == v
            {
                pos
            } else {
                check_at(w_len)?
            }
        }
        ImmSpec::ShiftImm(n) => {
            if n == 1
                && let Some(pos) = check_at(0)
            {
                pos
            } else if raw.last() == Some(&n) {
                check_at(1)?
            } else {
                return None;
            }
        }
    };

    Some((disp, disp_pos, read_len))
}

fn find_rdata_debug_tail_off(pe: &PeSections, rdata_relocs: &[usize]) -> Option<usize> {
    // Only inspect the tail of `.rdata` where LLD places `.rdata -> .text` RVAs and the
    // CodeView `RSDS` PDB debug record (which changes GUID/RVA every build).
    let scan_start = pe.rdata.len().saturating_sub(512);
    let rsds_off =
        (scan_start..pe.rdata.len().saturating_sub(4)).find(|&i| &pe.rdata[i..i + 4] == b"RSDS")?;
    // Pull back past the preceding `IMAGE_DEBUG_DIRECTORY` (28 B) and any trailing
    // non-relocated table bytes back to the end of the last `DIR64` relocation before `RSDS`
    // (if one lies within 256 bytes, e.g. end of `core::panic::Location` array).
    let dbg_start = rsds_off.saturating_sub(28);
    if let Some(&last_reloc) = rdata_relocs
        .iter()
        .rev()
        .find(|&&r| r + 24 <= rsds_off && rsds_off.saturating_sub(r) <= 256)
    {
        return Some(last_reloc.saturating_add(24).min(dbg_start));
    }
    Some(dbg_start)
}

fn hash_rdata_ref(
    kb: &mut CacheKeyBuilder,
    pe: &PeSections,
    sym_idx: &SymbolIndex<'_>,
    target: u64,
    read_len: Option<usize>,
) {
    let off = (target - pe.rdata_base) as usize;
    if off >= pe.rdata.len() {
        kb.push_u8(0);
        return;
    }
    if let Some((cb_vma, cb_len)) = sym_idx.content_blob
        && target >= cb_vma
        && target < cb_vma.saturating_add(cb_len)
    {
        // Reference directly targets the baked-in `CONTENT` blob.
        let cb_off = (cb_vma - pe.rdata_base) as usize;
        let cb_end = cb_off.saturating_add(cb_len as usize).min(pe.rdata.len());
        kb.push_u8(2);
        kb.push_u64(target - cb_vma);
        kb.push_u64(cb_len);
        kb.push_bytes(&sha256(&pe.rdata[cb_off..cb_end]));
        return;
    }
    let end = match read_len {
        Some(w) => off.saturating_add(w).min(pe.rdata.len()),
        None => {
            // `LEA` into `.rdata`:
            // - A Rust `core::panic::Location` struct is strictly 24 bytes; hash its filename
            //   string + `(line, col)` directly so padding shifts between `CONTENT` and string
            //   literals never bust cache keys.
            if sym_idx.is_panic_location(pe, off) {
                let ptr = u64::from_le_bytes(pe.rdata[off..off + 8].try_into().unwrap());
                let str_off = (ptr - pe.rdata_base) as usize;
                let str_len =
                    u64::from_le_bytes(pe.rdata[off + 8..off + 16].try_into().unwrap()) as usize;
                kb.push_u8(3);
                kb.push_bytes(&pe.rdata[str_off..str_off + str_len]);
                kb.push_bytes(&pe.rdata[off + 16..off + 24]);
                return;
            }
            // - Otherwise hash up to the next named `.rdata` symbol, the start of `CONTENT`,
            //   the trailing PE Debug Directory / `RSDS` tail, or cap at 1024 B.
            let mut limit = off
                .saturating_add(MAX_LEA_RDATA_HASH_BYTES)
                .min(pe.rdata.len());
            if let Some(next_sym) = sym_idx.next_rdata_sym_after(target) {
                let next_off = (next_sym - pe.rdata_base) as usize;
                if next_off > off {
                    limit = limit.min(next_off);
                }
            }
            if let Some((cb_vma, _)) = sym_idx.content_blob
                && target < cb_vma
            {
                let cb_off = (cb_vma - pe.rdata_base) as usize;
                if cb_off > off {
                    limit = limit.min(cb_off);
                }
            }
            if let Some(dbg_off) = sym_idx.debug_tail_off
                && dbg_off > off
            {
                limit = limit.min(dbg_off);
            }
            limit
        }
    };
    kb.push_u8(1);
    let rdata_end = pe.rdata_base.saturating_add(pe.rdata.len() as u64);
    let same_side_of_content = |a: u64, b: u64| -> bool {
        match sym_idx.content_blob {
            None => true,
            Some((cb_vma, cb_len)) => {
                let cb_end = cb_vma.saturating_add(cb_len);
                (a < cb_vma && b < cb_vma) || (a >= cb_end && b >= cb_end)
            }
        }
    };
    let mut cursor = off;
    let mut r_idx = sym_idx.rdata_relocs.partition_point(|&ro| ro < off);
    while r_idx < sym_idx.rdata_relocs.len() {
        let reloc_off = sym_idx.rdata_relocs[r_idx];
        r_idx += 1;
        if reloc_off + 8 > end {
            break;
        }
        if reloc_off < cursor {
            continue;
        }
        kb.push_u8(0);
        kb.push_bytes(&pe.rdata[cursor..reloc_off]);
        let ptr = u64::from_le_bytes(pe.rdata[reloc_off..reloc_off + 8].try_into().unwrap());
        if ptr >= pe.rdata_base && ptr < rdata_end {
            if same_side_of_content(ptr, target) {
                kb.push_u8(2);
                kb.push_u64(ptr.wrapping_sub(target));
            } else if let Some((cb_vma, cb_len)) = sym_idx.content_blob {
                let cb_end = cb_vma.saturating_add(cb_len);
                if ptr < cb_vma {
                    kb.push_u8(3);
                    kb.push_u64(ptr.wrapping_sub(pe.rdata_base));
                } else if ptr >= cb_end {
                    kb.push_u8(6);
                    kb.push_u64(ptr.wrapping_sub(cb_end));
                } else {
                    kb.push_u8(7);
                    kb.push_u64(ptr.wrapping_sub(cb_vma));
                }
            } else {
                kb.push_u8(2);
                kb.push_u64(ptr.wrapping_sub(target));
            }
        } else if let Some((sym_name, sym_off)) = sym_idx.nearest_data_sym(ptr) {
            kb.push_u8(4);
            kb.push_bytes(sym_name.as_bytes());
            kb.push_u64(sym_off);
        } else {
            kb.push_u8(5);
            kb.push_u64(ptr);
        }
        cursor = reloc_off + 8;
    }
    if cursor < end {
        kb.push_u8(0);
        kb.push_bytes(&pe.rdata[cursor..end]);
    }
}

/// Collect the `.text` bytes of `root_rip` and all internal functions reachable from it
/// without crossing any `boundary_rips` (and also return the sorted list of reachable
/// boundary RIPs). Kept public for existing callers.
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
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => {
                        break;
                    }
                    X86Inst::Hlt => {
                        if bb_visited.insert(next_rip) {
                            bb_queue.push_back(next_rip);
                        }
                        break;
                    }
                    X86Inst::Jmp { target } => {
                        if is_dead_panic_symbol(symbols, target) {
                            // Dead panic tail-call: never traversed.
                        } else if boundary_rips.contains(&target) {
                            hit_boundaries.insert(target);
                        } else if bb_visited.insert(target) {
                            bb_queue.push_back(target);
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if bb_visited.insert(target) {
                            bb_queue.push_back(target);
                        }
                        rip = next_rip;
                    }
                    X86Inst::Call { target } => {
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

#[allow(clippy::too_many_arguments)]
fn collect_reachable_reloc_and_hash(
    kb: &mut CacheKeyBuilder,
    pe: &PeSections,
    symbols: &[(u64, String)],
    sym_idx: &SymbolIndex<'_>,
    table: &BoundaryContractTable,
    isr_entry_rip: u64,
    root_rip: u64,
    boundary_rips: &HashSet<u64>,
    rps: Option<&[ReleasePointSpec]>,
) -> RelocManifest {
    let rdata_start = pe.rdata_base;
    let rdata_end = pe.rdata_base.saturating_add(pe.rdata.len() as u64);
    let code_start = pe.code_base;
    let code_end = pe.code_base.saturating_add(pe.code.len() as u64);

    // Deterministic DFS assignment of function indices.
    let mut func_to_idx: HashMap<u64, u32> = HashMap::new();
    let mut func_order: Vec<u64> = Vec::new();
    let mut hit_boundaries: HashSet<u64> = HashSet::new();
    let mut rdata_ref_idx: HashMap<u64, u32> = HashMap::new();
    let mut rdata_refs: Vec<u64> = Vec::new();
    let mut data_ref_idx: HashMap<u64, u32> = HashMap::new();
    let mut data_refs: Vec<u64> = Vec::new();
    let mut bb_rips: Vec<(u32, u64)> = Vec::new();
    let mut call_ret_rips: Vec<(u32, u64)> = Vec::new();
    let mut func_entries: Vec<(u64, u64, u64)> = Vec::new();
    let mut inst_spans: Vec<(u32, u64, u64)> = Vec::new();

    // First discover all reachable internal functions in deterministic BFS order so every
    // `Call { target }` can be mapped directly to its canonical `dfs_func_idx`.
    func_to_idx.insert(root_rip, 0);
    func_order.push(root_rip);
    let mut f_cursor = 0usize;
    while f_cursor < func_order.len() {
        let f_rip = func_order[f_cursor];
        let f_idx = f_cursor as u32;
        f_cursor += 1;

        let mut bb_visited: HashSet<u64> = HashSet::new();
        let mut bb_queue: VecDeque<u64> = VecDeque::new();
        bb_visited.insert(f_rip);
        bb_queue.push_back(f_rip);

        while let Some(mut rip) = bb_queue.pop_front() {
            bb_rips.push((f_idx, rip));
            loop {
                if rip < code_start {
                    break;
                }
                let off = (rip - code_start) as usize;
                if off >= pe.code.len() {
                    break;
                }
                let Ok((inst, inst_len)) =
                    super::explorer::decode_at_rip(pe.code_base, &pe.code, rip)
                else {
                    break;
                };
                let next_rip = rip + (inst_len as u64);
                match inst {
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => break,
                    X86Inst::Hlt => {
                        if bb_visited.insert(next_rip) {
                            bb_queue.push_back(next_rip);
                        }
                        break;
                    }
                    X86Inst::Jmp { target } => {
                        if is_dead_panic_symbol(symbols, target) {
                            // Dead panic tail-call: never traversed.
                        } else if boundary_rips.contains(&target) {
                            hit_boundaries.insert(target);
                        } else if bb_visited.insert(target) {
                            bb_queue.push_back(target);
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if bb_visited.insert(target) {
                            bb_queue.push_back(target);
                        }
                        rip = next_rip;
                    }
                    X86Inst::Call { target } => {
                        call_ret_rips.push((f_idx, next_rip));
                        if is_dead_panic_symbol(symbols, target) {
                            // Dead panic stub: never traversed.
                        } else if boundary_rips.contains(&target) {
                            hit_boundaries.insert(target);
                        } else if !func_to_idx.contains_key(&target) {
                            let idx = func_order.len() as u32;
                            func_to_idx.insert(target, idx);
                            func_order.push(target);
                        }
                        rip = next_rip;
                    }
                    _ => {
                        rip = next_rip;
                    }
                }
            }
        }
    }

    // Second pass: emit normalized instruction bytes and referenced-only `.rdata` hashes in the
    // exact same deterministic order.
    kb.push_u32(func_order.len() as u32);
    for (f_cursor, &f_rip) in func_order.iter().enumerate() {
        let f_idx = f_cursor as u32;
        let mut bb_visited: HashSet<u64> = HashSet::new();
        let mut bb_queue: VecDeque<u64> = VecDeque::new();
        let mut min_rip = f_rip;
        let mut max_rip = f_rip;
        bb_visited.insert(f_rip);
        bb_queue.push_back(f_rip);

        while let Some(mut rip) = bb_queue.pop_front() {
            kb.push_u8(0xb0); // block marker
            kb.push_u64(rip.wrapping_sub(f_rip));
            loop {
                if rip < code_start {
                    break;
                }
                let off = (rip - code_start) as usize;
                if off >= pe.code.len() {
                    break;
                }
                let Ok((inst, inst_len)) =
                    super::explorer::decode_at_rip(pe.code_base, &pe.code, rip)
                else {
                    break;
                };
                let next_rip = rip + (inst_len as u64);
                let raw = &pe.code[off..off + inst_len];
                if rip < min_rip {
                    min_rip = rip;
                }
                if next_rip > max_rip {
                    max_rip = next_rip;
                }
                inst_spans.push((f_idx, rip, next_rip));

                match inst {
                    X86Inst::Call { target } if inst_len == 5 && raw[0] == 0xe8 => {
                        kb.push_u8(0xc0); // normalized call rel32
                        if is_dead_panic_symbol(symbols, target) {
                            kb.push_u8(1);
                        } else if boundary_rips.contains(&target) {
                            kb.push_u8(2);
                            if let Some(c) = table.lookup_by_rip(target) {
                                let mut w = Writer::new();
                                w_module_id(&mut w, c.id);
                                kb.push_bytes(&w.into_vec());
                            } else {
                                kb.push_u64(target);
                            }
                        } else if let Some(&callee_f_idx) = func_to_idx.get(&target) {
                            kb.push_u8(3);
                            kb.push_u32(callee_f_idx);
                        } else {
                            kb.push_u8(4);
                            kb.push_u64(target);
                        }
                        rip = next_rip;
                    }
                    X86Inst::Jmp { target } => {
                        kb.push_u8(0xd0);
                        if is_dead_panic_symbol(symbols, target) {
                            kb.push_u8(1);
                        } else if boundary_rips.contains(&target) {
                            kb.push_u8(2);
                            if let Some(c) = table.lookup_by_rip(target) {
                                let mut w = Writer::new();
                                w_module_id(&mut w, c.id);
                                kb.push_bytes(&w.into_vec());
                            } else {
                                kb.push_u64(target);
                            }
                        } else {
                            kb.push_u8(3);
                            kb.push_u8(raw[0]);
                            kb.push_u64(target.wrapping_sub(f_rip));
                            if bb_visited.insert(target) {
                                bb_queue.push_back(target);
                            }
                        }
                        break;
                    }
                    X86Inst::Jcc { cc, target } => {
                        kb.push_u8(0xd1);
                        kb.push_u8(cc);
                        kb.push_u64(target.wrapping_sub(f_rip));
                        if bb_visited.insert(target) {
                            bb_queue.push_back(target);
                        }
                        rip = next_rip;
                    }
                    _ => {
                        if let Some((disp, disp_pos, read_len)) = find_rip_rel_disp(&inst, raw) {
                            let target = next_rip.wrapping_add(disp as u64);
                            kb.push_u8(0xe0); // normalized rip-rel instruction
                            kb.push_bytes(&raw[..disp_pos]);
                            kb.push_bytes(&raw[disp_pos + 4..]);
                            if target >= rdata_start && target < rdata_end {
                                let r_idx = *rdata_ref_idx.entry(target).or_insert_with(|| {
                                    let idx = rdata_refs.len() as u32;
                                    rdata_refs.push(target);
                                    idx
                                });
                                kb.push_u8(1); // rdata ref
                                kb.push_u32(r_idx);
                                hash_rdata_ref(kb, pe, sym_idx, target, read_len);
                            } else if target == isr_entry_rip {
                                kb.push_u8(2); // ISR entry
                            } else if boundary_rips.contains(&target) {
                                kb.push_u8(3); // boundary code ptr
                                if let Some(c) = table.lookup_by_rip(target) {
                                    let mut w = Writer::new();
                                    w_module_id(&mut w, c.id);
                                    kb.push_bytes(&w.into_vec());
                                } else {
                                    kb.push_u64(target);
                                }
                            } else if target >= code_start && target < code_end {
                                let d_idx = *data_ref_idx.entry(target).or_insert_with(|| {
                                    let idx = data_refs.len() as u32;
                                    data_refs.push(target);
                                    idx
                                });
                                kb.push_u8(4);
                                kb.push_u32(d_idx);
                                if let Some(&fi) = func_to_idx.get(&target) {
                                    kb.push_u8(1);
                                    kb.push_u32(fi);
                                    kb.push_u64(0);
                                } else {
                                    kb.push_u8(2);
                                    kb.push_u64(target.wrapping_sub(code_start));
                                }
                            } else if let Some((sym_name, sym_off)) =
                                sym_idx.nearest_data_sym(target)
                            {
                                data_ref_idx.entry(target).or_insert_with(|| {
                                    let idx = data_refs.len() as u32;
                                    data_refs.push(target);
                                    idx
                                });
                                kb.push_u8(5); // global data symbol + offset
                                kb.push_bytes(sym_name.as_bytes());
                                kb.push_u64(sym_off);
                            } else {
                                data_ref_idx.entry(target).or_insert_with(|| {
                                    let idx = data_refs.len() as u32;
                                    data_refs.push(target);
                                    idx
                                });
                                kb.push_u8(6); // unknown absolute target
                                kb.push_u64(target);
                            }
                        } else {
                            kb.push_u8(0x00); // raw instruction bytes
                            kb.push_bytes(raw);
                        }
                        if matches!(inst, X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2) {
                            break;
                        }
                        if matches!(inst, X86Inst::Hlt) {
                            if bb_visited.insert(next_rip) {
                                bb_queue.push_back(next_rip);
                            }
                            break;
                        }
                        rip = next_rip;
                    }
                }
            }
        }
        func_entries.push((f_rip, min_rip, max_rip));
    }

    // Reachable boundary contracts sorted deterministically by `BoundaryModuleId`.
    let mut boundaries: Vec<(BoundaryModuleId, u64)> = hit_boundaries
        .into_iter()
        .filter_map(|rip| table.lookup_by_rip(rip).map(|c| (c.id, rip)))
        .collect();
    boundaries.sort_by_key(|&(id, rip)| {
        let mut w = Writer::new();
        w_module_id(&mut w, id);
        (w.into_vec(), rip)
    });

    // Hash reachable boundary contract specs canonically (by `BoundaryModuleId`, not raw RIP).
    kb.push_u32(boundaries.len() as u32);
    for &(id, b_rip) in &boundaries {
        let mut id_w = Writer::new();
        w_module_id(&mut id_w, id);
        kb.push_bytes(&id_w.into_vec());
        if let Some(c) = table.lookup_by_rip(b_rip) {
            let b_bytes = canonicalize_declared_fn_spec_bytes(
                &c.spec,
                pe,
                sym_idx,
                table,
                isr_entry_rip,
                table.placement.mmio_notify_base,
                table.placement.mmio_isr_base,
                table.placement.content_base,
                uws_ct_explorer_default_sentinel(),
            );
            kb.push_bytes(&b_bytes);
            kb.push_u32(c.alt_specs.len() as u32);
            for alt in &c.alt_specs {
                let alt_bytes = canonicalize_declared_fn_spec_bytes(
                    alt,
                    pe,
                    sym_idx,
                    table,
                    isr_entry_rip,
                    table.placement.mmio_notify_base,
                    table.placement.mmio_isr_base,
                    table.placement.content_base,
                    uws_ct_explorer_default_sentinel(),
                );
                kb.push_bytes(&alt_bytes);
            }
        } else {
            kb.push_u32(0);
        }
    }

    // M3 ReleasePointSpecs inside reachable decoded instructions, keyed relative to their function.
    let mut local_rps: Vec<(u16, ReleaseId, u32, u64, ReleaseWhat)> = Vec::new();
    if let Some(rps) = rps {
        for (i, rp) in rps.iter().enumerate() {
            if let Some(&(f_idx, _, _)) = inst_spans
                .iter()
                .find(|&&(_, s, e)| rp.rip >= s && rp.rip < e)
            {
                let f_entry = func_entries[f_idx as usize].0;
                local_rps.push((
                    i as u16,
                    rp.id,
                    f_idx,
                    rp.rip.wrapping_sub(f_entry),
                    rp.what,
                ));
            }
        }
        local_rps.sort_by_key(|&(old_idx, id, f_idx, off, _)| {
            (f_idx, off, release_id_to_u8(id), old_idx)
        });
        kb.push_u32(local_rps.len() as u32);
        for &(_, id, f_idx, off, what) in &local_rps {
            let mut w = Writer::new();
            w.u8(release_id_to_u8(id));
            w.u32(f_idx);
            w.u64(off);
            w_release_what(&mut w, what);
            kb.push_bytes(&w.into_vec());
        }
    }

    RelocManifest {
        root_rip,
        isr_entry_rip,
        sentinel_rip: uws_ct_explorer_default_sentinel(),
        stack_top: table.stack_top,
        nic_base: table.placement.nic_base,
        content_base: table.placement.content_base,
        mmio_notify_base: table.placement.mmio_notify_base,
        mmio_isr_base: table.placement.mmio_isr_base,
        func_entries,
        bb_rips,
        call_ret_rips,
        rdata_refs,
        data_refs,
        rdata_regions: Vec::new(),
        global_regions: Vec::new(),
        boundaries,
        local_rps,
    }
}

#[inline]
fn uws_ct_explorer_default_sentinel() -> u64 {
    crate::contracts::DEFAULT_STEADY_STATE_SENTINEL_RIP
}

// ============================================================================
// Canonical Spec / Layout Encoding
// ============================================================================

struct AddrCanon<'a> {
    root_rip: u64,
    isr_entry_rip: u64,
    sentinel_rip: u64,
    stack_top: u64,
    nic_base: u64,
    content_base: u64,
    mmio_notify_base: u64,
    mmio_isr_base: u64,
    sym_idx: &'a SymbolIndex<'a>,
    table: &'a BoundaryContractTable,
    rdata_node_tags: HashMap<u16, (u8 /* 0=base, 1=len, 2=sec_base */, u32 /* idx */)>,
    global_node_tags: HashMap<u16, u32>,
    rdata_bases_m1: Vec<(u64, u32)>,
    rdata_ends: Vec<(u64, u32)>,
    rdata_ends_m1: Vec<(u64, u32)>,
    global_bases_m1: Vec<(u64, u32)>,
    global_ends: Vec<(u64, u32)>,
    global_ends_m1: Vec<(u64, u32)>,
}

impl<'a> AddrCanon<'a> {
    #[allow(clippy::too_many_arguments)]
    fn from_regions(
        regions: &[uws_x86_ct::symbolic::domain::MemRegionSpec],
        func_nodes: &[SymNode],
        root_rip: u64,
        isr_entry_rip: u64,
        sentinel_rip: u64,
        stack_top: u64,
        nic_base: u64,
        content_base: u64,
        mmio_notify_base: u64,
        mmio_isr_base: u64,
        sym_idx: &'a SymbolIndex<'a>,
        table: &'a BoundaryContractTable,
    ) -> (Self, Vec<(bool, u64, u64)>, Vec<(String, u64, u64, u64)>) {
        let mut rdata_regions: Vec<(bool, u64, u64)> = Vec::new();
        let mut global_regions: Vec<(String, u64, u64, u64)> = Vec::new();
        let mut rdata_node_tags: HashMap<u16, (u8, u32)> = HashMap::new();
        let mut global_node_tags: HashMap<u16, u32> = HashMap::new();
        let mut rdata_bases_m1: Vec<(u64, u32)> = Vec::new();
        let mut rdata_ends: Vec<(u64, u32)> = Vec::new();
        let mut rdata_ends_m1: Vec<(u64, u32)> = Vec::new();
        let mut global_bases_m1: Vec<(u64, u32)> = Vec::new();
        let mut global_ends: Vec<(u64, u32)> = Vec::new();
        let mut global_ends_m1: Vec<(u64, u32)> = Vec::new();

        let node_const = |idx: u16| -> Option<u64> {
            match func_nodes.get(idx as usize) {
                Some(&SymNode::Const(c)) => Some(c),
                _ => None,
            }
        };

        // Track node indices used by non-rdata regions so we never alias-tag a shared node.
        let mut non_rdata_base_nodes: HashSet<u16> = HashSet::new();
        let mut non_rdata_len_nodes: HashSet<u16> = HashSet::new();
        for reg in regions {
            if !matches!(reg.kind, RegionKind::ImageRdata | RegionKind::SecretRo) {
                non_rdata_base_nodes.insert(reg.base_node);
                non_rdata_len_nodes.insert(reg.len_node);
            }
        }

        for reg in regions {
            let (Some(base), Some(len)) = (node_const(reg.base_node), node_const(reg.len_node))
            else {
                continue;
            };
            match reg.kind {
                RegionKind::ImageRdata => {
                    let r_idx = rdata_regions.len() as u32;
                    rdata_regions.push((false, base, len));
                    rdata_bases_m1.push((base.wrapping_sub(1), r_idx));
                    let end = base.wrapping_add(len);
                    rdata_ends.push((end, r_idx));
                    rdata_ends_m1.push((end.wrapping_sub(1), r_idx));
                    if !non_rdata_base_nodes.contains(&reg.base_node) {
                        rdata_node_tags.insert(reg.base_node, (0, r_idx));
                    }
                    if !non_rdata_len_nodes.contains(&reg.len_node) {
                        rdata_node_tags.insert(reg.len_node, (1, r_idx));
                    }
                }
                RegionKind::SecretRo => {
                    let r_idx = rdata_regions.len() as u32;
                    rdata_regions.push((true, base, len));
                    rdata_bases_m1.push((base.wrapping_sub(1), r_idx));
                    let end = base.wrapping_add(len);
                    rdata_ends.push((end, r_idx));
                    rdata_ends_m1.push((end.wrapping_sub(1), r_idx));
                    if !non_rdata_base_nodes.contains(&reg.base_node) {
                        rdata_node_tags.insert(reg.base_node, (2, r_idx));
                    }
                }
                _ => {
                    let is_stack = stack_top >= STEADY_STATE_STACK_BYTES + 128
                        && base >= stack_top - STEADY_STATE_STACK_BYTES - 128
                        && base <= stack_top + 64;
                    let is_nic =
                        base >= nic_base && base < nic_base.saturating_add(NIC_STRUCT_LEN + 64);
                    let is_content = base >= content_base
                        && base < content_base.saturating_add(CONTENT_REF_LEN + 64);
                    let is_mmio_n = base >= mmio_notify_base
                        && base < mmio_notify_base.saturating_add(MMIO_NOTIFY_LEN);
                    let is_mmio_i =
                        base >= mmio_isr_base && base < mmio_isr_base.saturating_add(MMIO_ISR_LEN);
                    if !is_stack
                        && !is_nic
                        && !is_content
                        && !is_mmio_n
                        && !is_mmio_i
                        && let Some((sym_name, sym_off)) = sym_idx.nearest_data_sym(base)
                    {
                        let g_idx = global_regions.len() as u32;
                        global_regions.push((sym_name.to_string(), sym_off, len, base));
                        global_node_tags.insert(reg.base_node, g_idx);
                        global_bases_m1.push((base.wrapping_sub(1), g_idx));
                        let end = base.wrapping_add(len);
                        global_ends.push((end, g_idx));
                        global_ends_m1.push((end.wrapping_sub(1), g_idx));
                    }
                }
            }
        }

        let canon = Self {
            root_rip,
            isr_entry_rip,
            sentinel_rip,
            stack_top,
            nic_base,
            content_base,
            mmio_notify_base,
            mmio_isr_base,
            sym_idx,
            table,
            rdata_node_tags,
            global_node_tags,
            rdata_bases_m1,
            rdata_ends,
            rdata_ends_m1,
            global_bases_m1,
            global_ends,
            global_ends_m1,
        };
        (canon, rdata_regions, global_regions)
    }

    fn write_canon_u64(&self, w: &mut Writer, v: u64) {
        if v == self.root_rip {
            w.u8(1);
        } else if v == self.isr_entry_rip {
            w.u8(2);
        } else if v == self.sentinel_rip {
            w.u8(3);
        } else if v
            >= self
                .stack_top
                .saturating_sub(STEADY_STATE_STACK_BYTES + 128)
            && v <= self.stack_top.saturating_add(64)
            && self.stack_top >= MIN_RELOC_ADDR
        {
            w.u8(4);
            w.u64(self.stack_top.wrapping_sub(v));
        } else if v >= self.nic_base
            && v < self.nic_base.saturating_add(NIC_STRUCT_LEN + 64)
            && self.nic_base >= MIN_RELOC_ADDR
        {
            w.u8(5);
            w.u64(v.wrapping_sub(self.nic_base));
        } else if v >= self.content_base
            && v < self.content_base.saturating_add(CONTENT_REF_LEN + 64)
            && self.content_base >= MIN_RELOC_ADDR
        {
            w.u8(6);
            w.u64(v.wrapping_sub(self.content_base));
        } else if v >= self.mmio_notify_base
            && v < self.mmio_notify_base.saturating_add(MMIO_NOTIFY_LEN)
            && self.mmio_notify_base >= MIN_RELOC_ADDR
        {
            w.u8(7);
            w.u64(v.wrapping_sub(self.mmio_notify_base));
        } else if v >= self.mmio_isr_base
            && v < self.mmio_isr_base.saturating_add(MMIO_ISR_LEN)
            && self.mmio_isr_base >= MIN_RELOC_ADDR
        {
            w.u8(8);
            w.u64(v.wrapping_sub(self.mmio_isr_base));
        } else if let Some(&(_, r_idx)) = self
            .rdata_ends
            .iter()
            .find(|&&(end, _)| end == v && v >= MIN_RELOC_ADDR)
        {
            w.u8(9);
            w.u32(r_idx);
        } else if let Some(&(_, r_idx)) = self
            .rdata_ends_m1
            .iter()
            .find(|&&(end, _)| end == v && v >= MIN_RELOC_ADDR)
        {
            w.u8(12);
            w.u32(r_idx);
        } else if let Some(&(_, r_idx)) = self
            .rdata_bases_m1
            .iter()
            .find(|&&(bm1, _)| bm1 == v && v >= MIN_RELOC_ADDR)
        {
            w.u8(13);
            w.u32(r_idx);
        } else if let Some(&(_, g_idx)) = self
            .global_bases_m1
            .iter()
            .find(|&&(bm1, _)| bm1 == v && v >= MIN_RELOC_ADDR)
        {
            w.u8(14);
            w.u32(g_idx);
        } else if let Some(&(_, g_idx)) = self
            .global_ends
            .iter()
            .find(|&&(end, _)| end == v && v >= MIN_RELOC_ADDR)
        {
            w.u8(15);
            w.u32(g_idx);
        } else if let Some(&(_, g_idx)) = self
            .global_ends_m1
            .iter()
            .find(|&&(end, _)| end == v && v >= MIN_RELOC_ADDR)
        {
            w.u8(16);
            w.u32(g_idx);
        } else if let Some(c) = self.table.lookup_by_rip(v) {
            w.u8(10);
            w_module_id(w, c.id);
        } else if v >= MIN_RELOC_ADDR
            && let Some((sym_name, sym_off)) = self.sym_idx.nearest_data_sym(v)
        {
            w.u8(11);
            w.str(sym_name);
            w.u64(sym_off);
        } else {
            w.u8(0);
            w.u64(v);
        }
    }

    fn write_canon_node(&self, w: &mut Writer, idx: u16, n: &SymNode) {
        if let Some(&(tag, r_idx)) = self.rdata_node_tags.get(&idx) {
            w.u8(200 + tag);
            w.u32(r_idx);
            return;
        }
        if let Some(&g_idx) = self.global_node_tags.get(&idx) {
            w.u8(204);
            w.u32(g_idx);
            return;
        }
        if let SymNode::Const(c) = *n {
            w.u8(205);
            self.write_canon_u64(w, c);
            return;
        }
        w_sym_node(w, n);
    }

    fn write_canon_byte_run(&self, w: &mut Writer, bytes: &[AbsByte]) {
        let mut i = 0;
        while i < bytes.len() {
            if i + 8 <= bytes.len()
                && bytes[i..i + 8]
                    .iter()
                    .all(|b| matches!(b, AbsByte::Const(_)))
            {
                let mut raw = [0u8; 8];
                for (k, b) in bytes[i..i + 8].iter().enumerate() {
                    if let AbsByte::Const(v) = *b {
                        raw[k] = v;
                    }
                }
                let val = u64::from_le_bytes(raw);
                if self.is_reloc_addr(val) {
                    w.u8(0xfe);
                    self.write_canon_u64(w, val);
                    i += 8;
                    continue;
                }
            }
            w.u8(0xfd);
            w_abs_byte(w, bytes[i]);
            i += 1;
        }
    }

    fn is_reloc_addr(&self, v: u64) -> bool {
        if v == self.root_rip || v == self.isr_entry_rip || v == self.sentinel_rip {
            return true;
        }
        if v < MIN_RELOC_ADDR {
            return false;
        }
        (v >= self
            .stack_top
            .saturating_sub(STEADY_STATE_STACK_BYTES + 128)
            && v <= self.stack_top.saturating_add(64))
            || (v >= self.nic_base && v < self.nic_base.saturating_add(NIC_STRUCT_LEN + 64))
            || (v >= self.content_base
                && v < self.content_base.saturating_add(CONTENT_REF_LEN + 64))
            || (v >= self.mmio_notify_base
                && v < self.mmio_notify_base.saturating_add(MMIO_NOTIFY_LEN))
            || (v >= self.mmio_isr_base && v < self.mmio_isr_base.saturating_add(MMIO_ISR_LEN))
            || self.rdata_ends.iter().any(|&(end, _)| end == v)
            || self.rdata_ends_m1.iter().any(|&(end, _)| end == v)
            || self.rdata_bases_m1.iter().any(|&(bm1, _)| bm1 == v)
            || self.global_bases_m1.iter().any(|&(bm1, _)| bm1 == v)
            || self.global_ends.iter().any(|&(end, _)| end == v)
            || self.global_ends_m1.iter().any(|&(end, _)| end == v)
            || self.table.lookup_by_rip(v).is_some()
            || self.sym_idx.nearest_data_sym(v).is_some()
    }

    fn write_canon_core_state(&self, w: &mut Writer, core: &SymCoreState) {
        self.write_canon_byte_run(w, &core.regs);
        w_sym_flags(w, core.flags);
        if core.rip >= self.root_rip && core.rip < self.root_rip.saturating_add(0x10_0000) {
            w.u8(206);
            w.u64(core.rip.wrapping_sub(self.root_rip));
        } else {
            self.write_canon_u64(w, core.rip);
        }
    }

    fn write_canon_overrides(&self, w: &mut Writer, ovs: &[TrackedMemByte]) {
        // Canonicalize 8-byte aligned LE `AbsByte::Const` pointer runs per `(region_idx, off)`.
        w.u32(ovs.len() as u32);
        let mut by_key: HashMap<(u8, u32), u8> = HashMap::new();
        for o in ovs {
            if let AbsByte::Const(b) = o.val {
                by_key.insert((o.region_idx, o.off), b);
            }
        }
        let mut skip: HashSet<usize> = HashSet::new();
        let mut idx_by_key: HashMap<(u8, u32), usize> = HashMap::new();
        for (i, o) in ovs.iter().enumerate() {
            idx_by_key.insert((o.region_idx, o.off), i);
        }
        for (i, o) in ovs.iter().enumerate() {
            if skip.contains(&i) {
                continue;
            }
            if o.off.is_multiple_of(8) && matches!(o.val, AbsByte::Const(_)) {
                let mut raw = [0u8; 8];
                let mut ok = true;
                for k in 0u32..8 {
                    if let Some(&b) = by_key.get(&(o.region_idx, o.off + k)) {
                        raw[k as usize] = b;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    let val = u64::from_le_bytes(raw);
                    if self.is_reloc_addr(val) {
                        w.u8(1);
                        w.u8(o.region_idx);
                        w.u32(o.off);
                        self.write_canon_u64(w, val);
                        for k in 1u32..8 {
                            if let Some(&si) = idx_by_key.get(&(o.region_idx, o.off + k)) {
                                skip.insert(si);
                            }
                        }
                        continue;
                    }
                }
            }
            w.u8(0);
            w_tracked_mem_byte(w, o);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn canonicalize_declared_fn_spec_inner(
    s: &DeclaredFnSpec,
    sym_idx: &SymbolIndex<'_>,
    table: &BoundaryContractTable,
    isr_entry_rip: u64,
    mmio_notify_base: u64,
    mmio_isr_base: u64,
    content_base: u64,
    sentinel_rip: u64,
) -> (Vec<u8>, Vec<(bool, u64, u64)>, Vec<(String, u64, u64, u64)>) {
    let (canon, rdata_regions, global_regions) = AddrCanon::from_regions(
        &s.regions,
        &s.func_nodes,
        s.entry_rip,
        isr_entry_rip,
        sentinel_rip,
        table.stack_top,
        table.placement.nic_base,
        content_base,
        mmio_notify_base,
        mmio_isr_base,
        sym_idx,
        table,
    );
    let mut w = Writer::new();
    w.str(&s.name);
    canon.write_canon_u64(&mut w, s.entry_rip);
    w.opt(&s.expected_irq_rip, |w, &x| canon.write_canon_u64(w, x));
    w.opt(&s.isr_frame_region, |w, &x| w.u8(x));
    w.u32(s.max_stack_bytes);
    w.u16(s.num_func_vars);
    w.u16(s.num_exit_vars);
    w.u16(s.entry_func_node_len);
    w.u16(s.ret_addr_node);
    w.u32(s.func_nodes.len() as u32);
    for (i, n) in s.func_nodes.iter().enumerate() {
        canon.write_canon_node(&mut w, i as u16, n);
    }
    w.vec(&s.preconditions, w_constraint);
    w.vec(&s.precond_steps, w_verified_step);
    w.vec(&s.postconditions, w_constraint);
    w.vec(&s.regions, w_mem_region_spec);
    w.vec(&s.region_invs, w_region_val_inv);
    canon.write_canon_core_state(&mut w, &s.entry_core);
    canon.write_canon_overrides(&mut w, &s.entry_overrides);
    canon.write_canon_core_state(&mut w, &s.exit_core);
    canon.write_canon_overrides(&mut w, &s.exit_overrides);
    w.opt(&s.alt_exit, |w, a| {
        w.vec(&a.postconditions, w_constraint);
        canon.write_canon_core_state(w, &a.exit_core);
        canon.write_canon_overrides(w, &a.exit_overrides);
    });
    w.vec(&s.entry_pub_ranges, w_pub_mem_range);
    w.vec(&s.exit_pub_ranges, w_pub_mem_range);
    w.vec(&s.alt_exit_pub_ranges, w_pub_mem_range);
    w.u64(s.alt_exit_untouched_regions);
    (w.into_vec(), rdata_regions, global_regions)
}

#[allow(clippy::too_many_arguments)]
fn canonicalize_declared_fn_spec_bytes(
    s: &DeclaredFnSpec,
    _pe: &PeSections,
    sym_idx: &SymbolIndex<'_>,
    table: &BoundaryContractTable,
    isr_entry_rip: u64,
    mmio_notify_base: u64,
    mmio_isr_base: u64,
    content_base: u64,
    sentinel_rip: u64,
) -> Vec<u8> {
    canonicalize_declared_fn_spec_inner(
        s,
        sym_idx,
        table,
        isr_entry_rip,
        mmio_notify_base,
        mmio_isr_base,
        content_base,
        sentinel_rip,
    )
    .0
}

fn canonicalize_steady_state_layout_inner(
    l: &OwnedSteadyStateLayout,
    sym_idx: &SymbolIndex<'_>,
    table: &BoundaryContractTable,
) -> (Vec<u8>, Vec<(bool, u64, u64)>, Vec<(String, u64, u64, u64)>) {
    let (canon, rdata_regions, global_regions) = AddrCanon::from_regions(
        &l.regions,
        &l.func_nodes,
        l.run_network_rip,
        l.isr_entry_rip,
        l.sentinel_rip,
        l.stack_top,
        table.placement.nic_base,
        table.placement.content_base,
        table.placement.mmio_notify_base,
        table.placement.mmio_isr_base,
        sym_idx,
        table,
    );
    let mut w = Writer::new();
    canon.write_canon_u64(&mut w, l.run_network_rip);
    canon.write_canon_u64(&mut w, l.stack_top);
    w.u16(l.num_func_vars);
    w.u32(l.func_nodes.len() as u32);
    for (i, n) in l.func_nodes.iter().enumerate() {
        canon.write_canon_node(&mut w, i as u16, n);
    }
    w.vec(&l.preconditions, w_constraint);
    w.vec(&l.regions, w_mem_region_spec);
    w.vec(&l.region_invs, w_region_val_inv);
    canon.write_canon_core_state(&mut w, &l.entry_core);
    canon.write_canon_overrides(&mut w, &l.entry_overrides);
    (w.into_vec(), rdata_regions, global_regions)
}

// ============================================================================
// Public Cache Key + Manifest Builders
// ============================================================================

/// Build a content-scoped, relocatable SHA-256 cache key and relocation manifest for a
/// compositional declared-contract unit (`M2_UNIT` or `M3_UNIT`).
#[allow(clippy::too_many_arguments)]
pub fn build_spec_cache_key_and_manifest(
    mode_tag: &[u8],
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    isr_entry_rip: u64,
    spec: &DeclaredFnSpec,
    rps: Option<&[ReleasePointSpec]>,
) -> ([u8; 32], RelocManifest) {
    let boundary_rips: HashSet<u64> = table.contracts.iter().map(|c| c.entry_rip).collect();
    let sym_idx = SymbolIndex::new(pe, symbols);
    let mut kb = CacheKeyBuilder::new(mode_tag);
    let mut manifest = collect_reachable_reloc_and_hash(
        &mut kb,
        pe,
        symbols,
        &sym_idx,
        table,
        isr_entry_rip,
        spec.entry_rip,
        &boundary_rips,
        rps,
    );
    let (spec_bytes, rdata_regions, global_regions) = canonicalize_declared_fn_spec_inner(
        spec,
        &sym_idx,
        table,
        isr_entry_rip,
        table.placement.mmio_notify_base,
        table.placement.mmio_isr_base,
        table.placement.content_base,
        uws_ct_explorer_default_sentinel(),
    );
    manifest.rdata_regions = rdata_regions;
    manifest.global_regions = global_regions;
    kb.push_bytes(&spec_bytes);
    (kb.finish(), manifest)
}

/// Build a content-scoped, relocatable SHA-256 cache key and relocation manifest for a
/// compositional steady-state root unit (`M2_ROOT` or `M3_ROOT`).
#[allow(clippy::too_many_arguments)]
pub fn build_layout_cache_key_and_manifest(
    mode_tag: &[u8],
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    isr_entry_rip: u64,
    layout: &OwnedSteadyStateLayout,
    rps: Option<&[ReleasePointSpec]>,
) -> ([u8; 32], RelocManifest) {
    let boundary_rips: HashSet<u64> = table.contracts.iter().map(|c| c.entry_rip).collect();
    let sym_idx = SymbolIndex::new(pe, symbols);
    let mut kb = CacheKeyBuilder::new(mode_tag);
    let mut manifest = collect_reachable_reloc_and_hash(
        &mut kb,
        pe,
        symbols,
        &sym_idx,
        table,
        isr_entry_rip,
        layout.run_network_rip,
        &boundary_rips,
        rps,
    );
    manifest.sentinel_rip = layout.sentinel_rip;
    let (layout_bytes, rdata_regions, global_regions) =
        canonicalize_steady_state_layout_inner(layout, &sym_idx, table);
    manifest.rdata_regions = rdata_regions;
    manifest.global_regions = global_regions;
    kb.push_bytes(&layout_bytes);
    (kb.finish(), manifest)
}

/// Build a content-scoped, relocatable SHA-256 cache key for a compositional unit.
///
/// When `spec_bytes` decodes as a `DeclaredFnSpec` (the format produced by
/// `encode_declared_fn_spec`), this delegates to `build_spec_cache_key_and_manifest` so keys
/// match identically across callers.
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
    if let Ok(spec) = decode_declared_fn_spec(spec_bytes) {
        return build_spec_cache_key_and_manifest(
            mode_tag,
            pe,
            symbols,
            table,
            isr_entry_rip,
            &spec,
            rps,
        )
        .0;
    }
    let boundary_rips: HashSet<u64> = table.contracts.iter().map(|c| c.entry_rip).collect();
    let sym_idx = SymbolIndex::new(pe, symbols);
    let mut kb = CacheKeyBuilder::new(mode_tag);
    collect_reachable_reloc_and_hash(
        &mut kb,
        pe,
        symbols,
        &sym_idx,
        table,
        isr_entry_rip,
        root_rip,
        &boundary_rips,
        rps,
    );
    kb.push_bytes(spec_bytes);
    kb.finish()
}

// ============================================================================
// Certificate Rebasing (Fail-Closed)
// ============================================================================

struct Rebaser {
    addr_map: HashMap<u64, u64>,
    func_deltas: Vec<(
        u64,  /*old_entry*/
        u64,  /*old_min*/
        u64,  /*old_max*/
        i128, /*delta*/
    )>,
    span_deltas: Vec<(
        u64,  /*old_start*/
        u64,  /*old_end_incl*/
        i128, /*delta*/
    )>,
    /// Piecewise `.rdata` constant-table spans built from `(old.rdata_refs, new.rdata_refs)` so
    /// interior table addresses (e.g. SHA-256 `K[1..63]`, P-256 `G_PRECOMP_MONT` entries) shift
    /// cleanly alongside their anchored table base.
    rdata_spans: Vec<(
        u64,  /*old_start*/
        u64,  /*old_end_incl*/
        i128, /*delta*/
    )>,
    /// Conservative fallback spans strictly below relocated globals (`[base - 0x40000, base)`),
    /// matching `prove_disjoint` derived constants like `TLS_SIMD_CAPS - stack_len` without
    /// ever shadowing `stack_top` or exact `addr_map`/`span_deltas` entries.
    global_pre_deltas: Vec<(
        u64,  /*old_lo*/
        u64,  /*old_hi_excl*/
        i128, /*delta*/
    )>,
    rdata_region_map: HashMap<(bool, u64, u64), (u64, u64)>,
    boundary_map: HashMap<BoundaryModuleId, u64>,
    rp_idx_map: HashMap<u16, u16>,
    old_isr: u64,
    new_isr: u64,
    old_root: u64,
    new_root: u64,
}

impl Rebaser {
    fn insert_exact(addr_map: &mut HashMap<u64, u64>, old: u64, new: u64) -> Result<(), String> {
        if let Some(&prev) = addr_map.get(&old)
            && prev != new
        {
            return Err(format!(
                "cert_cache rebase conflict: old {old:#x} maps to both {prev:#x} and {new:#x}"
            ));
        }
        addr_map.insert(old, new);
        Ok(())
    }

    fn build(old: &RelocManifest, new: &RelocManifest) -> Result<Self, String> {
        if old.func_entries.len() != new.func_entries.len()
            || old.bb_rips.len() != new.bb_rips.len()
            || old.call_ret_rips.len() != new.call_ret_rips.len()
            || old.rdata_refs.len() != new.rdata_refs.len()
            || old.data_refs.len() != new.data_refs.len()
            || old.rdata_regions.len() != new.rdata_regions.len()
            || old.global_regions.len() != new.global_regions.len()
            || old.boundaries.len() != new.boundaries.len()
            || old.local_rps.len() != new.local_rps.len()
        {
            return Err("cert_cache rebase: manifest cardinality mismatch".to_string());
        }

        let mut addr_map: HashMap<u64, u64> = HashMap::new();
        Self::insert_exact(&mut addr_map, old.root_rip, new.root_rip)?;
        Self::insert_exact(&mut addr_map, old.isr_entry_rip, new.isr_entry_rip)?;
        Self::insert_exact(&mut addr_map, old.sentinel_rip, new.sentinel_rip)?;

        let mut func_deltas = Vec::with_capacity(old.func_entries.len());
        for (&(oe, omn, omx), &(ne, nmn, nmx)) in
            old.func_entries.iter().zip(new.func_entries.iter())
        {
            if omn.wrapping_sub(oe) != nmn.wrapping_sub(ne)
                || omx.wrapping_sub(oe) != nmx.wrapping_sub(ne)
            {
                return Err("cert_cache rebase: function span mismatch".to_string());
            }
            let delta = (ne as i128) - (oe as i128);
            Self::insert_exact(&mut addr_map, oe, ne)?;
            func_deltas.push((oe, omn, omx, delta));
        }

        for (&(ofi, orip), &(nfi, nrip)) in old.bb_rips.iter().zip(new.bb_rips.iter()) {
            let oe = old.func_entries[ofi as usize].0;
            let ne = new.func_entries[nfi as usize].0;
            if ofi != nfi || orip.wrapping_sub(oe) != nrip.wrapping_sub(ne) {
                return Err("cert_cache rebase: basic block RIP mismatch".to_string());
            }
            Self::insert_exact(&mut addr_map, orip, nrip)?;
        }

        for (&(ofi, orip), &(nfi, nrip)) in old.call_ret_rips.iter().zip(new.call_ret_rips.iter()) {
            let oe = old.func_entries[ofi as usize].0;
            let ne = new.func_entries[nfi as usize].0;
            if ofi != nfi || orip.wrapping_sub(oe) != nrip.wrapping_sub(ne) {
                return Err("cert_cache rebase: call return RIP mismatch".to_string());
            }
            Self::insert_exact(&mut addr_map, orip, nrip)?;
        }

        for (&oa, &na) in old.rdata_refs.iter().zip(new.rdata_refs.iter()) {
            Self::insert_exact(&mut addr_map, oa, na)?;
        }
        for (&oa, &na) in old.data_refs.iter().zip(new.data_refs.iter()) {
            Self::insert_exact(&mut addr_map, oa, na)?;
        }

        let mut rdata_region_map = HashMap::new();
        let mut rdata_bounds: Option<(u64, u64)> = None;
        for (&(os, ob, ol), &(ns, nb, nl)) in old.rdata_regions.iter().zip(new.rdata_regions.iter())
        {
            if os != ns || (os && ol != nl) {
                return Err("cert_cache rebase: rdata/SecretRo region layout mismatch".to_string());
            }
            rdata_region_map.insert((os, ob, ol), (nb, nl));
            if !os && ob >= MIN_RELOC_ADDR && ol > 0 {
                let end = ob.saturating_add(ol);
                rdata_bounds = Some(match rdata_bounds {
                    None => (ob, end),
                    Some((lo, hi)) => (lo.min(ob), hi.max(end)),
                });
            }
            if ob >= MIN_RELOC_ADDR {
                Self::insert_exact(&mut addr_map, ob, nb)?;
                Self::insert_exact(&mut addr_map, ob.wrapping_sub(1), nb.wrapping_sub(1))?;
                let oe = ob.wrapping_add(ol);
                let ne = nb.wrapping_add(nl);
                if oe >= MIN_RELOC_ADDR {
                    Self::insert_exact(&mut addr_map, oe, ne)?;
                    Self::insert_exact(&mut addr_map, oe.wrapping_sub(1), ne.wrapping_sub(1))?;
                }
            }
        }

        // Build piecewise `.rdata` spans covering interior table addresses (e.g. SHA-256 `K[1..63]`,
        // P-256 `G_PRECOMP_MONT + off`) from anchored `(old.rdata_refs, new.rdata_refs)` pairs.
        let mut rdata_spans: Vec<(u64, u64, i128)> = Vec::new();
        if let Some((rb_lo, rb_hi)) = rdata_bounds {
            let mut anchors: Vec<(u64, i128)> = old
                .rdata_refs
                .iter()
                .zip(new.rdata_refs.iter())
                .filter(|&(&oa, _)| oa >= rb_lo && oa < rb_hi)
                .map(|(&oa, &na)| (oa, (na as i128) - (oa as i128)))
                .collect();
            anchors.sort_by_key(|&(oa, _)| oa);
            anchors.dedup();
            let mut idx = 0usize;
            while idx < anchors.len() {
                let (first_oa, delta) = anchors[idx];
                let mut end_idx = idx + 1;
                while end_idx < anchors.len() && anchors[end_idx].1 == delta {
                    end_idx += 1;
                }
                if delta != 0 {
                    let prev_barrier = if idx > 0 {
                        anchors[idx - 1].0.saturating_add(1)
                    } else {
                        rb_lo.saturating_add(1)
                    };
                    let span_lo = first_oa.saturating_sub(0x100).max(prev_barrier);
                    let span_hi = if end_idx < anchors.len() {
                        anchors[end_idx].0.saturating_sub(1)
                    } else {
                        rb_hi.saturating_sub(1)
                    };
                    if span_lo <= span_hi {
                        rdata_spans.push((span_lo, span_hi, delta));
                    }
                }
                idx = end_idx;
            }
        }

        let mut span_deltas: Vec<(u64, u64, i128)> = Vec::new();
        if old.stack_top >= MIN_RELOC_ADDR {
            let s_lo = old.stack_top.saturating_sub(STEADY_STATE_STACK_BYTES + 128);
            let s_hi = old.stack_top.saturating_add(64);
            let delta = (new.stack_top as i128) - (old.stack_top as i128);
            span_deltas.push((s_lo, s_hi, delta));
        }
        if old.nic_base >= MIN_RELOC_ADDR {
            span_deltas.push((
                old.nic_base,
                old.nic_base.saturating_add(NIC_STRUCT_LEN + 64),
                (new.nic_base as i128) - (old.nic_base as i128),
            ));
        }
        if old.content_base >= MIN_RELOC_ADDR {
            span_deltas.push((
                old.content_base,
                old.content_base.saturating_add(CONTENT_REF_LEN + 64),
                (new.content_base as i128) - (old.content_base as i128),
            ));
        }
        if old.mmio_notify_base >= MIN_RELOC_ADDR {
            span_deltas.push((
                old.mmio_notify_base,
                old.mmio_notify_base.saturating_add(MMIO_NOTIFY_LEN),
                (new.mmio_notify_base as i128) - (old.mmio_notify_base as i128),
            ));
        }
        if old.mmio_isr_base >= MIN_RELOC_ADDR {
            span_deltas.push((
                old.mmio_isr_base,
                old.mmio_isr_base.saturating_add(MMIO_ISR_LEN),
                (new.mmio_isr_base as i128) - (old.mmio_isr_base as i128),
            ));
        }

        let mut global_pre_deltas: Vec<(u64, u64, i128)> = Vec::new();
        let stack_guard_hi = old.stack_top.saturating_add(65);
        for ((osym, ooff, olen, obase), (nsym, noff, nlen, nbase)) in
            old.global_regions.iter().zip(new.global_regions.iter())
        {
            if osym != nsym || ooff != noff || olen != nlen {
                return Err("cert_cache rebase: global region mismatch".to_string());
            }
            if *obase >= MIN_RELOC_ADDR {
                Self::insert_exact(&mut addr_map, *obase, *nbase)?;
                let delta = (*nbase as i128) - (*obase as i128);
                span_deltas.push((obase.saturating_sub(1), obase.saturating_add(*olen), delta));
                if *obase > stack_guard_hi {
                    let pre_lo = obase
                        .saturating_sub(STEADY_STATE_STACK_BYTES + 128)
                        .max(stack_guard_hi);
                    if pre_lo < *obase {
                        global_pre_deltas.push((pre_lo, *obase, delta));
                    }
                }
            }
        }

        let mut boundary_map = HashMap::new();
        for (&(oid, orip), &(nid, nrip)) in old.boundaries.iter().zip(new.boundaries.iter()) {
            if oid != nid {
                return Err("cert_cache rebase: boundary ID mismatch".to_string());
            }
            boundary_map.insert(oid, nrip);
            Self::insert_exact(&mut addr_map, orip, nrip)?;
        }

        let mut rp_idx_map = HashMap::new();
        for (&(oi, oid, ofi, ooff, owhat), &(ni, nid, nfi, noff, nwhat)) in
            old.local_rps.iter().zip(new.local_rps.iter())
        {
            if oid != nid || ofi != nfi || ooff != noff || owhat != nwhat {
                return Err("cert_cache rebase: local ReleasePointSpec mismatch".to_string());
            }
            rp_idx_map.insert(oi, ni);
        }

        Ok(Self {
            addr_map,
            func_deltas,
            span_deltas,
            rdata_spans,
            global_pre_deltas,
            rdata_region_map,
            boundary_map,
            rp_idx_map,
            old_isr: old.isr_entry_rip,
            new_isr: new.isr_entry_rip,
            old_root: old.root_rip,
            new_root: new.root_rip,
        })
    }

    #[inline]
    fn rebase_u64(&self, v: u64) -> u64 {
        if let Some(&mapped) = self.addr_map.get(&v) {
            return mapped;
        }
        if v < MIN_RELOC_ADDR {
            return v;
        }
        for &(lo, hi, delta) in &self.span_deltas {
            if v >= lo && v <= hi {
                return ((v as i128) + delta) as u64;
            }
        }
        for &(lo, hi, delta) in &self.rdata_spans {
            if v >= lo && v <= hi {
                return ((v as i128) + delta) as u64;
            }
        }
        for &(_, mn, mx, delta) in &self.func_deltas {
            if v >= mn && v <= mx {
                return ((v as i128) + delta) as u64;
            }
        }
        for &(lo, hi, delta) in &self.global_pre_deltas {
            if v >= lo && v < hi {
                return ((v as i128) + delta) as u64;
            }
        }
        v
    }

    fn rebase_code_rip(&self, rip: u64, func_old_entry: u64, func_new_entry: u64) -> u64 {
        if let Some(&mapped) = self.addr_map.get(&rip) {
            return mapped;
        }
        if rip == func_old_entry {
            return func_new_entry;
        }
        let delta = (func_new_entry as i128) - (func_old_entry as i128);
        if rip >= func_old_entry && rip < func_old_entry.saturating_add(0x10_0000) {
            return ((rip as i128) + delta) as u64;
        }
        self.rebase_u64(rip)
    }

    #[inline]
    fn is_pos_reloc_addr(v: u64) -> bool {
        (MIN_RELOC_ADDR..0x0001_0000_0000_0000).contains(&v)
    }

    fn rebase_node(&self, n: &mut SymNode) {
        match n {
            SymNode::Const(c) => {
                let nc = self.rebase_u64(*c);
                if nc != *c {
                    *c = nc;
                } else {
                    let not_c = !*c;
                    if Self::is_pos_reloc_addr(not_c) {
                        let new_pos = self.rebase_u64(not_c);
                        if new_pos != not_c {
                            *c = !new_pos;
                        }
                    }
                }
            }
            SymNode::AddrVal { disp, .. } => {
                if Self::is_pos_reloc_addr(*disp) {
                    *disp = self.rebase_u64(*disp);
                } else {
                    let neg = 0u64.wrapping_sub(*disp);
                    if Self::is_pos_reloc_addr(neg) {
                        let new_pos = self.rebase_u64(neg);
                        if new_pos != neg {
                            *disp = 0u64.wrapping_sub(new_pos);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn rebase_byte_run(&self, bytes: &mut [AbsByte]) {
        let mut i = 0;
        while i + 8 <= bytes.len() {
            if bytes[i..i + 8]
                .iter()
                .all(|b| matches!(b, AbsByte::Const(_)))
            {
                let mut raw = [0u8; 8];
                for (k, b) in bytes[i..i + 8].iter().enumerate() {
                    if let AbsByte::Const(v) = *b {
                        raw[k] = v;
                    }
                }
                let old_v = u64::from_le_bytes(raw);
                let new_v = self.rebase_u64(old_v);
                if new_v != old_v {
                    let nb = new_v.to_le_bytes();
                    for k in 0..8 {
                        bytes[i + k] = AbsByte::Const(nb[k]);
                    }
                    i += 8;
                    continue;
                }
            }
            i += 1;
        }
    }

    fn rebase_overrides(&self, ovs: &mut [TrackedMemByte]) {
        let mut idx_by_key: HashMap<(u8, u32), usize> = HashMap::new();
        for (i, o) in ovs.iter().enumerate() {
            if matches!(o.val, AbsByte::Const(_)) {
                idx_by_key.insert((o.region_idx, o.off), i);
            }
        }
        let mut done: HashSet<usize> = HashSet::new();
        for i in 0..ovs.len() {
            if done.contains(&i) {
                continue;
            }
            let ridx = ovs[i].region_idx;
            let off = ovs[i].off;
            if !off.is_multiple_of(8) || !matches!(ovs[i].val, AbsByte::Const(_)) {
                continue;
            }
            let mut slot_idxs = [0usize; 8];
            let mut raw = [0u8; 8];
            let mut ok = true;
            for k in 0u32..8 {
                if let Some(&si) = idx_by_key.get(&(ridx, off + k))
                    && let AbsByte::Const(b) = ovs[si].val
                {
                    slot_idxs[k as usize] = si;
                    raw[k as usize] = b;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                let old_v = u64::from_le_bytes(raw);
                let new_v = self.rebase_u64(old_v);
                if new_v != old_v {
                    let nb = new_v.to_le_bytes();
                    for k in 0..8 {
                        ovs[slot_idxs[k]].val = AbsByte::Const(nb[k]);
                        done.insert(slot_idxs[k]);
                    }
                }
            }
        }
    }

    fn rebase_core_state(&self, core: &mut SymCoreState, func_old_entry: u64, func_new_entry: u64) {
        self.rebase_byte_run(&mut core.regs);
        core.rip = self.rebase_code_rip(core.rip, func_old_entry, func_new_entry);
    }

    fn compute_rdata_node_overrides(&self, func: &OwnedFuncCert) -> HashMap<u16, (u64, u64)> {
        let mut non_rdata_base: HashSet<u16> = HashSet::new();
        let mut non_rdata_len: HashSet<u16> = HashSet::new();
        for reg in &func.regions {
            if !matches!(reg.kind, RegionKind::ImageRdata | RegionKind::SecretRo) {
                non_rdata_base.insert(reg.base_node);
                non_rdata_len.insert(reg.len_node);
            }
        }
        let mut overrides = HashMap::new();
        for reg in &func.regions {
            let is_sec = match reg.kind {
                RegionKind::ImageRdata => false,
                RegionKind::SecretRo => true,
                _ => continue,
            };
            let (Some(&SymNode::Const(ob)), Some(&SymNode::Const(ol))) = (
                func.func_nodes.get(reg.base_node as usize),
                func.func_nodes.get(reg.len_node as usize),
            ) else {
                continue;
            };
            if let Some(&(nb, nl)) = self.rdata_region_map.get(&(is_sec, ob, ol)) {
                if !non_rdata_base.contains(&reg.base_node) {
                    overrides.insert(reg.base_node, (ob, nb));
                }
                if !non_rdata_len.contains(&reg.len_node) && !is_sec {
                    overrides.insert(reg.len_node, (ol, nl));
                }
            }
        }
        overrides
    }

    fn eval_const_width_mask(w: Width) -> u64 {
        match w {
            Width::W8 => 0xff,
            Width::W16 => 0xffff,
            Width::W32 => 0xffff_ffff,
            Width::W64 => u64::MAX,
        }
    }

    fn eval_const_arith_node(node: SymNode, lookup: impl Fn(u16) -> Option<u64>) -> Option<u64> {
        match node {
            SymNode::AluVal {
                bin_op,
                w,
                a,
                b,
                cf_in,
            } => {
                let va = lookup(a)? & Self::eval_const_width_mask(w);
                let vb = lookup(b)? & Self::eval_const_width_mask(w);
                let m = Self::eval_const_width_mask(w);
                let cf = match cf_in {
                    AbsFlagPub::Const(c) => u64::from(c),
                    AbsFlagPub::Sym(_) => return None,
                };
                let res = match bin_op {
                    AluOp::Add => va.wrapping_add(vb),
                    AluOp::Adc => va.wrapping_add(vb).wrapping_add(cf),
                    AluOp::Sub => va.wrapping_sub(vb),
                    AluOp::Sbb => va.wrapping_sub(vb).wrapping_sub(cf),
                    AluOp::And => va & vb,
                    AluOp::Or => va | vb,
                    AluOp::Xor => va ^ vb,
                    AluOp::Cmp | AluOp::Test => return None,
                };
                Some(res & m)
            }
            SymNode::UnaryVal { un_op, w, a } => {
                let va = lookup(a)? & Self::eval_const_width_mask(w);
                let m = Self::eval_const_width_mask(w);
                let res = match un_op {
                    UnaryOp::Not => !va,
                    UnaryOp::Neg => 0u64.wrapping_sub(va),
                    UnaryOp::Inc => va.wrapping_add(1),
                    UnaryOp::Dec => va.wrapping_sub(1),
                };
                Some(res & m)
            }
            SymNode::ShiftVal { sh_op, w, a, cnt } => {
                let va = lookup(a)? & Self::eval_const_width_mask(w);
                let vc = lookup(cnt)? & if matches!(w, Width::W64) { 63 } else { 31 };
                let m = Self::eval_const_width_mask(w);
                let res = match sh_op {
                    ShiftOp::Shl => va.wrapping_shl(vc as u32),
                    ShiftOp::Shr => va.wrapping_shr(vc as u32),
                    _ => return None,
                };
                Some(res & m)
            }
            SymNode::AddrVal {
                base,
                index,
                scale,
                disp,
                mask,
            } => {
                let b = match base {
                    Some(bi) => lookup(bi)?,
                    None => 0,
                };
                let idx = match index {
                    Some(ii) => lookup(ii)?,
                    None => 0,
                };
                Some(
                    b.wrapping_add(idx.wrapping_mul(scale as u64))
                        .wrapping_add(disp)
                        & mask,
                )
            }
            _ => None,
        }
    }

    /// Propagate rebased `SymNode::Const` values through `ProofRule::EvalConst` equality steps
    /// (for derived constants like `rdata_end - callee_stack_len` computed by `prove_disjoint`).
    /// Always guarded by `old_eval == old_const` and followed by fail-closed Verus re-verification.
    fn propagate_eval_const_steps(
        old_nodes: &[SymNode],
        new_nodes: &mut [SymNode],
        steps: &[VerifiedStep],
        protected_nodes: &HashSet<u16>,
    ) {
        let mut changed: HashSet<u16> = HashSet::new();
        for (i, (on, nn)) in old_nodes.iter().zip(new_nodes.iter()).enumerate() {
            if on != nn {
                changed.insert(i as u16);
            }
        }
        if changed.is_empty() || steps.is_empty() {
            return;
        }

        let resolve_eq_const = |nodes: &[SymNode],
                                steps: &[VerifiedStep],
                                eq_opt: Option<u16>,
                                target: u16|
         -> Option<u64> {
            if let Some(&SymNode::Const(c)) = nodes.get(target as usize) {
                return Some(c);
            }
            let si = eq_opt?;
            if let Some(st) = steps.get(si as usize)
                && let Constraint::Eq { a, b } = st.out
            {
                if a == target
                    && let Some(&SymNode::Const(c)) = nodes.get(b as usize)
                {
                    return Some(c);
                }
                if b == target
                    && let Some(&SymNode::Const(c)) = nodes.get(a as usize)
                {
                    return Some(c);
                }
            }
            None
        };

        for _ in 0..4 {
            let mut updated_any = false;
            for st in steps {
                // Propagate rebased displacements through `ProofRule::RingAddrId` equalities.
                if matches!(st.rule, ProofRule::RingAddrId { .. })
                    && let Constraint::Eq { a, b } = st.out
                {
                    for (lhs, rhs) in [(a, b), (b, a)] {
                        let (Some(&old_l), Some(&old_r)) =
                            (old_nodes.get(lhs as usize), old_nodes.get(rhs as usize))
                        else {
                            continue;
                        };
                        let (new_l, new_r) = (new_nodes[lhs as usize], new_nodes[rhs as usize]);
                        // Pattern 1: `AddrVal(AddrVal(x, idx, d1), None, d2) == AddrVal(x, idx, d1 + d2)`
                        if let (
                            SymNode::AddrVal {
                                base: Some(bi),
                                index: None,
                                scale: 1,
                                disp: old_d2,
                                mask: m_outer,
                            },
                            SymNode::AddrVal {
                                base: rx,
                                index: ridx,
                                scale: rscale,
                                disp: old_rs,
                                mask: rm,
                            },
                        ) = (old_l, old_r)
                            && m_outer == rm
                            && let Some(&SymNode::AddrVal {
                                base: lx,
                                index: lidx,
                                scale: lscale,
                                disp: old_d1,
                                mask: lm,
                            }) = old_nodes.get(bi as usize)
                            && lx == rx
                            && lidx == ridx
                            && lscale == rscale
                            && lm == rm
                            && (old_d1.wrapping_add(old_d2) & rm) == (old_rs & rm)
                            && let (
                                SymNode::AddrVal { disp: new_d2, .. },
                                SymNode::AddrVal { disp: new_d1, .. },
                                SymNode::AddrVal { disp: cur_rs, .. },
                            ) = (new_l, new_nodes[bi as usize], new_r)
                        {
                            let lhs_chg = changed.contains(&lhs) || changed.contains(&bi);
                            let rhs_chg = changed.contains(&rhs);
                            if lhs_chg && !rhs_chg {
                                let new_rs = new_d1.wrapping_add(new_d2);
                                if (new_rs & rm) != (cur_rs & rm) {
                                    new_nodes[rhs as usize] = SymNode::AddrVal {
                                        base: rx,
                                        index: ridx,
                                        scale: rscale,
                                        disp: new_rs,
                                        mask: rm,
                                    };
                                    changed.insert(rhs);
                                    updated_any = true;
                                }
                            } else if rhs_chg && !lhs_chg {
                                // Inverse: `rhs` shifted (e.g. `BUFFERS` global) while `bi` holds
                                // the derived offset `BUFFERS - rdata_base`.
                                if old_d1 != 0 {
                                    let new_d1_calc = cur_rs.wrapping_sub(new_d2);
                                    if (new_d1_calc & lm) != (new_d1 & lm) {
                                        new_nodes[bi as usize] = SymNode::AddrVal {
                                            base: lx,
                                            index: lidx,
                                            scale: lscale,
                                            disp: new_d1_calc,
                                            mask: lm,
                                        };
                                        changed.insert(bi);
                                        updated_any = true;
                                    }
                                } else {
                                    // `bi` has `disp == 0` (pure base+idx); update outer `disp`.
                                    let new_d2_calc = cur_rs.wrapping_sub(new_d1);
                                    if (new_d2_calc & m_outer) != (new_d2 & m_outer) {
                                        new_nodes[lhs as usize] = SymNode::AddrVal {
                                            base: Some(bi),
                                            index: None,
                                            scale: 1,
                                            disp: new_d2_calc,
                                            mask: m_outer,
                                        };
                                        changed.insert(lhs);
                                        updated_any = true;
                                    }
                                }
                            }
                        }
                        // Pattern 2: `Add(Const(d), y) == AddrVal(y, None, d)` or `Sub(y, Const(d)) == AddrVal(y, None, -d)`
                        if let (
                            SymNode::AluVal {
                                bin_op,
                                w: Width::W64,
                                a: ax,
                                b: ay,
                                cf_in: AbsFlagPub::Const(false),
                            },
                            SymNode::AddrVal {
                                base: Some(rb),
                                index: None,
                                scale,
                                disp: old_rd,
                                mask,
                            },
                        ) = (old_l, old_r)
                        {
                            let pair = match bin_op {
                                AluOp::Add => {
                                    if ay == rb {
                                        Some((ax, false))
                                    } else if ax == rb {
                                        Some((ay, false))
                                    } else {
                                        None
                                    }
                                }
                                AluOp::Sub if ax == rb => Some((ay, true)),
                                _ => None,
                            };
                            if let Some((c_idx, is_sub)) = pair
                                && let (
                                    Some(&SymNode::Const(old_c)),
                                    SymNode::Const(new_c),
                                    SymNode::AddrVal { disp: cur_rd, .. },
                                ) = (
                                    old_nodes.get(c_idx as usize),
                                    new_nodes[c_idx as usize],
                                    new_r,
                                )
                            {
                                let expect_old = if is_sub {
                                    0u64.wrapping_sub(old_c)
                                } else {
                                    old_c
                                };
                                let c_chg = changed.contains(&c_idx);
                                let r_chg = changed.contains(&rhs);
                                if (expect_old & mask) == (old_rd & mask) {
                                    if c_chg && !r_chg {
                                        let new_rd = if is_sub {
                                            0u64.wrapping_sub(new_c)
                                        } else {
                                            new_c
                                        };
                                        if (new_rd & mask) != (cur_rd & mask) {
                                            new_nodes[rhs as usize] = SymNode::AddrVal {
                                                base: Some(rb),
                                                index: None,
                                                scale,
                                                disp: new_rd,
                                                mask,
                                            };
                                            changed.insert(rhs);
                                            updated_any = true;
                                        }
                                    } else if r_chg && !c_chg && !protected_nodes.contains(&c_idx) {
                                        let new_c_calc = if is_sub {
                                            0u64.wrapping_sub(cur_rd)
                                        } else {
                                            cur_rd
                                        };
                                        if (new_c_calc & mask) != (new_c & mask) {
                                            new_nodes[c_idx as usize] = SymNode::Const(new_c_calc);
                                            changed.insert(c_idx);
                                            updated_any = true;
                                        }
                                    }
                                }
                            }
                        }
                        // Pattern 2b: `Add(Const(d), idx_scaled) == AddrVal(None, Some(iy), scale, d)`
                        // (used by AVX2 constant-table lookups in `uws_mlkem_*ntt_avx2`, `uws_keccak_f1600_x4_avx2`).
                        if let (
                            SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: ax,
                                b: ay,
                                cf_in: AbsFlagPub::Const(false),
                            },
                            SymNode::AddrVal {
                                base: None,
                                index: Some(iy),
                                scale,
                                disp: old_rd,
                                mask,
                            },
                        ) = (old_l, old_r)
                        {
                            let match_c = |cand: u16, other: u16| -> Option<u16> {
                                if !matches!(old_nodes.get(cand as usize), Some(&SymNode::Const(_)))
                                {
                                    return None;
                                }
                                let ok = match old_nodes.get(other as usize) {
                                    Some(&SymNode::ShiftVal {
                                        sh_op: ShiftOp::Shl,
                                        a: sa,
                                        cnt,
                                        ..
                                    }) => {
                                        sa == iy
                                            && matches!(
                                                old_nodes.get(cnt as usize),
                                                Some(&SymNode::Const(sh)) if (1u64.wrapping_shl(sh as u32)) == scale as u64
                                            )
                                    }
                                    Some(&SymNode::MulLo { a: ma, b: mb, .. }) => {
                                        (ma == iy
                                            && matches!(old_nodes.get(mb as usize), Some(&SymNode::Const(k)) if k == scale as u64))
                                            || (mb == iy
                                                && matches!(old_nodes.get(ma as usize), Some(&SymNode::Const(k)) if k == scale as u64))
                                    }
                                    _ => other == iy && scale == 1,
                                };
                                ok.then_some(cand)
                            };
                            if let Some(c_idx) = match_c(ax, ay).or_else(|| match_c(ay, ax))
                                && let (
                                    Some(&SymNode::Const(old_c)),
                                    SymNode::Const(new_c),
                                    SymNode::AddrVal { disp: cur_rd, .. },
                                ) = (
                                    old_nodes.get(c_idx as usize),
                                    new_nodes[c_idx as usize],
                                    new_r,
                                )
                                && (old_c & mask) == (old_rd & mask)
                            {
                                let c_chg = changed.contains(&c_idx);
                                let r_chg = changed.contains(&rhs);
                                if c_chg && !r_chg && (new_c & mask) != (cur_rd & mask) {
                                    new_nodes[rhs as usize] = SymNode::AddrVal {
                                        base: None,
                                        index: Some(iy),
                                        scale,
                                        disp: new_c,
                                        mask,
                                    };
                                    changed.insert(rhs);
                                    updated_any = true;
                                } else if r_chg
                                    && !c_chg
                                    && !protected_nodes.contains(&c_idx)
                                    && (cur_rd & mask) != (new_c & mask)
                                {
                                    new_nodes[c_idx as usize] = SymNode::Const(cur_rd);
                                    changed.insert(c_idx);
                                    updated_any = true;
                                }
                            }
                        }
                        // Pattern 3: `Add(Add(x, y), c2) == Add(x, z)` where `z` is `Const(d1 + d2)`
                        // (with `y = Const(d1)`) or `AddrVal(y, None, d2)` (with `c2 = Const(d2)`).
                        if let (
                            SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: ax,
                                b: ac2,
                                cf_in: AbsFlagPub::Const(false),
                            },
                            SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: bx,
                                b: bz,
                                cf_in: AbsFlagPub::Const(false),
                            },
                        ) = (old_l, old_r)
                            && let Some(&SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: ix,
                                b: iy,
                                cf_in: AbsFlagPub::Const(false),
                            }) = old_nodes.get(ax as usize)
                            && ix == bx
                            && let (Some(&SymNode::Const(old_c2)), SymNode::Const(new_c2)) =
                                (old_nodes.get(ac2 as usize), new_nodes[ac2 as usize])
                        {
                            // Case 3a: `z` is `Const(old_z)` and `y` is `Const(old_y)` with `old_y + old_c2 == old_z`.
                            if let (
                                Some(&SymNode::Const(old_y)),
                                Some(&SymNode::Const(old_z)),
                                SymNode::Const(new_y),
                                SymNode::Const(new_z),
                            ) = (
                                old_nodes.get(iy as usize),
                                old_nodes.get(bz as usize),
                                new_nodes[iy as usize],
                                new_nodes[bz as usize],
                            ) && old_y.wrapping_add(old_c2) == old_z
                            {
                                let c2_chg = changed.contains(&ac2);
                                let y_chg = changed.contains(&iy);
                                let z_chg = changed.contains(&bz);
                                if (c2_chg || y_chg) && !z_chg && !protected_nodes.contains(&bz) {
                                    let nz = new_y.wrapping_add(new_c2);
                                    if nz != new_z {
                                        new_nodes[bz as usize] = SymNode::Const(nz);
                                        changed.insert(bz);
                                        updated_any = true;
                                    }
                                } else if z_chg && !c2_chg && !protected_nodes.contains(&ac2) {
                                    let nc2 = new_z.wrapping_sub(new_y);
                                    if nc2 != new_c2 {
                                        new_nodes[ac2 as usize] = SymNode::Const(nc2);
                                        changed.insert(ac2);
                                        updated_any = true;
                                    }
                                }
                            }
                            // Case 3b: `z` is `AddrVal(iy, None, old_c2)`.
                            if let (
                                Some(&SymNode::AddrVal {
                                    base: Some(zb),
                                    index: None,
                                    scale: zscale,
                                    disp: old_zd,
                                    mask: zmask,
                                }),
                                SymNode::AddrVal { disp: cur_zd, .. },
                            ) = (old_nodes.get(bz as usize), new_nodes[bz as usize])
                                && zb == iy
                                && (old_c2 & zmask) == (old_zd & zmask)
                            {
                                let c2_chg = changed.contains(&ac2);
                                let z_chg = changed.contains(&bz);
                                if c2_chg && !z_chg {
                                    if (new_c2 & zmask) != (cur_zd & zmask) {
                                        new_nodes[bz as usize] = SymNode::AddrVal {
                                            base: Some(zb),
                                            index: None,
                                            scale: zscale,
                                            disp: new_c2,
                                            mask: zmask,
                                        };
                                        changed.insert(bz);
                                        updated_any = true;
                                    }
                                } else if z_chg
                                    && !c2_chg
                                    && !protected_nodes.contains(&ac2)
                                    && (cur_zd & zmask) != (new_c2 & zmask)
                                {
                                    new_nodes[ac2 as usize] = SymNode::Const(cur_zd);
                                    changed.insert(ac2);
                                    updated_any = true;
                                }
                            }
                        }
                        // Pattern 4: `AddrVal(bx, AddrVal(iy, None, d1), 0) == AddrVal(bx, iy, d1)`
                        if let (
                            SymNode::AddrVal {
                                base: Some(lbx),
                                index: Some(lidx_node),
                                scale: 1,
                                disp: 0,
                                mask: lm,
                            },
                            SymNode::AddrVal {
                                base: Some(rbx),
                                index: Some(riy),
                                scale: 1,
                                disp: old_rd,
                                mask: rm,
                            },
                        ) = (old_l, old_r)
                            && lbx == rbx
                            && lm == rm
                            && let Some(&SymNode::AddrVal {
                                base: Some(liy),
                                index: None,
                                scale: 1,
                                disp: old_id,
                                mask: im,
                            }) = old_nodes.get(lidx_node as usize)
                            && liy == riy
                            && im == rm
                            && (old_id & rm) == (old_rd & rm)
                            && let (
                                SymNode::AddrVal { disp: cur_id, .. },
                                SymNode::AddrVal { disp: cur_rd, .. },
                            ) = (new_nodes[lidx_node as usize], new_r)
                        {
                            let i_chg = changed.contains(&lidx_node);
                            let r_chg = changed.contains(&rhs);
                            if r_chg && !i_chg && (cur_rd & im) != (cur_id & im) {
                                new_nodes[lidx_node as usize] = SymNode::AddrVal {
                                    base: Some(liy),
                                    index: None,
                                    scale: 1,
                                    disp: cur_rd,
                                    mask: im,
                                };
                                changed.insert(lidx_node);
                                updated_any = true;
                            } else if i_chg && !r_chg && (cur_id & rm) != (cur_rd & rm) {
                                new_nodes[rhs as usize] = SymNode::AddrVal {
                                    base: Some(rbx),
                                    index: Some(riy),
                                    scale: 1,
                                    disp: cur_id,
                                    mask: rm,
                                };
                                changed.insert(rhs);
                                updated_any = true;
                            }
                        }
                    }
                    continue;
                }
                let ProofRule::EvalConst { eq1, eq2, eq3 } = st.rule else {
                    continue;
                };
                let Constraint::Eq { a, b } = st.out else {
                    continue;
                };
                for (expr_idx, const_idx) in [(a, b), (b, a)] {
                    let (Some(&SymNode::Const(old_c)), Some(&SymNode::Const(cur_c))) = (
                        old_nodes.get(const_idx as usize),
                        new_nodes.get(const_idx as usize),
                    ) else {
                        continue;
                    };
                    let Some(&expr_node) = old_nodes.get(expr_idx as usize) else {
                        continue;
                    };
                    let new_expr_node = new_nodes[expr_idx as usize];
                    let dep_changed = |idx: u16, eq_opt: Option<u16>| -> bool {
                        if changed.contains(&idx) {
                            return true;
                        }
                        if let Some(si) = eq_opt
                            && let Some(eq_st) = steps.get(si as usize)
                            && let Constraint::Eq { a: ea, b: eb } = eq_st.out
                        {
                            return (ea == idx && changed.contains(&eb))
                                || (eb == idx && changed.contains(&ea));
                        }
                        false
                    };
                    let any_dep_changed = match expr_node {
                        SymNode::AluVal { a: x, b: y, .. }
                        | SymNode::ShiftVal { a: x, cnt: y, .. } => {
                            dep_changed(x, eq1) || dep_changed(y, eq2)
                        }
                        SymNode::UnaryVal { a: x, .. } => dep_changed(x, eq1),
                        SymNode::AddrVal { base, index, .. } => {
                            base.is_some_and(|x| dep_changed(x, eq1))
                                || index.is_some_and(|y| dep_changed(y, eq2))
                        }
                        _ => false,
                    };
                    // Inverse solve: `Add(Const(x), Const(y)) == Const(c)` ONLY when `c` itself
                    // changed (e.g. `rdata_base + off == LIVE_NET` or `table_off + (rdata_len - table_off) == rdata_len`).
                    // Never hijack forward propagation (`x` changed, `c` unchanged)!
                    // Guard against clobbering small constants (< 4096).
                    if (changed.contains(&const_idx)
                        || (protected_nodes.contains(&const_idx)
                            && matches!(expr_node, SymNode::AluVal { a: x, b: y, .. } if changed.contains(&x) || changed.contains(&y))))
                        && let SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: x,
                            b: y,
                            cf_in: AbsFlagPub::Const(false),
                        } = expr_node
                        && let (
                            Some(&SymNode::Const(old_x)),
                            Some(&SymNode::Const(old_y)),
                            SymNode::Const(new_x),
                            SymNode::Const(new_y),
                        ) = (
                            old_nodes.get(x as usize),
                            old_nodes.get(y as usize),
                            new_nodes[x as usize],
                            new_nodes[y as usize],
                        )
                        && old_x.wrapping_add(old_y) == old_c
                        && new_x.wrapping_add(new_y) != cur_c
                    {
                        let x_chg = changed.contains(&x);
                        let y_chg = changed.contains(&y);
                        if (x_chg || !y_chg) && !protected_nodes.contains(&y) && old_y >= 0x1000 {
                            let calc_y = cur_c.wrapping_sub(new_x);
                            if new_x.wrapping_add(calc_y) == cur_c && calc_y != new_y {
                                new_nodes[y as usize] = SymNode::Const(calc_y);
                                changed.insert(y);
                                updated_any = true;
                                continue;
                            }
                        } else if (y_chg || !x_chg || old_y < 0x1000)
                            && !protected_nodes.contains(&x)
                            && old_x >= 0x1000
                        {
                            let calc_x = cur_c.wrapping_sub(new_y);
                            if calc_x.wrapping_add(new_y) == cur_c && calc_x != new_x {
                                new_nodes[x as usize] = SymNode::Const(calc_x);
                                changed.insert(x);
                                updated_any = true;
                                continue;
                            }
                        }
                    }
                    if !any_dep_changed {
                        // Handle `AddrVal { base: Some(bi), index: None, disp, mask } == Const(new_target)`
                        // where `new_target` shifted (e.g., an `.rdata` table offset shifted by CONTENT).
                        if changed.contains(&const_idx)
                            && let SymNode::AddrVal {
                                base: Some(bi),
                                index: None,
                                scale,
                                disp,
                                mask,
                            } = expr_node
                            && let Some(old_base) = resolve_eq_const(old_nodes, steps, eq1, bi)
                            && let Some(new_base) = resolve_eq_const(new_nodes, steps, eq1, bi)
                            && (old_base.wrapping_add(disp) & mask) == old_c
                        {
                            let new_disp = cur_c.wrapping_sub(new_base);
                            if (new_base.wrapping_add(new_disp) & mask) == cur_c
                                && new_nodes[expr_idx as usize]
                                    != (SymNode::AddrVal {
                                        base: Some(bi),
                                        index: None,
                                        scale,
                                        disp: new_disp,
                                        mask,
                                    })
                            {
                                new_nodes[expr_idx as usize] = SymNode::AddrVal {
                                    base: Some(bi),
                                    index: None,
                                    scale,
                                    disp: new_disp,
                                    mask,
                                };
                                changed.insert(expr_idx);
                                updated_any = true;
                            }
                        }
                        continue;
                    }
                    if protected_nodes.contains(&const_idx) || cur_c != old_c {
                        continue;
                    }
                    let old_eval = match expr_node {
                        SymNode::AluVal { a: x, b: y, .. }
                        | SymNode::ShiftVal { a: x, cnt: y, .. } => {
                            Self::eval_const_arith_node(expr_node, |k| {
                                if k == x {
                                    resolve_eq_const(old_nodes, steps, eq1, k)
                                } else if k == y {
                                    resolve_eq_const(old_nodes, steps, eq2, k)
                                } else {
                                    resolve_eq_const(old_nodes, steps, eq3, k)
                                }
                            })
                        }
                        SymNode::UnaryVal { a: x, .. } => {
                            Self::eval_const_arith_node(expr_node, |k| {
                                if k == x {
                                    resolve_eq_const(old_nodes, steps, eq1, k)
                                } else {
                                    None
                                }
                            })
                        }
                        SymNode::AddrVal { base, index, .. } => {
                            Self::eval_const_arith_node(expr_node, |k| {
                                if base == Some(k) {
                                    resolve_eq_const(old_nodes, steps, eq1, k)
                                } else if index == Some(k) {
                                    resolve_eq_const(old_nodes, steps, eq2, k)
                                } else {
                                    None
                                }
                            })
                        }
                        _ => None,
                    };
                    if old_eval != Some(old_c) {
                        continue;
                    }
                    let new_eval = match new_expr_node {
                        SymNode::AluVal { a: x, b: y, .. }
                        | SymNode::ShiftVal { a: x, cnt: y, .. } => {
                            Self::eval_const_arith_node(new_expr_node, |k| {
                                if k == x {
                                    resolve_eq_const(new_nodes, steps, eq1, k)
                                } else if k == y {
                                    resolve_eq_const(new_nodes, steps, eq2, k)
                                } else {
                                    resolve_eq_const(new_nodes, steps, eq3, k)
                                }
                            })
                        }
                        SymNode::UnaryVal { a: x, .. } => {
                            Self::eval_const_arith_node(new_expr_node, |k| {
                                if k == x {
                                    resolve_eq_const(new_nodes, steps, eq1, k)
                                } else {
                                    None
                                }
                            })
                        }
                        SymNode::AddrVal { base, index, .. } => {
                            Self::eval_const_arith_node(new_expr_node, |k| {
                                if base == Some(k) {
                                    resolve_eq_const(new_nodes, steps, eq1, k)
                                } else if index == Some(k) {
                                    resolve_eq_const(new_nodes, steps, eq2, k)
                                } else {
                                    None
                                }
                            })
                        }
                        _ => None,
                    };
                    if let Some(nv) = new_eval
                        && nv != cur_c
                    {
                        new_nodes[const_idx as usize] = SymNode::Const(nv);
                        changed.insert(const_idx);
                        updated_any = true;
                    }
                }
            }
            if !updated_any {
                break;
            }
        }
    }
    fn rebase_func_cert(&self, func: &mut OwnedFuncCert) {
        let old_entry = func.entry_rip;
        let new_entry = if old_entry == self.old_root {
            self.new_root
        } else {
            self.rebase_u64(old_entry)
        };
        let rdata_overrides = self.compute_rdata_node_overrides(func);
        let mut protected_nodes: HashSet<u16> = HashSet::new();
        for reg in &func.regions {
            if !matches!(reg.kind, RegionKind::ImageRdata | RegionKind::SecretRo) {
                protected_nodes.insert(reg.base_node);
                protected_nodes.insert(reg.len_node);
            }
        }

        func.entry_rip = new_entry;
        if let Some(ref mut irq) = func.expected_irq_rip {
            *irq = if *irq == self.old_isr {
                self.new_isr
            } else {
                self.rebase_u64(*irq)
            };
        }
        let old_func_nodes_for_blk = func.func_nodes.clone();
        let old_func_nodes = (!func.precond_steps.is_empty()).then(|| func.func_nodes.clone());
        for (i, n) in func.func_nodes.iter_mut().enumerate() {
            let idx = i as u16;
            if let Some(&(expected_old, new_val)) = rdata_overrides.get(&idx)
                && matches!(*n, SymNode::Const(c) if c == expected_old)
            {
                *n = SymNode::Const(new_val);
            } else {
                self.rebase_node(n);
            }
        }
        if let Some(ref old_fn) = old_func_nodes {
            Self::propagate_eval_const_steps(
                old_fn,
                &mut func.func_nodes,
                &func.precond_steps,
                &protected_nodes,
            );
        }
        self.rebase_core_state(&mut func.entry_core, old_entry, new_entry);
        self.rebase_overrides(&mut func.entry_overrides);
        self.rebase_core_state(&mut func.exit_core, old_entry, new_entry);
        self.rebase_overrides(&mut func.exit_overrides);
        if let Some(ref mut alt) = func.alt_exit {
            self.rebase_core_state(&mut alt.exit_core, old_entry, new_entry);
            self.rebase_overrides(&mut alt.exit_overrides);
        }
        for blk in &mut func.blocks {
            self.rebase_block_cert(
                blk,
                &func.regions,
                &old_func_nodes_for_blk,
                &rdata_overrides,
                &protected_nodes,
                old_entry,
                new_entry,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn rebase_block_cert(
        &self,
        blk: &mut OwnedBlockCert,
        regions: &[uws_x86_ct::symbolic::domain::MemRegionSpec],
        old_func_nodes: &[SymNode],
        rdata_overrides: &HashMap<u16, (u64, u64)>,
        protected_nodes: &HashSet<u16>,
        old_entry: u64,
        new_entry: u64,
    ) {
        let ent = blk.entry_node_len as usize;
        let old_nodes =
            (!blk.steps.is_empty() || !blk.inst_hints.is_empty()).then(|| blk.nodes.clone());
        for (i, n) in blk.nodes.iter_mut().enumerate() {
            if i < ent
                && let Some(&(expected_old, new_val)) = rdata_overrides.get(&(i as u16))
                && matches!(*n, SymNode::Const(c) if c == expected_old)
            {
                *n = SymNode::Const(new_val);
            } else {
                self.rebase_node(n);
            }
        }
        if let Some(ref old_bn) = old_nodes {
            // Update `ImageRdata` `MemAccessCert.const_off` (and linked `off_node`/`AddrVal.disp`)
            // BEFORE `propagate_eval_const_steps` when a referenced `.rdata` address shifted
            // relative to its region base (e.g. CONTENT grew before a constant table).
            let mut rebase_mc = |mc: &mut uws_x86_ct::symbolic::step::MemAccessCert| {
                let Some(old_off) = mc.const_off else {
                    return;
                };
                let Some(reg) = regions.get(mc.region_idx as usize) else {
                    return;
                };
                if !matches!(reg.kind, RegionKind::ImageRdata) {
                    return;
                }
                let (Some(&SymNode::Const(old_base)), Some(&SymNode::Const(new_base))) = (
                    old_func_nodes.get(reg.base_node as usize),
                    blk.nodes.get(reg.base_node as usize),
                ) else {
                    return;
                };
                let old_target = old_base.wrapping_add(old_off as u64);
                let new_target = self.rebase_u64(old_target);
                if new_target == old_target {
                    return;
                }
                let Some(new_off_u64) = new_target.checked_sub(new_base) else {
                    return;
                };
                let Ok(new_off) = u32::try_from(new_off_u64) else {
                    return;
                };
                if new_off != old_off {
                    mc.const_off = Some(new_off);
                    if !protected_nodes.contains(&mc.off_node)
                        && matches!(blk.nodes.get(mc.off_node as usize), Some(&SymNode::Const(c)) if c == old_off as u64)
                    {
                        blk.nodes[mc.off_node as usize] = SymNode::Const(new_off as u64);
                    }
                    for node_idx in [mc.raw_addr_node, mc.addr_node, mc.off_add_node] {
                        if let Some(&SymNode::AddrVal {
                            base: Some(bi),
                            index: None,
                            scale,
                            disp,
                            mask,
                        }) = blk.nodes.get(node_idx as usize)
                            && disp == old_off as u64
                            && bi == reg.base_node
                        {
                            blk.nodes[node_idx as usize] = SymNode::AddrVal {
                                base: Some(bi),
                                index: None,
                                scale,
                                disp: new_off as u64,
                                mask,
                            };
                        }
                    }
                }
            };
            for hint in &mut blk.inst_hints {
                if let Some(ref mut mc) = hint.mem_src {
                    rebase_mc(mc);
                }
                if let Some(ref mut mc) = hint.mem_dst {
                    rebase_mc(mc);
                }
            }
            Self::propagate_eval_const_steps(old_bn, &mut blk.nodes, &blk.steps, protected_nodes);
        }
        self.rebase_core_state(&mut blk.entry_core, old_entry, new_entry);
        self.rebase_overrides(&mut blk.entry_overrides);
    }

    fn rebase_witness(&self, rw: &mut ReleaseWitness) -> Result<(), String> {
        let rp_idx = match rw {
            ReleaseWitness::Reg { rp_idx, .. } => rp_idx,
            ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx,
        };
        let &new_idx = self.rp_idx_map.get(rp_idx).ok_or_else(|| {
            format!("cert_cache rebase: ReleaseWitness rp_idx {rp_idx} absent from manifest")
        })?;
        *rp_idx = new_idx;
        Ok(())
    }

    fn rebase_m3_func(&self, func: &mut OwnedFuncReleaseCert) -> Result<(), String> {
        for blk in &mut func.blocks {
            self.rebase_m3_block(blk)?;
        }
        Ok(())
    }

    fn rebase_m3_block(&self, blk: &mut OwnedBlockReleaseCert) -> Result<(), String> {
        for ic in &mut blk.inst_certs {
            for rw in &mut ic.releases {
                self.rebase_witness(rw)?;
            }
        }
        for rw in &mut blk.term_releases {
            self.rebase_witness(rw)?;
        }
        if let Some(ref mut cc) = blk.call_cert {
            for rw in &mut cc.pre_releases {
                self.rebase_witness(rw)?;
            }
        }
        Ok(())
    }
}

/// Rebase a cached `CompositionalUnitCert` from `old_manifest` onto `new_manifest`.
///
/// Always fail-closed: returns `Err` on any structural mismatch, conflicting address mapping, or
/// missing M3 release point. Callers must still pass the returned unit through the Verus-verified
/// partial checker (`reconstruct_and_check_cached_{safety,secrecy}_unit`).
pub fn rebase_unit_cert(
    mut unit: CompositionalUnitCert,
    old_manifest: &RelocManifest,
    new_manifest: &RelocManifest,
    new_unit_key: (u64, usize, u16),
    new_declared_spec: Option<&DeclaredFnSpec>,
) -> Result<CompositionalUnitCert, String> {
    if old_manifest.same_addresses(new_manifest) {
        if unit.key != new_unit_key {
            return Err("cert_cache: unit key mismatch".to_string());
        }
        return Ok(unit);
    }

    let rebaser = Rebaser::build(old_manifest, new_manifest)?;
    unit.key.0 = rebaser.new_root;
    if unit.key != new_unit_key {
        return Err("cert_cache rebase: rebased unit key mismatch".to_string());
    }

    rebaser.rebase_func_cert(&mut unit.root_cert);
    for func in unit.internal_callees.values_mut() {
        rebaser.rebase_func_cert(func);
    }

    let old_b_id_by_rip: HashMap<u64, BoundaryModuleId> = old_manifest
        .boundaries
        .iter()
        .map(|&(id, rip)| (rip, id))
        .collect();
    for target in unit.stub_targets.values_mut() {
        let Some(&bid) = old_b_id_by_rip.get(&target.0) else {
            return Err(format!(
                "cert_cache rebase: unknown stub target RIP {:#x}",
                target.0
            ));
        };
        let Some(&new_rip) = rebaser.boundary_map.get(&bid) else {
            return Err(format!(
                "cert_cache rebase: missing new RIP for boundary {bid:?}"
            ));
        };
        target.0 = new_rip;
    }

    for edge in &mut unit.boundary_calls {
        let Some(&new_rip) = rebaser.boundary_map.get(&edge.callee_id) else {
            return Err(format!(
                "cert_cache rebase: missing new RIP for edge boundary {:?}",
                edge.callee_id
            ));
        };
        edge.callee_rip = new_rip;
    }

    if let Some(spec) = new_declared_spec {
        unit.declared_spec = Some(spec.clone());
    }

    if let Some(ref mut mc) = unit.m3_root_cert {
        rebaser.rebase_m3_func(mc)?;
    }
    for mc in unit.m3_internal_callees.values_mut() {
        rebaser.rebase_m3_func(mc)?;
    }

    Ok(unit)
}

// ============================================================================
// Disk I/O Helpers
// ============================================================================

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

/// Encode and atomically persist a `(RelocManifest, CompositionalUnitCert)` cache entry.
pub fn write_cached_unit(
    dir: &Path,
    key: &[u8; 32],
    unit: &CompositionalUnitCert,
    manifest: &RelocManifest,
) -> std::io::Result<()> {
    let m_bytes = encode_reloc_manifest(manifest);
    let u_bytes = encode_unit_cert(unit);
    let mut payload =
        Vec::with_capacity(UNIT_ENVELOPE_MAGIC.len() + 4 + 4 + m_bytes.len() + u_bytes.len());
    payload.extend_from_slice(UNIT_ENVELOPE_MAGIC);
    payload.extend_from_slice(&UNIT_ENVELOPE_VERSION.to_le_bytes());
    payload.extend_from_slice(&(m_bytes.len() as u32).to_le_bytes());
    payload.extend_from_slice(&m_bytes);
    payload.extend_from_slice(&u_bytes);
    write_cached_bytes(dir, key, &payload)
}

/// Load a cached unit cert envelope and rebase it onto `new_manifest`.
/// Returns `(unit, was_rebased)` on success, or `None` on miss/decode/rebase failure.
pub fn load_and_rebase_cached_unit(
    dir: &Path,
    key: &[u8; 32],
    new_manifest: &RelocManifest,
    new_unit_key: (u64, usize, u16),
    new_declared_spec: Option<&DeclaredFnSpec>,
) -> Option<(CompositionalUnitCert, bool)> {
    let payload = read_cached_bytes(dir, key)?;
    if payload.len() < 12 || &payload[0..4] != UNIT_ENVELOPE_MAGIC {
        return None;
    }
    let ver = u32::from_le_bytes(payload[4..8].try_into().ok()?);
    if ver != UNIT_ENVELOPE_VERSION {
        return None;
    }
    let m_len = u32::from_le_bytes(payload[8..12].try_into().ok()?) as usize;
    if payload.len() < 12 + m_len {
        return None;
    }
    let mut mr = Reader::new(&payload[12..12 + m_len]);
    let old_manifest = decode_reloc_manifest(&mut mr).ok()?;
    if mr.remaining() != 0 {
        return None;
    }
    let unit = decode_unit_cert(&payload[12 + m_len..]).ok()?;
    let was_rebased = !old_manifest.same_addresses(new_manifest);
    match rebase_unit_cert(
        unit,
        &old_manifest,
        new_manifest,
        new_unit_key,
        new_declared_spec,
    ) {
        Ok(rebased) => Some((rebased, was_rebased)),
        Err(_) => {
            CACHE_REBASE_FAILURES.fetch_add(1, Ordering::Relaxed);
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contracts::BoundaryModuleContract;
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, Constraint, MemRegionSpec, RegionDefault, SymFlags,
    };

    fn synthetic_pe(code_base: u64, code: Vec<u8>, rdata_base: u64, rdata: Vec<u8>) -> PeSections {
        PeSections {
            image_base: code_base.saturating_sub(0x1000),
            entry_point: code_base,
            code_base,
            code,
            rdata_base,
            rdata,
            reloc_ranges: Vec::new(),
            rw_ranges: Vec::new(),
            section_rvas: Vec::new(),
        }
    }

    fn make_spec(
        entry_rip: u64,
        rdata_base: u64,
        rdata_len: u64,
        stack_top: u64,
    ) -> DeclaredFnSpec {
        let mut regs = [AbsByte::Secret; 128];
        let sb = stack_top - 4096;
        let rsp = stack_top - 8;
        for k in 0..8 {
            regs[4 * 8 + k] = AbsByte::Const(((rsp >> (8 * k)) & 0xff) as u8);
        }
        let flags = SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        };
        DeclaredFnSpec {
            name: "test_fn".to_string(),
            entry_rip,
            expected_irq_rip: Some(entry_rip.saturating_sub(0x100)),
            isr_frame_region: None,
            max_stack_bytes: 256,
            num_func_vars: 0,
            num_exit_vars: 0,
            entry_func_node_len: 4,
            ret_addr_node: 0,
            func_nodes: vec![
                SymNode::Const(sb),
                SymNode::Const(4088),
                SymNode::Const(rdata_base),
                SymNode::Const(rdata_len),
            ],
            preconditions: vec![Constraint::RegionValid { base: 2, len: 3 }],
            precond_steps: vec![],
            postconditions: vec![],
            regions: vec![
                MemRegionSpec {
                    kind: RegionKind::StackFrame,
                    base_node: 0,
                    len_node: 1,
                    default_class: RegionDefault::PubUnknown,
                    is_sink: false,
                    is_dma: false,
                },
                MemRegionSpec {
                    kind: RegionKind::ImageRdata,
                    base_node: 2,
                    len_node: 3,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                },
            ],
            region_invs: vec![],
            entry_core: SymCoreState {
                regs,
                flags,
                rip: entry_rip,
            },
            entry_overrides: vec![],
            exit_core: SymCoreState {
                regs,
                flags,
                rip: entry_rip + 16,
            },
            exit_overrides: vec![],
            alt_exit: None,
            entry_pub_ranges: vec![],
            exit_pub_ranges: vec![],
            alt_exit_pub_ranges: vec![],
            alt_exit_untouched_regions: 0,
        }
    }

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
    fn unreferenced_rdata_and_content_resize_keep_same_key() {
        // `mov eax, [rip + disp32]; ret` reading 4 bytes at rdata[0..4].
        // Instruction is 6 bytes (`8b 05 xx xx xx xx`) + 1 byte (`c3`).
        let code_base = 0x14000_1000u64;
        let rdata_base = 0x14000_2000u64;
        let disp: i32 = (rdata_base - (code_base + 6)) as i32;
        let mut code = vec![0x8b, 0x05];
        code.extend_from_slice(&disp.to_le_bytes());
        code.push(0xc3);

        // Build `.rdata` with referenced 4-byte constant at [0..4] followed by a simulated
        // `UWSC` content blob (lorem).
        let mut rdata1 = vec![0x11, 0x22, 0x33, 0x44, 0x00, 0x00, 0x00, 0x00];
        rdata1.extend_from_slice(b"UWSC");
        rdata1.extend_from_slice(&1u32.to_le_bytes());
        rdata1.extend_from_slice(&0u32.to_le_bytes());
        rdata1.extend_from_slice(&0u32.to_le_bytes());
        rdata1.extend_from_slice(&vec![0xaa; 64]);

        let mut pe = synthetic_pe(code_base, code.clone(), rdata_base, rdata1);
        let symbols = vec![(code_base, "test_fn".to_string())];
        let table = BoundaryContractTable::with_placement(
            uws_ct_dag::pe::SteadyStatePlacement::synthetic_default(),
        );
        let spec1 = make_spec(code_base, rdata_base, pe.rdata.len() as u64, 0x8000_0000);
        let (k1, _) = build_spec_cache_key_and_manifest(
            b"M3_UNIT",
            &pe,
            &symbols,
            &table,
            code_base - 0x100,
            &spec1,
            None,
        );

        // Mutate AND resize the unreferenced `CONTENT` blob (simulating lorem -> blog deploy!).
        pe.rdata.extend_from_slice(&vec![0xbb; 4096]);
        pe.rdata[32] ^= 0xff;
        let spec2 = make_spec(code_base, rdata_base, pe.rdata.len() as u64, 0x8000_0000);
        let (k2, _) = build_spec_cache_key_and_manifest(
            b"M3_UNIT",
            &pe,
            &symbols,
            &table,
            code_base - 0x100,
            &spec2,
            None,
        );
        assert_eq!(
            k1, k2,
            "unreferenced .rdata / resized CONTENT must NOT bust cache key"
        );

        // Mutate the ACTUALLY referenced 4 bytes at rdata[0..4] -> MUST bust cache key!
        pe.rdata[2] ^= 0x01;
        let (k3, _) = build_spec_cache_key_and_manifest(
            b"M3_UNIT",
            &pe,
            &symbols,
            &table,
            code_base - 0x100,
            &spec2,
            None,
        );
        assert_ne!(
            k1, k3,
            "mutating referenced .rdata bytes MUST change cache key"
        );
    }

    #[test]
    fn rdata_dir64_reloc_pointer_shift_keeps_same_key() {
        // `lea rax, [rip + disp32]; ret` pointing at a `core::panic::Location`-like struct
        // stored AFTER a `UWSC` `CONTENT` blob in `.rdata`.
        let code_base = 0x14000_1000u64;
        let rdata_base = 0x14000_2000u64;

        let make_pe = |content_pad: usize| {
            let mut rdata = b"UWSC".to_vec();
            rdata.extend_from_slice(&1u32.to_le_bytes());
            rdata.extend_from_slice(&0u32.to_le_bytes());
            rdata.extend_from_slice(&0u32.to_le_bytes());
            rdata.extend_from_slice(&vec![0xaa; content_pad]);
            // Filename string immediately after CONTENT, followed by struct with DIR64 pointer to it.
            let str_off = rdata.len();
            rdata.extend_from_slice(b"crates/tls/src/foo.rs\0\0\0");
            let loc_off = rdata.len();
            let str_vma = rdata_base + str_off as u64;
            rdata.extend_from_slice(&str_vma.to_le_bytes());
            rdata.extend_from_slice(&21u64.to_le_bytes());
            rdata.extend_from_slice(&42u32.to_le_bytes());
            rdata.extend_from_slice(&7u32.to_le_bytes());

            let loc_vma = rdata_base + loc_off as u64;
            let disp: i32 = (loc_vma as i64 - (code_base + 7) as i64) as i32;
            let mut code = vec![0x48, 0x8d, 0x05];
            code.extend_from_slice(&disp.to_le_bytes());
            code.push(0xc3);

            let mut pe = synthetic_pe(code_base, code, rdata_base, rdata);
            pe.reloc_ranges.push((loc_vma, 8));
            pe
        };

        let pe1 = make_pe(64);
        let pe2 = make_pe(64 + 0x26000);
        let symbols = vec![(code_base, "test_fn".to_string())];
        let table = BoundaryContractTable::with_placement(
            uws_ct_dag::pe::SteadyStatePlacement::synthetic_default(),
        );
        let spec1 = make_spec(code_base, rdata_base, pe1.rdata.len() as u64, 0x8000_0000);
        let spec2 = make_spec(code_base, rdata_base, pe2.rdata.len() as u64, 0x8000_0000);
        let (k1, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &pe1,
            &symbols,
            &table,
            code_base - 0x100,
            &spec1,
            None,
        );
        let (k2, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &pe2,
            &symbols,
            &table,
            code_base - 0x100,
            &spec2,
            None,
        );
        assert_eq!(
            k1, k2,
            "shifting DIR64-pointed .rdata Location after resized CONTENT must keep same key"
        );
    }

    #[test]
    fn relocated_code_rdata_boundary_and_rp_idx_rebase_cleanly() {
        // Code:
        //   0: mov eax, [rip + disp_to_rdata]   (6 bytes: 8b 05 ..)
        //   6: call boundary_fn                 (5 bytes: e8 ..)
        //  11: ret                              (1 byte:  c3)
        let build_pe = |code_base: u64, rdata_base: u64, b_rip: u64, rdata_pad: usize| {
            let disp: i32 =
                (rdata_base.wrapping_add(rdata_pad as u64) as i64 - (code_base + 6) as i64) as i32;
            let call_rel: i32 = (b_rip as i64 - (code_base + 11) as i64) as i32;
            let mut code = vec![0x8b, 0x05];
            code.extend_from_slice(&disp.to_le_bytes());
            code.push(0xe8);
            code.extend_from_slice(&call_rel.to_le_bytes());
            code.push(0xc3);
            let mut rdata = vec![0x55; rdata_pad];
            rdata.extend_from_slice(&[0xde, 0xad, 0xbe, 0xef]);
            synthetic_pe(code_base, code, rdata_base, rdata)
        };

        let old_code = 0x14000_1000u64;
        let old_rdata = 0x14000_5000u64;
        let old_b = 0x14000_9000u64;
        let old_isr = 0x14000_0f00u64;
        let old_pe = build_pe(old_code, old_rdata, old_b, 16);
        let old_syms = vec![(old_code, "test_fn".to_string())];
        let mut old_table = BoundaryContractTable::with_placement(
            uws_ct_dag::pe::SteadyStatePlacement::synthetic_default(),
        );
        let mut old_b_spec = make_spec(old_b, old_rdata, old_pe.rdata.len() as u64, 0x8000_0000);
        old_b_spec.expected_irq_rip = Some(old_isr);
        old_table.insert(BoundaryModuleContract {
            id: BoundaryModuleId::ArchIdleWait,
            fn_suffix: "arch_idle_wait",
            entry_rip: old_b,
            max_stack_bytes: 64,
            spec: old_b_spec,
            alt_specs: vec![],
        });
        let old_rps = vec![ReleasePointSpec {
            id: ReleaseId::Rp7,
            rip: old_code + 6,
            what: ReleaseWhat::Reg {
                reg: 0,
                width: Width::W32,
            },
        }];
        let mut old_spec = make_spec(old_code, old_rdata, old_pe.rdata.len() as u64, 0x8000_0000);
        old_spec.expected_irq_rip = Some(old_isr);
        let (k_old, m_old) = build_spec_cache_key_and_manifest(
            b"M3_UNIT",
            &old_pe,
            &old_syms,
            &old_table,
            old_isr,
            &old_spec,
            Some(&old_rps),
        );

        // Shift EVERYTHING: code base, rdata base, rdata offset (16 -> 256), boundary RIP,
        // ISR RIP, stack_top, and shift RP index from 0 -> 2!
        let new_code = 0x18000_2040u64;
        let new_rdata = 0x18000_8000u64;
        let new_b = 0x18001_1230u64;
        let new_isr = 0x18000_1e00u64;
        let new_pe = build_pe(new_code, new_rdata, new_b, 256);
        let new_syms = vec![(new_code, "test_fn".to_string())];
        let mut new_placement = uws_ct_dag::pe::SteadyStatePlacement::synthetic_default();
        new_placement.stack_top = 0x9000_0000;
        let mut new_table = BoundaryContractTable::with_placement(new_placement);
        let mut new_b_spec = make_spec(new_b, new_rdata, new_pe.rdata.len() as u64, 0x9000_0000);
        new_b_spec.expected_irq_rip = Some(new_isr);
        new_table.insert(BoundaryModuleContract {
            id: BoundaryModuleId::ArchIdleWait,
            fn_suffix: "arch_idle_wait",
            entry_rip: new_b,
            max_stack_bytes: 64,
            spec: new_b_spec,
            alt_specs: vec![],
        });
        let dummy_rp = ReleasePointSpec {
            id: ReleaseId::Rp1,
            rip: 0x18000_0000,
            what: ReleaseWhat::Reg {
                reg: 0,
                width: Width::W64,
            },
        };
        let new_rps = vec![
            dummy_rp,
            dummy_rp,
            ReleasePointSpec {
                id: ReleaseId::Rp7,
                rip: new_code + 6,
                what: ReleaseWhat::Reg {
                    reg: 0,
                    width: Width::W32,
                },
            },
        ];
        let mut new_spec = make_spec(new_code, new_rdata, new_pe.rdata.len() as u64, 0x9000_0000);
        new_spec.expected_irq_rip = Some(new_isr);
        let (k_new, m_new) = build_spec_cache_key_and_manifest(
            b"M3_UNIT",
            &new_pe,
            &new_syms,
            &new_table,
            new_isr,
            &new_spec,
            Some(&new_rps),
        );

        assert_eq!(
            k_old, k_new,
            "relocated unit must produce identical cache key"
        );

        // Build a synthetic cached unit referencing old addresses & old rp_idx = 0.
        let mut root_nodes = old_spec.func_nodes.clone();
        root_nodes.push(SymNode::Const(old_code + 11)); // return address constant
        root_nodes.push(SymNode::Const(old_rdata + 16)); // interior rdata ref
        let unit = CompositionalUnitCert {
            key: (old_code, 0, 0),
            name: "test_fn".to_string(),
            root_cert: OwnedFuncCert {
                name: "test_fn".to_string(),
                entry_rip: old_code,
                expected_irq_rip: Some(old_isr),
                isr_frame_region: None,
                num_func_vars: 0,
                num_exit_vars: 0,
                entry_func_node_len: 4,
                ret_addr_node: 0,
                func_nodes: root_nodes,
                preconditions: vec![],
                precond_steps: vec![],
                postconditions: vec![],
                regions: old_spec.regions.clone(),
                region_invs: vec![],
                entry_core: old_spec.entry_core,
                entry_overrides: vec![],
                exit_core: old_spec.exit_core,
                exit_overrides: vec![],
                alt_exit: None,
                blocks: vec![],
                uses_simd: false,
                block_entry_ymms: vec![],
                exit_ymm: None,
            },
            internal_callees: HashMap::new(),
            stub_targets: HashMap::from([(1, (old_b, 0, 0))]),
            local_isr_idx: None,
            boundary_calls: vec![crate::contracts::BoundaryCallEdge {
                caller_name: "test_fn".to_string(),
                callee_id: BoundaryModuleId::ArchIdleWait,
                callee_rip: old_b,
                spec_variant: 0,
                nonvol_mask: 0,
                caller_stack_len: 256,
                call_stack_headroom: 128,
                callee_max_stack_bytes: 64,
            }],
            declared_spec: Some(old_spec),
            m3_root_cert: Some(OwnedFuncReleaseCert {
                entry_pub_ranges: vec![],
                exit_pub_ranges: vec![],
                alt_exit_pub_ranges: vec![],
                alt_exit_untouched_regions: 0,
                blocks: vec![OwnedBlockReleaseCert {
                    entry_pub_ranges: vec![],
                    entry_untouched_regions: 0,
                    inst_certs: vec![],
                    term_releases: vec![ReleaseWitness::Reg {
                        rp_idx: 0,
                        var_node: 0,
                    }],
                    term_pub_range_load: None,
                    term_pub_range_write: None,
                    term_rep_strided_copy: None,
                    term_pub_range_ops: vec![],
                    edge_ranges: vec![],
                    edge2_ranges: vec![],
                    call_cert: None,
                    exit_ranges: vec![],
                }],
            }),
            m3_internal_callees: HashMap::new(),
        };

        let dir = std::env::temp_dir().join(format!("uws_cert_reloc_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        write_cached_unit(&dir, &k_old, &unit, &m_old).expect("write cached unit");

        let (rebased, was_rebased) =
            load_and_rebase_cached_unit(&dir, &k_new, &m_new, (new_code, 0, 0), Some(&new_spec))
                .expect("load and rebase");
        assert!(was_rebased);
        assert_eq!(rebased.key, (new_code, 0, 0));
        assert_eq!(rebased.root_cert.entry_rip, new_code);
        assert_eq!(rebased.root_cert.expected_irq_rip, Some(new_isr));
        assert_eq!(
            rebased.root_cert.func_nodes[0],
            SymNode::Const(0x9000_0000 - 4096)
        );
        assert_eq!(rebased.root_cert.func_nodes[2], SymNode::Const(new_rdata));
        assert_eq!(
            rebased.root_cert.func_nodes[3],
            SymNode::Const(new_pe.rdata.len() as u64)
        );
        assert_eq!(
            rebased.root_cert.func_nodes[4],
            SymNode::Const(new_code + 11)
        );
        assert_eq!(
            rebased.root_cert.func_nodes[5],
            SymNode::Const(new_rdata + 256)
        );
        assert_eq!(rebased.stub_targets[&1], (new_b, 0, 0));
        assert_eq!(rebased.boundary_calls[0].callee_rip, new_b);
        let rp = &rebased.m3_root_cert.as_ref().unwrap().blocks[0].term_releases[0];
        assert!(matches!(rp, ReleaseWitness::Reg { rp_idx: 2, .. }));

        // Fail-closed: mismatched RP manifest must return Err.
        let mut bad_m = m_new.clone();
        bad_m.local_rps[0].1 = ReleaseId::Rp3;
        assert!(rebase_unit_cert(unit, &m_old, &bad_m, (new_code, 0, 0), Some(&new_spec)).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn rdata_debug_tail_excluded_from_key() {
        let code_base = 0x14000_1000u64;
        let rdata_base = 0x14000_2000u64;
        let build_pe = |rsds_guid: u8, rva_byte: u8| {
            let mut rdata = vec![0u8; 64];
            // A DIR64 relocation right before the IMAGE_DEBUG_DIRECTORY + RSDS tail.
            let reloc_off = rdata.len();
            rdata.extend_from_slice(&(rdata_base + 16).to_le_bytes());
            rdata.extend_from_slice(&[0x11; 16]); // rest of 24-byte entry
            rdata.extend_from_slice(&[rva_byte; 28]); // IMAGE_DEBUG_DIRECTORY
            rdata.extend_from_slice(b"RSDS");
            rdata.extend_from_slice(&[rsds_guid; 20]);

            // `lea rax, [rip + disp32]; ret` pointing at `reloc_off`.
            let target_vma = rdata_base + reloc_off as u64;
            let disp: i32 = (target_vma as i64 - (code_base + 7) as i64) as i32;
            let mut code = vec![0x48, 0x8d, 0x05];
            code.extend_from_slice(&disp.to_le_bytes());
            code.push(0xc3);

            let mut pe = synthetic_pe(code_base, code, rdata_base, rdata);
            pe.reloc_ranges.push((target_vma, 8));
            pe
        };

        let pe1 = build_pe(0xaa, 0x11);
        let pe2 = build_pe(0xbb, 0x22);
        let symbols = vec![(code_base, "test_fn".to_string())];
        let table = BoundaryContractTable::with_placement(
            uws_ct_dag::pe::SteadyStatePlacement::synthetic_default(),
        );
        let spec1 = make_spec(code_base, rdata_base, pe1.rdata.len() as u64, 0x8000_0000);
        let spec2 = make_spec(code_base, rdata_base, pe2.rdata.len() as u64, 0x8000_0000);
        let (k1, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &pe1,
            &symbols,
            &table,
            code_base - 0x100,
            &spec1,
            None,
        );
        let (k2, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &pe2,
            &symbols,
            &table,
            code_base - 0x100,
            &spec2,
            None,
        );
        assert_eq!(
            k1, k2,
            "trailing RSDS / IMAGE_DEBUG_DIRECTORY bytes must not change cache key"
        );
    }

    #[test]
    fn rebase_negated_inverted_ring_addr_and_eval_const_inverse() {
        let old_addr = 0x14002_0000u64;
        let new_addr = 0x14004_6000u64;
        let rebaser = Rebaser {
            addr_map: HashMap::from([(old_addr, new_addr)]),
            func_deltas: Vec::new(),
            span_deltas: Vec::new(),
            rdata_spans: Vec::new(),
            global_pre_deltas: Vec::new(),
            rdata_region_map: HashMap::new(),
            boundary_map: HashMap::new(),
            rp_idx_map: HashMap::new(),
            old_isr: 0,
            new_isr: 0,
            old_root: 0,
            new_root: 0,
        };

        // 1. Bitwise-inverted Const (`!TX_QUEUE_MEM`).
        let mut inv_node = SymNode::Const(!old_addr);
        rebaser.rebase_node(&mut inv_node);
        assert_eq!(inv_node, SymNode::Const(!new_addr));

        // 2. Negated AddrVal.disp (`-old_addr`).
        let mut neg_disp = SymNode::AddrVal {
            base: Some(0),
            index: None,
            scale: 1,
            disp: 0u64.wrapping_sub(old_addr),
            mask: u64::MAX,
        };
        rebaser.rebase_node(&mut neg_disp);
        assert_eq!(
            neg_disp,
            SymNode::AddrVal {
                base: Some(0),
                index: None,
                scale: 1,
                disp: 0u64.wrapping_sub(new_addr),
                mask: u64::MAX,
            }
        );

        // 3. `RingAddrId` Pattern 1 (forward + inverse) and Pattern 2 (forward + inverse).
        let base_var = SymNode::Var(0);
        let old_d1 = 0x1000u64;
        let new_d1 = 0x2000u64;
        let d2 = 0x40u64;
        let old_nodes = vec![
            base_var,
            SymNode::AddrVal {
                base: Some(0),
                index: None,
                scale: 1,
                disp: old_d1,
                mask: u64::MAX,
            },
            SymNode::AddrVal {
                base: Some(1),
                index: None,
                scale: 1,
                disp: d2,
                mask: u64::MAX,
            },
            SymNode::AddrVal {
                base: Some(0),
                index: None,
                scale: 1,
                disp: old_d1 + d2,
                mask: u64::MAX,
            },
            SymNode::Const(old_d1),
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 4,
                b: 0,
                cf_in: AbsFlagPub::Const(false),
            },
            SymNode::AddrVal {
                base: Some(0),
                index: None,
                scale: 1,
                disp: old_d1,
                mask: u64::MAX,
            },
        ];
        let steps = vec![
            VerifiedStep {
                out: Constraint::Eq { a: 2, b: 3 },
                rule: ProofRule::RingAddrId { aux_node: None },
            },
            VerifiedStep {
                out: Constraint::Eq { a: 5, b: 6 },
                rule: ProofRule::RingAddrId { aux_node: None },
            },
        ];
        let empty_prot = HashSet::new();

        // Forward: shift node[1] & node[4] -> node[3] & node[6] update.
        let mut fwd_nodes = old_nodes.clone();
        fwd_nodes[1] = SymNode::AddrVal {
            base: Some(0),
            index: None,
            scale: 1,
            disp: new_d1,
            mask: u64::MAX,
        };
        fwd_nodes[4] = SymNode::Const(new_d1);
        Rebaser::propagate_eval_const_steps(&old_nodes, &mut fwd_nodes, &steps, &empty_prot);
        assert!(matches!(
            fwd_nodes[3],
            SymNode::AddrVal { disp, .. } if disp == new_d1 + d2
        ));
        assert!(matches!(
            fwd_nodes[6],
            SymNode::AddrVal { disp, .. } if disp == new_d1
        ));

        // Inverse: shift node[3] & node[6] -> node[1] & node[4] update.
        let mut inv_nodes = old_nodes.clone();
        inv_nodes[3] = SymNode::AddrVal {
            base: Some(0),
            index: None,
            scale: 1,
            disp: new_d1 + d2,
            mask: u64::MAX,
        };
        inv_nodes[6] = SymNode::AddrVal {
            base: Some(0),
            index: None,
            scale: 1,
            disp: new_d1,
            mask: u64::MAX,
        };
        Rebaser::propagate_eval_const_steps(&old_nodes, &mut inv_nodes, &steps, &empty_prot);
        assert!(matches!(
            inv_nodes[1],
            SymNode::AddrVal { disp, .. } if disp == new_d1
        ));
        assert_eq!(inv_nodes[4], SymNode::Const(new_d1));

        // 4. `EvalConst` Add inverse solve: shifts large operand (>= 0x1000), refuses small operand (< 0x1000).
        let old_inv = vec![
            SymNode::Const(0x14000_0000),
            SymNode::Const(0x3000),
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 0,
                b: 1,
                cf_in: AbsFlagPub::Const(false),
            },
            SymNode::Const(0x14000_3000),
        ];
        let inv_step = vec![VerifiedStep {
            out: Constraint::Eq { a: 2, b: 3 },
            rule: ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        }];
        let mut new_inv = old_inv.clone();
        new_inv[3] = SymNode::Const(0x14000_9000);
        let prot_x = HashSet::from([0u16]);
        Rebaser::propagate_eval_const_steps(&old_inv, &mut new_inv, &inv_step, &prot_x);
        assert_eq!(new_inv[1], SymNode::Const(0x9000));

        // Guard: small operand (`0x20 < 0x1000`) must NOT be rewritten by inverse solve.
        let old_small = vec![
            SymNode::Const(0x14000_0000),
            SymNode::Const(0x20),
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 0,
                b: 1,
                cf_in: AbsFlagPub::Const(false),
            },
            SymNode::Const(0x14000_0020),
        ];
        let mut new_small = old_small.clone();
        new_small[3] = SymNode::Const(0x14000_9020);
        Rebaser::propagate_eval_const_steps(&old_small, &mut new_small, &inv_step, &prot_x);
        assert_eq!(new_small[1], SymNode::Const(0x20));
    }

    #[test]
    fn cfg_stops_at_ud2_resumes_after_hlt_and_guards_tail_jmp() {
        let code_base = 0x14000_1000u64;
        let rdata_base = 0x14000_5000u64;
        let build_ud2_pe = |neighbor_byte: u8| {
            // `ud2` (0f 0b) followed by an unrelated neighbor function (`mov eax, imm32; ret`).
            let code = vec![0x0f, 0x0b, 0xb8, neighbor_byte, 0x00, 0x00, 0x00, 0xc3];
            synthetic_pe(code_base, code, rdata_base, vec![0u8; 32])
        };
        let pe1 = build_ud2_pe(0x11);
        let pe2 = build_ud2_pe(0x22);
        let syms = vec![(code_base, "test_fn".to_string())];
        let table = BoundaryContractTable::with_placement(
            uws_ct_dag::pe::SteadyStatePlacement::synthetic_default(),
        );
        let spec = make_spec(code_base, rdata_base, 32, 0x8000_0000);
        let (k1, m1) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &pe1,
            &syms,
            &table,
            code_base - 0x100,
            &spec,
            None,
        );
        let (k2, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &pe2,
            &syms,
            &table,
            code_base - 0x100,
            &spec,
            None,
        );
        assert_eq!(k1, k2, "bytes after ud2 must not pollute cache key");
        assert_eq!(
            m1.func_entries,
            vec![(code_base, code_base, code_base + 2)],
            "must stop right after ud2"
        );

        // `sti; hlt; cli; ret` -> `cli` and `ret` after `hlt` MUST be enqueued and hashed.
        let build_hlt_pe = |after_cli: u8| {
            let code = vec![0xfb, 0xf4, 0xfa, after_cli];
            synthetic_pe(code_base, code, rdata_base, vec![0u8; 32])
        };
        let h1 = build_hlt_pe(0xc3); // ret
        let h2 = build_hlt_pe(0x90); // nop
        let (hk1, hm1) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &h1,
            &syms,
            &table,
            code_base - 0x100,
            &spec,
            None,
        );
        let (hk2, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &h2,
            &syms,
            &table,
            code_base - 0x100,
            &spec,
            None,
        );
        assert_ne!(hk1, hk2, "instructions after hlt must be included in key");
        assert!(
            hm1.bb_rips.iter().any(|&(_, r)| r == code_base + 2),
            "post-hlt basic block must be recorded in bb_rips"
        );
    }

    #[test]
    fn cross_content_dir64_reloc_hashes_side_offset() {
        let code_base = 0x14000_1000u64;
        let rdata_base = 0x14000_2000u64;
        let make_pe = |content_pad: usize, ptr_delta: u64| {
            // Struct BEFORE `CONTENT` holding a DIR64 pointer to a symbol AFTER `CONTENT`.
            let mut rdata = vec![0u8; 32];
            let content_off = rdata.len();
            rdata.extend_from_slice(b"UWSC");
            rdata.extend_from_slice(&1u32.to_le_bytes()); // version = 1
            rdata.extend_from_slice(&1u32.to_le_bytes()); // entry count = 1
            rdata.extend_from_slice(&0u32.to_le_bytes()); // reserved
            // Single entry spanning `[56 .. 56 + content_pad]` so `compute_uwsc_blob_len` tracks resize.
            rdata.extend_from_slice(&56u32.to_le_bytes());
            rdata.extend_from_slice(&(content_pad as u32).to_le_bytes());
            rdata.extend_from_slice(&[0u8; 32]);
            rdata.extend_from_slice(&vec![0xaa; content_pad]);
            let after_off = rdata.len();
            rdata.extend_from_slice(&[0x33; 64]);

            let cb_end = rdata_base + after_off as u64;
            let ptr_vma = cb_end + ptr_delta;
            rdata[0..8].copy_from_slice(&ptr_vma.to_le_bytes());

            let disp: i32 = (rdata_base as i64 - (code_base + 7) as i64) as i32;
            let mut code = vec![0x48, 0x8d, 0x05];
            code.extend_from_slice(&disp.to_le_bytes());
            code.push(0xc3);

            let mut pe = synthetic_pe(code_base, code, rdata_base, rdata);
            pe.reloc_ranges.push((rdata_base, 8));
            assert_eq!(content_off, 32);
            pe
        };

        let syms = vec![(code_base, "test_fn".to_string())];
        let table = BoundaryContractTable::with_placement(
            uws_ct_dag::pe::SteadyStatePlacement::synthetic_default(),
        );
        let p_a1 = make_pe(64, 8);
        let p_a2 = make_pe(64 + 0x4000, 8);
        let p_b = make_pe(64, 24);
        let s1 = make_spec(code_base, rdata_base, p_a1.rdata.len() as u64, 0x8000_0000);
        let s2 = make_spec(code_base, rdata_base, p_a2.rdata.len() as u64, 0x8000_0000);
        let (k1, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &p_a1,
            &syms,
            &table,
            code_base - 0x100,
            &s1,
            None,
        );
        let (k2, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &p_a2,
            &syms,
            &table,
            code_base - 0x100,
            &s2,
            None,
        );
        let (k3, _) = build_spec_cache_key_and_manifest(
            b"M2_UNIT",
            &p_b,
            &syms,
            &table,
            code_base - 0x100,
            &s1,
            None,
        );
        assert_eq!(
            k1, k2,
            "cross-CONTENT pointer at same post-CONTENT offset must match"
        );
        assert_ne!(
            k1, k3,
            "cross-CONTENT pointers to distinct post-CONTENT offsets must NOT collide"
        );
    }
}
