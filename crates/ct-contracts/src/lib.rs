//! Post-link binary verification contracts and certificate synthesis for `uws`.
//!
//! Synthesizes inductive symbolic basic-block/loop/call certificates (`CertBundle`)
//! for all constant-time, steady-state safety/CFI, and secrecy entry points in `BOOTX64.EFI`
//! and validates each bundle through the Verus-verified checkers in `uws_x86_ct::symbolic::theorems`.

#![allow(clippy::all)]

pub mod boundaries;
pub mod fault_handoff;
pub mod leaf_ct;
pub mod secrecy_policy;
pub mod steady_state;
pub mod witness;

pub use leaf_ct::verify_all_leaf_ct_certificates;

use uws_x86_ct::isa::decoder::decode_x86_64;
use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width, X86Inst};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, Constraint, MemRegionSpec, RegionDefault, RegionKind, SymFlags, SymNode,
    TrackedMemByte, regions_may_overlap_exec,
};
use uws_x86_ct::symbolic::step::{MemAccessCert, SymCoreState};

use uws_ct_dag::dag::{REG_RSP, SymDag, abs_word_from_node, write_reg_local};
use uws_ct_dag::pe::{ORIGIN_VERIFY_TOKEN_LEN, PeSections, find_origin_verify_token_vma};
use uws_ct_explorer::explorer::{
    BundleBuilder, OwnedFuncCert, check_owned_bundle, diagnose_owned_bundle,
};

const ROOT_STACK_FRAME_LEN: u64 = 65_536;
const ROOT_STACK_ARG_WIN_LEN: u64 = 0x60;
const ROOT_TOTAL_STACK_SPAN: u64 = ROOT_STACK_FRAME_LEN + 8 + ROOT_STACK_ARG_WIN_LEN;

fn default_root_entry_flags() -> SymFlags {
    SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Secret,
    }
}

/// Declarative builder for a root entry point's universal M1 `FuncCert` precondition & memory layout.
#[derive(Clone)]
pub struct RootEntryBuilder {
    pub dag: SymDag,
    ret_addr_node: u16,
    sb_node: u16,
    total_stack_node: u16,
    secret_rdata_range: Option<(u64, u64)>,
    regions: Vec<MemRegionSpec>,
    preconditions: Vec<Constraint>,
    regs: [AbsByte; 128],
    overrides: Vec<TrackedMemByte>,
}

impl RootEntryBuilder {
    #[allow(dead_code)]
    pub fn new(rdata_base: u64, rdata_len: usize, sentinel_rip: u64) -> Self {
        Self::new_with_secret_rdata(rdata_base, rdata_len, None, sentinel_rip)
    }

    fn for_kernel(
        pe: &PeSections,
        symbols: &[(u64, String)],
        sentinel_rip: u64,
    ) -> Result<Self, String> {
        let tok_vma = find_origin_verify_token_vma(pe, symbols)?;
        let mut builder = Self::new_with_secret_rdata(
            pe.rdata_base,
            pe.rdata.len(),
            Some((tok_vma, ORIGIN_VERIFY_TOKEN_LEN)),
            sentinel_rip,
        );
        if let Ok((caps_vma, _)) =
            crate::steady_state::find_static_symbol_span(symbols, "TLS_SIMD_CAPS", 8)
        {
            builder.add_fixed_public_ro_region(caps_vma, 8);
        }
        Ok(builder)
    }

    /// Add a fixed-address `RegionKind::PublicRo` region (e.g. `TLS_SIMD_CAPS` in `.bss`).
    ///
    /// Note: Verus `spec_region_wf` requires `default_class == RegionDefault::Secret` on all
    /// non-override regions (`!spec_region_uses_overrides(PublicRo)`), while `spec_region_one_byte`
    /// still yields `SecByte::Public(env.pub_mem[a])` for every byte in `PublicRo`.
    fn add_fixed_public_ro_region(&mut self, vma: u64, len: u64) {
        let base_node = self.dag.const_u64(vma);
        let len_node = self.dag.const_u64(len);
        self.preconditions.push(Constraint::RegionValid {
            base: base_node,
            len: len_node,
        });
        self.preconditions.push(Constraint::Disjoint {
            b1: self.sb_node,
            l1: self.total_stack_node,
            b2: base_node,
            l2: len_node,
        });
        for existing in &self.regions[3..] {
            if !regions_may_overlap_exec(existing.kind, RegionKind::PublicRo) {
                self.preconditions.push(Constraint::Disjoint {
                    b1: existing.base_node,
                    l1: existing.len_node,
                    b2: base_node,
                    l2: len_node,
                });
            }
        }
        self.regions.push(MemRegionSpec {
            kind: RegionKind::PublicRo,
            base_node,
            len_node,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        });
    }

    fn new_with_secret_rdata(
        rdata_base: u64,
        rdata_len: usize,
        secret_rdata_range: Option<(u64, u64)>,
        sentinel_rip: u64,
    ) -> Self {
        let mut dag = SymDag::new(0);
        let ret_addr_node = dag.const_u64(sentinel_rip);
        let v_sb = dag.alloc_var();
        let sb_node = dag.var(v_sb);

        let frame_len_n = dag.const_u64(ROOT_STACK_FRAME_LEN);
        let rsp_entry_n = dag.addr_offset(sb_node, ROOT_STACK_FRAME_LEN);
        let eight_n = dag.const_u64(8);
        let args_base_n = dag.addr_offset(sb_node, ROOT_STACK_FRAME_LEN + 8);
        let args_len_n = dag.const_u64(ROOT_STACK_ARG_WIN_LEN);
        let total_stack_node = dag.const_u64(ROOT_TOTAL_STACK_SPAN);

        let mut regions = vec![
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: sb_node,
                len_node: frame_len_n,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::StackRetAddr {
                    ret_node: ret_addr_node,
                },
                base_node: rsp_entry_n,
                len_node: eight_n,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::StackArgRo,
                base_node: args_base_n,
                len_node: args_len_n,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
        ];

        let rdata_end = rdata_base + (rdata_len as u64);
        if let Some((sec_vma, sec_len)) = secret_rdata_range {
            assert!(
                sec_vma >= rdata_base && sec_vma + sec_len <= rdata_end,
                "secret .rdata subrange out of .rdata bounds"
            );
            if sec_vma > rdata_base {
                let pre_base = dag.const_u64(rdata_base);
                let pre_len = dag.const_u64(sec_vma - rdata_base);
                regions.push(MemRegionSpec {
                    kind: RegionKind::ImageRdata,
                    base_node: pre_base,
                    len_node: pre_len,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                });
            }
            let sec_base = dag.const_u64(sec_vma);
            let sec_len_n = dag.const_u64(sec_len);
            regions.push(MemRegionSpec {
                kind: RegionKind::SecretRo,
                base_node: sec_base,
                len_node: sec_len_n,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            });
            let sec_end = sec_vma + sec_len;
            if sec_end < rdata_end {
                let suf_base = dag.const_u64(sec_end);
                let suf_len = dag.const_u64(rdata_end - sec_end);
                regions.push(MemRegionSpec {
                    kind: RegionKind::ImageRdata,
                    base_node: suf_base,
                    len_node: suf_len,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                });
            }
        } else {
            let rdata_base_node = dag.const_u64(rdata_base);
            let rdata_len_node = dag.const_u64(rdata_len as u64);
            regions.push(MemRegionSpec {
                kind: RegionKind::ImageRdata,
                base_node: rdata_base_node,
                len_node: rdata_len_node,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            });
        }

        let mut preconditions = vec![Constraint::NoOverflowAdd {
            a: sb_node,
            b: total_stack_node,
        }];
        for r in &regions[3..] {
            preconditions.push(Constraint::Disjoint {
                b1: sb_node,
                l1: total_stack_node,
                b2: r.base_node,
                l2: r.len_node,
            });
        }

        let mut regs = [AbsByte::Secret; 128];
        // MS x64 non-volatile GPRs (`RBX, RBP, RSI, RDI, R12..R15`) carry independent `Param(slot)` tags.
        for &nv_reg in &[3u8, 5, 6, 7, 12, 13, 14, 15] {
            for k in 0u8..8u8 {
                let slot = nv_reg * 8 + k;
                regs[slot as usize] = AbsByte::Param(slot);
            }
        }
        write_reg_local(
            &mut regs,
            REG_RSP,
            Width::W64,
            true,
            abs_word_from_node(rsp_entry_n),
        );

        Self {
            dag,
            ret_addr_node,
            sb_node,
            total_stack_node,
            secret_rdata_range,
            regions,
            preconditions,
            regs,
            overrides: Vec::new(),
        }
    }

    pub fn alloc_scalar_var(&mut self) -> u16 {
        let v = self.dag.alloc_var();
        self.dag.var(v)
    }

    pub fn add_precond(&mut self, c: Constraint) {
        self.preconditions.push(c);
    }

    pub fn alloc_region_const(&mut self, kind: RegionKind, len: usize) -> (u8, u16) {
        let len_n = self.dag.const_u64(len as u64);
        self.alloc_region_node(kind, len_n)
    }

    fn alloc_region_node(&mut self, kind: RegionKind, len_node: u16) -> (u8, u16) {
        let v_ptr = self.dag.alloc_var();
        let base_node = self.dag.var(v_ptr);

        self.preconditions.push(Constraint::RegionValid {
            base: base_node,
            len: len_node,
        });
        self.preconditions.push(Constraint::Disjoint {
            b1: self.sb_node,
            l1: self.total_stack_node,
            b2: base_node,
            l2: len_node,
        });
        for existing in &self.regions[3..] {
            if !regions_may_overlap_exec(existing.kind, kind) {
                self.preconditions.push(Constraint::Disjoint {
                    b1: existing.base_node,
                    l1: existing.len_node,
                    b2: base_node,
                    l2: len_node,
                });
            }
        }

        let r_idx = self.regions.len() as u8;
        self.regions.push(MemRegionSpec {
            kind,
            base_node,
            len_node,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        });
        (r_idx, base_node)
    }

    pub fn set_reg_node(&mut self, reg: u8, node: u16) {
        write_reg_local(
            &mut self.regs,
            reg,
            Width::W64,
            true,
            abs_word_from_node(node),
        );
    }

    fn set_stack_arg_node(&mut self, rsp_off: u32, node: u16) {
        assert!(rsp_off >= 8, "stack argument offset must be >= 8");
        let rel_off = rsp_off - 8;
        let aw = abs_word_from_node(node);
        for k in 0..8 {
            self.overrides.push(TrackedMemByte {
                region_idx: 2, // `StackArgRo`
                off: rel_off + (k as u32),
                val: aw.bytes[k],
            });
        }
    }

    fn set_region_pub_u16(&mut self, region_idx: u8, byte_off: u32, val_node: u16) {
        self.overrides.push(TrackedMemByte {
            region_idx,
            off: byte_off,
            val: AbsByte::PubExpr {
                node: val_node,
                byte_idx: 0,
            },
        });
        self.overrides.push(TrackedMemByte {
            region_idx,
            off: byte_off + 1,
            val: AbsByte::PubExpr {
                node: val_node,
                byte_idx: 1,
            },
        });
    }

    fn set_region_pub_u32(&mut self, region_idx: u8, byte_off: u32, val_node: u16) {
        for k in 0u8..4u8 {
            self.overrides.push(TrackedMemByte {
                region_idx,
                off: byte_off + (k as u32),
                val: AbsByte::PubExpr {
                    node: val_node,
                    byte_idx: k,
                },
            });
        }
    }

    fn set_region_pub_u64(&mut self, region_idx: u8, byte_off: u32, val_node: u16) {
        for k in 0u8..8u8 {
            self.overrides.push(TrackedMemByte {
                region_idx,
                off: byte_off + (k as u32),
                val: AbsByte::PubExpr {
                    node: val_node,
                    byte_idx: k,
                },
            });
        }
    }

    fn generate_bundle(
        self,
        pe: &PeSections,
        symbols: &[(u64, String)],
        label: &str,
        entry_rip: u64,
    ) -> Result<Vec<OwnedFuncCert>, String> {
        let entry_core = SymCoreState {
            regs: self.regs,
            flags: default_root_entry_flags(),
            rip: entry_rip,
        };
        let mut builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
        let root_cert = builder.certify_function(
            label.to_string(),
            entry_rip,
            self.dag,
            self.ret_addr_node,
            self.preconditions,
            self.regions,
            entry_core,
            self.overrides,
        )?;
        Ok(builder.finalize_bundle(root_cert))
    }

    pub fn certify_and_check(
        self,
        pe: &PeSections,
        symbols: &[(u64, String)],
        sentinel_rip: u64,
        label: &str,
        entry_rip: u64,
    ) -> Result<Vec<OwnedFuncCert>, String> {
        let declared = self.clone();
        let bundle = self.generate_bundle(pe, symbols, label, entry_rip)?;
        if !check_owned_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            sentinel_rip,
            &bundle,
        ) {
            let diag = diagnose_owned_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                sentinel_rip,
                &bundle,
            );
            return Err(format!(
                "Verus checker `check_m1_cert_bundle` REJECTED generated certificate bundle for `{label}` (entry={entry_rip:#x}): {diag}"
            ));
        }
        verify_bundle_matches_declared_root_spec(label, entry_rip, &declared, &bundle)?;
        verify_no_reloc_touches_analysed_bytes(pe, label, &bundle)?;
        Ok(bundle)
    }
}

/// Gate check (P5.3): verify `bundle[0]`'s checked root `FuncCert` matches the declared `RootEntryBuilder` verbatim.
pub fn verify_bundle_matches_declared_root_spec(
    label: &str,
    entry_rip: u64,
    declared: &RootEntryBuilder,
    bundle: &[OwnedFuncCert],
) -> Result<(), String> {
    let root = bundle
        .first()
        .ok_or_else(|| format!("root-spec gate `{label}`: empty bundle"))?;
    if root.entry_rip != entry_rip || root.entry_core.rip != entry_rip {
        return Err(format!(
            "root-spec gate `{label}`: entry_rip mismatch (got {:#x}/{:#x}, expected {entry_rip:#x})",
            root.entry_rip, root.entry_core.rip
        ));
    }
    if root.num_func_vars != declared.dag.num_vars {
        return Err(format!(
            "root-spec gate `{label}`: num_func_vars mismatch (got {}, expected {})",
            root.num_func_vars, declared.dag.num_vars
        ));
    }
    if root.ret_addr_node != declared.ret_addr_node {
        return Err(format!(
            "root-spec gate `{label}`: ret_addr_node mismatch (got {}, expected {})",
            root.ret_addr_node, declared.ret_addr_node
        ));
    }
    if !root.func_nodes.starts_with(&declared.dag.nodes) {
        return Err(format!(
            "root-spec gate `{label}`: entry func_nodes prefix does not match declared spec"
        ));
    }
    if root.preconditions != declared.preconditions {
        return Err(format!(
            "root-spec gate `{label}`: preconditions differ from declared spec (got {}, expected {})",
            root.preconditions.len(),
            declared.preconditions.len()
        ));
    }
    if root.regions != declared.regions {
        return Err(format!(
            "root-spec gate `{label}`: regions differ from declared spec"
        ));
    }
    if root.entry_core.regs != declared.regs
        || root.entry_core.flags != default_root_entry_flags()
        || root.entry_overrides != declared.overrides
    {
        return Err(format!(
            "root-spec gate `{label}`: entry_core/entry_overrides differ from declared spec"
        ));
    }
    if let Some((sec_vma, sec_len)) = declared.secret_rdata_range {
        let has_sec_rdata = root.regions.iter().any(|r| {
            r.kind == RegionKind::SecretRo
                && root.func_nodes.get(r.base_node as usize)
                    == Some(&uws_x86_ct::symbolic::domain::SymNode::Const(sec_vma))
                && root.func_nodes.get(r.len_node as usize)
                    == Some(&uws_x86_ct::symbolic::domain::SymNode::Const(sec_len))
        });
        if !has_sec_rdata {
            return Err(format!(
                "root-spec gate `{label}`: missing SecretRo region for RAW_ORIGIN_VERIFY_TOKEN ({sec_vma:#x}..+{sec_len})"
            ));
        }
    }
    Ok(())
}

fn inst_mem_src_byte_len(inst: &X86Inst) -> usize {
    match *inst {
        X86Inst::Mov { width, .. }
        | X86Inst::AluBin { width, .. }
        | X86Inst::AluUnary { width, .. }
        | X86Inst::Shift { width, .. }
        | X86Inst::DoubleShift { width, .. }
        | X86Inst::Mul { width, .. }
        | X86Inst::Div { width, .. }
        | X86Inst::Cmovcc { width, .. }
        | X86Inst::BitTest { width, .. }
        | X86Inst::Xchg { width, .. }
        | X86Inst::Xadd { width, .. }
        | X86Inst::Cmpxchg { width, .. } => width.byte_len(),
        X86Inst::Movzx { src_width, .. } | X86Inst::Movsx { src_width, .. } => src_width.byte_len(),
        X86Inst::Setcc { .. } => 1,
        X86Inst::RepMovs { width } | X86Inst::RepStos { width } => width.byte_len(),
        _ => 8,
    }
}

fn width_mask(w: Width) -> u64 {
    match w {
        Width::W8 => 0xff,
        Width::W16 => 0xffff,
        Width::W32 => 0xffff_ffff,
        Width::W64 => u64::MAX,
    }
}

fn width_bits(w: Width) -> u64 {
    (w.byte_len() as u64) * 8
}

/// Derive sound `[lo, hi]` inclusive unsigned intervals for every node in `nodes`
/// using node definitions and proved block/loop constraints.
fn derive_node_intervals(nodes: &[SymNode], constraints: &[Constraint]) -> Vec<(u64, u64)> {
    let mut bounds: Vec<(u64, u64)> = vec![(0, u64::MAX); nodes.len()];
    let tighten = |b: &mut (u64, u64), lo: u64, hi: u64| -> bool {
        let nlo = b.0.max(lo);
        let nhi = b.1.min(hi);
        if nlo <= nhi && (nlo != b.0 || nhi != b.1) {
            *b = (nlo, nhi);
            true
        } else {
            false
        }
    };

    for _ in 0..8 {
        let mut changed = false;
        for (i, node) in nodes.iter().enumerate() {
            let (nlo, nhi) = match *node {
                SymNode::Const(c) => (c, c),
                SymNode::AluVal {
                    bin_op, w, a, b, ..
                } => {
                    let wm = width_mask(w);
                    let (la, ha) = bounds.get(a as usize).copied().unwrap_or((0, u64::MAX));
                    let (lb, hb) = bounds.get(b as usize).copied().unwrap_or((0, u64::MAX));
                    match bin_op {
                        AluOp::Add => match ha.checked_add(hb) {
                            Some(s) if s <= wm => (la.saturating_add(lb), s),
                            _ => (0, wm),
                        },
                        AluOp::Sub => {
                            if la >= hb && ha <= wm {
                                (la - hb, ha - lb)
                            } else {
                                (0, wm)
                            }
                        }
                        AluOp::And => {
                            if la == ha && lb == hb {
                                let v = (la & lb) & wm;
                                (v, v)
                            } else {
                                (0, ha.min(hb).min(wm))
                            }
                        }
                        AluOp::Or if la == ha && lb == hb => {
                            let v = (la | lb) & wm;
                            (v, v)
                        }
                        AluOp::Xor if la == ha && lb == hb => {
                            let v = (la ^ lb) & wm;
                            (v, v)
                        }
                        _ => (0, wm),
                    }
                }
                SymNode::ShiftVal { sh_op, w, a, cnt } => {
                    let wm = width_mask(w);
                    let (la, ha) = bounds.get(a as usize).copied().unwrap_or((0, u64::MAX));
                    let (lc, hc) = bounds.get(cnt as usize).copied().unwrap_or((0, u64::MAX));
                    if lc == hc && lc < width_bits(w) {
                        let s = lc as u32;
                        match sh_op {
                            ShiftOp::Shl => {
                                if ha <= (wm >> s) {
                                    (la << s, ha << s)
                                } else {
                                    (0, wm)
                                }
                            }
                            ShiftOp::Shr => {
                                if ha <= wm {
                                    (la >> s, ha >> s)
                                } else {
                                    (0, wm >> s)
                                }
                            }
                            _ => (0, wm),
                        }
                    } else {
                        (0, wm)
                    }
                }
                SymNode::MulLo { signed, w, a, b } => {
                    let wm = width_mask(w);
                    let (la, ha) = bounds.get(a as usize).copied().unwrap_or((0, u64::MAX));
                    let (lb, hb) = bounds.get(b as usize).copied().unwrap_or((0, u64::MAX));
                    match w {
                        Width::W8 => {
                            // 8-bit MUL/IMUL writes a 16-bit product to AX.
                            let lim = if signed { 0x7f } else { 0xff };
                            if ha <= lim && hb <= lim {
                                (la * lb, ha * hb)
                            } else {
                                (0, 0xffff)
                            }
                        }
                        Width::W16 | Width::W32 | Width::W64 => {
                            // Low `w` bits of `sa * sb` equal low `w` bits of `ua * ub` mod 2^w.
                            if ha <= wm && hb <= wm {
                                match ha.checked_mul(hb) {
                                    Some(p) if p <= wm => (la * lb, p),
                                    _ => (0, wm),
                                }
                            } else {
                                (0, wm)
                            }
                        }
                    }
                }
                SymNode::AddrVal {
                    base,
                    index,
                    scale,
                    disp,
                    mask,
                } => {
                    let mut cur: Option<(u64, u64)> = Some((0, 0));
                    if let Some(bn) = base {
                        let (lb, hb) = bounds.get(bn as usize).copied().unwrap_or((0, u64::MAX));
                        cur = cur
                            .and_then(|(lo, hi)| Some((lo.checked_add(lb)?, hi.checked_add(hb)?)));
                    }
                    if let Some(idx_n) = index {
                        let sc = scale as u64;
                        let (li, hi_i) =
                            bounds.get(idx_n as usize).copied().unwrap_or((0, u64::MAX));
                        cur = cur.and_then(|(lo, hi)| {
                            let sli = li.checked_mul(sc)?;
                            let shi = hi_i.checked_mul(sc)?;
                            Some((lo.checked_add(sli)?, hi.checked_add(shi)?))
                        });
                    }
                    if let Some((lo, hi)) = cur {
                        let disp_i = disp as i64;
                        let shifted = if disp_i >= 0 {
                            let d = disp;
                            lo.checked_add(d).zip(hi.checked_add(d))
                        } else {
                            let neg = disp.wrapping_neg();
                            if lo >= neg {
                                Some((lo - neg, hi - neg))
                            } else {
                                None
                            }
                        };
                        match shifted {
                            Some((slo, shi)) if shi <= mask => (slo, shi),
                            _ => (0, mask),
                        }
                    } else {
                        (0, mask)
                    }
                }
                SymNode::Ite { t_val, f_val, .. } => {
                    let (lt, ht) = bounds.get(t_val as usize).copied().unwrap_or((0, u64::MAX));
                    let (lf, hf) = bounds.get(f_val as usize).copied().unwrap_or((0, u64::MAX));
                    (lt.min(lf), ht.max(hf))
                }
                _ => (0, u64::MAX),
            };
            if tighten(&mut bounds[i], nlo, nhi) {
                changed = true;
            }
        }

        for &c in constraints {
            match c {
                Constraint::Eq { a, b } => {
                    if let (Some(&ba), Some(&bb)) = (bounds.get(a as usize), bounds.get(b as usize))
                    {
                        let lo = ba.0.max(bb.0);
                        let hi = ba.1.min(bb.1);
                        if lo <= hi {
                            if tighten(&mut bounds[a as usize], lo, hi) {
                                changed = true;
                            }
                            if tighten(&mut bounds[b as usize], lo, hi) {
                                changed = true;
                            }
                        }
                    }
                }
                Constraint::Ule { a, b } => {
                    if let (Some(&ba), Some(&bb)) = (bounds.get(a as usize), bounds.get(b as usize))
                    {
                        if tighten(&mut bounds[a as usize], ba.0, bb.1) {
                            changed = true;
                        }
                        if tighten(&mut bounds[b as usize], ba.0, bb.1) {
                            changed = true;
                        }
                    }
                }
                Constraint::Ult { a, b } => {
                    if let (Some(&ba), Some(&bb)) = (bounds.get(a as usize), bounds.get(b as usize))
                    {
                        if bb.1 > 0 && tighten(&mut bounds[a as usize], ba.0, bb.1 - 1) {
                            changed = true;
                        }
                        if ba.0 < u64::MAX && tighten(&mut bounds[b as usize], ba.0 + 1, bb.1) {
                            changed = true;
                        }
                    }
                }
                Constraint::NoOverflowAdd { a, b } => {
                    if let (Some(&ba), Some(&bb)) = (bounds.get(a as usize), bounds.get(b as usize))
                    {
                        if tighten(&mut bounds[a as usize], ba.0, u64::MAX - bb.0) {
                            changed = true;
                        }
                        if tighten(&mut bounds[b as usize], bb.0, u64::MAX - ba.0) {
                            changed = true;
                        }
                    }
                }
                _ => {}
            }
        }

        if !changed {
            break;
        }
    }
    bounds
}

fn node_has_rdata_const_anchor(
    nodes: &[SymNode],
    constraints: &[Constraint],
    root: u16,
    cb: u64,
    reg_end: u64,
) -> bool {
    let mut stack = vec![root];
    let mut seen = vec![false; nodes.len()];
    let mut vars: Vec<u16> = Vec::new();
    while let Some(id) = stack.pop() {
        let idx = id as usize;
        if idx >= nodes.len() || seen[idx] {
            continue;
        }
        seen[idx] = true;
        match nodes[idx] {
            SymNode::Const(c) => {
                if c >= cb && c < reg_end {
                    return true;
                }
            }
            SymNode::Var(_) => vars.push(id),
            SymNode::AluVal { a, b, .. } | SymNode::MulLo { a, b, .. } => {
                stack.push(a);
                stack.push(b);
            }
            SymNode::ShiftVal { a, cnt, .. } => {
                stack.push(a);
                stack.push(cnt);
            }
            SymNode::AddrVal { base, index, .. } => {
                if let Some(bn) = base {
                    stack.push(bn);
                }
                if let Some(in_n) = index {
                    stack.push(in_n);
                }
            }
            SymNode::Ite { t_val, f_val, .. } => {
                stack.push(t_val);
                stack.push(f_val);
            }
            _ => {}
        }
    }
    for &c in constraints {
        let is_interior = |n: u16| {
            matches!(
                nodes.get(n as usize),
                Some(&SymNode::Const(v)) if v > cb && v < reg_end
            )
        };
        match c {
            Constraint::Eq { a, b } => {
                if (vars.contains(&a) && is_interior(b)) || (vars.contains(&b) && is_interior(a)) {
                    return true;
                }
            }
            // Only lower bounds (`c <= v` / `c < v`) anchor a pointer to an interior `.rdata`
            // table; upper bounds like `v <= reg_end - 1` are standard full-region bounds.
            Constraint::Ule { a, b } | Constraint::Ult { a, b } => {
                if vars.contains(&b) && is_interior(a) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn check_rdata_access_against_relocs(
    pe: &PeSections,
    label: &str,
    f: &OwnedFuncCert,
    b: &uws_ct_explorer::explorer::OwnedBlockCert,
    extra_constraints: &[Constraint],
    has_rdata_finite_check: bool,
    cur_rip: u64,
    wb: u64,
    access_kind: &str,
    mc: &MemAccessCert,
) -> Result<(), String> {
    let reg = f.regions[mc.region_idx as usize];
    if !matches!(reg.kind, RegionKind::ImageRdata) {
        return Ok(());
    }
    let (Some(&SymNode::Const(cb)), Some(&SymNode::Const(cl))) = (
        f.func_nodes.get(reg.base_node as usize),
        f.func_nodes.get(reg.len_node as usize),
    ) else {
        return Ok(());
    };
    let reg_end = cb.saturating_add(cl);
    let region_has_reloc = pe
        .reloc_ranges
        .iter()
        .any(|&(rvma, rlen)| cb < rvma + (rlen as u64) && rvma < reg_end);
    if !region_has_reloc {
        return Ok(());
    }

    if let Some(c_off) = mc.const_off {
        let a_start = cb.saturating_add(c_off as u64);
        let a_end = a_start.saturating_add(wb);
        for &(rvma, rlen) in &pe.reloc_ranges {
            let rend = rvma + (rlen as u64);
            if a_start < rend && rvma < a_end {
                return Err(format!(
                    ".reloc gate `{label}`: folded .rdata {access_kind} [{a_start:#x}, {a_end:#x}) at rip={cur_rip:#x} overlaps PE32+ relocation {rvma:#x}..{rend:#x}"
                ));
            }
        }
        return Ok(());
    }

    // Dynamic (`const_off == None`) read from an `ImageRdata` region that contains at least
    // one `.reloc` entry: narrow the provable byte range via `sub_range`, `off_node`, and
    // `addr_node` intervals and reject if the provable range can reach any relocation.
    let mut constraints = Vec::with_capacity(
        f.preconditions.len() + b.assumptions.len() + b.steps.len() + extra_constraints.len(),
    );
    constraints.extend_from_slice(&f.preconditions);
    constraints.extend_from_slice(&b.assumptions);
    constraints.extend(b.steps.iter().map(|s| s.out));
    constraints.extend_from_slice(extra_constraints);
    let intervals = derive_node_intervals(&b.nodes, &constraints);

    let mut eff_lo = cb;
    let mut eff_hi_excl = reg_end;
    if let Some(sr) = mc.sub_range {
        eff_lo = eff_lo.max(cb.saturating_add(sr.lo as u64));
        eff_hi_excl = eff_hi_excl.min(cb.saturating_add(sr.hi as u64));
    }
    if let Some(&(o_lo, o_hi)) = intervals.get(mc.off_node as usize) {
        eff_lo = eff_lo.max(cb.saturating_add(o_lo));
        eff_hi_excl = eff_hi_excl.min(cb.saturating_add(o_hi).saturating_add(wb));
    }
    if let Some(&(a_lo, a_hi)) = intervals.get(mc.addr_node as usize) {
        eff_lo = eff_lo.max(a_lo);
        eff_hi_excl = eff_hi_excl.min(a_hi.saturating_add(wb));
    }

    // Reject any dynamic `.rdata` read overlapping a PE32+ relocation whenever either:
    // 1. A `ProofRule::RdataFiniteCheck` in this block/REP inspects concrete link-time `.rdata`
    //    bytes (`cert_domain.rs`), OR
    // 2. The read is anchored to a concrete `.rdata` constant/table (e.g. `G_PRECOMP_MONT`,
    //    `SHA256_K`, or static `REP` copy) rather than a parametric universal `ImageRdata`
    //    pointer parameter (e.g. `&Content<'static>` in `range_at`/`copy_slice_segment`/
    //    `etag_matches_inm`, whose `x86-ct` proof never reads concrete link-time `pe.rdata`
    //    bytes and holds parametrically under UEFI image relocation).
    let full_section_unconstrained = eff_lo == cb && eff_hi_excl == reg_end;
    let concrete_rdata_anchor = !full_section_unconstrained
        && node_has_rdata_const_anchor(&b.nodes, &constraints, mc.addr_node, cb, reg_end);
    if (has_rdata_finite_check || concrete_rdata_anchor) && eff_lo < eff_hi_excl {
        for &(rvma, rlen) in &pe.reloc_ranges {
            let rend = rvma + (rlen as u64);
            if eff_lo < rend && rvma < eff_hi_excl {
                return Err(format!(
                    ".reloc gate `{label}`: dynamic .rdata {access_kind} range [{eff_lo:#x}, {eff_hi_excl:#x}) at rip={cur_rip:#x} overlaps PE32+ relocation {rvma:#x}..{rend:#x}"
                ));
            }
        }
    }
    Ok(())
}

fn steps_have_rdata_finite_check(steps: &[uws_x86_ct::symbolic::domain::VerifiedStep]) -> bool {
    steps.iter().any(|s| {
        matches!(
            s.rule,
            uws_x86_ct::symbolic::domain::ProofRule::RdataFiniteCheck { .. }
        )
    })
}

fn func_has_rdata_finite_check(f: &OwnedFuncCert) -> bool {
    steps_have_rdata_finite_check(&f.precond_steps)
        || f.blocks.iter().any(|b| {
            steps_have_rdata_finite_check(&b.steps)
                || matches!(
                    &b.term,
                    uws_ct_explorer::explorer::OwnedTermCert::Rep(rep)
                        if steps_have_rdata_finite_check(&rep.body_steps)
                )
        })
}

fn check_load_pub_nodes_against_relocs(
    pe: &PeSections,
    label: &str,
    f: &OwnedFuncCert,
    scope: &str,
    nodes: &[SymNode],
    constraints: &[Constraint],
    func_has_rdata_eval: bool,
) -> Result<(), String> {
    let rdata_start = pe.rdata_base;
    let rdata_end = pe.rdata_base.saturating_add(pe.rdata.len() as u64);
    let region_has_reloc = pe
        .reloc_ranges
        .iter()
        .any(|&(rvma, rlen)| rdata_start < rvma.saturating_add(rlen as u64) && rvma < rdata_end);
    if !region_has_reloc || !nodes.iter().any(|n| matches!(n, SymNode::LoadPub { .. })) {
        return Ok(());
    }
    let image_rdata_spans: Vec<(u64, u64)> = f
        .regions
        .iter()
        .filter_map(|r| {
            if r.kind != RegionKind::ImageRdata {
                return None;
            }
            if let (Some(&SymNode::Const(cb)), Some(&SymNode::Const(cl))) = (
                f.func_nodes.get(r.base_node as usize),
                f.func_nodes.get(r.len_node as usize),
            ) {
                Some((cb, cb.saturating_add(cl)))
            } else {
                None
            }
        })
        .collect();
    let intervals = derive_node_intervals(nodes, constraints);
    for (idx, node) in nodes.iter().enumerate() {
        let SymNode::LoadPub { addr, w } = *node else {
            continue;
        };
        let wb = w.byte_len() as u64;
        let (a_lo, a_hi) = intervals
            .get(addr as usize)
            .copied()
            .unwrap_or((0, u64::MAX));
        let eff_lo = a_lo.max(rdata_start);
        let eff_hi_excl = a_hi.saturating_add(wb).min(rdata_end);
        if eff_lo >= eff_hi_excl {
            continue;
        }
        let bounded_in_rdata = a_lo >= rdata_start && a_lo < rdata_end && a_hi < rdata_end;
        // Treat a range matching an entire declared `ImageRdata` region (which may start past
        // `.rdata`'s `SecretRo` prefix `RAW_ORIGIN_VERIFY_TOKEN`) as parametric when the
        // function contains no `RdataFiniteCheck`.
        let (anchor_lo, anchor_hi) = image_rdata_spans
            .iter()
            .copied()
            .find(|&(r_cb, r_end)| r_cb <= eff_lo && eff_hi_excl <= r_end)
            .unwrap_or((rdata_start, rdata_end));
        let full_section_unconstrained = eff_lo == anchor_lo && eff_hi_excl == anchor_hi;
        let has_anchor =
            node_has_rdata_const_anchor(nodes, constraints, addr, anchor_lo, anchor_hi);
        let concrete_rdata_anchor = !full_section_unconstrained && has_anchor;
        if (func_has_rdata_eval && (bounded_in_rdata || has_anchor)) || concrete_rdata_anchor {
            for &(rvma, rlen) in &pe.reloc_ranges {
                let rend = rvma.saturating_add(rlen as u64);
                if eff_lo < rend && rvma < eff_hi_excl {
                    return Err(format!(
                        ".reloc gate `{label}`: LoadPub #{idx} in `{}` ({scope}) .rdata range [{eff_lo:#x}, {eff_hi_excl:#x}) overlaps PE32+ relocation {rvma:#x}..{rend:#x}",
                        f.name
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Gate check (P5.3): prove no PE32+ `.reloc` entry overlaps `.text`, `RAW_ORIGIN_VERIFY_TOKEN`,
/// or any concrete/dynamic `.rdata` read (including cross-block `LoadPub` and `REP` string ops)
/// across `bundle`.
pub fn verify_no_reloc_touches_analysed_bytes(
    pe: &PeSections,
    label: &str,
    bundle: &[OwnedFuncCert],
) -> Result<(), String> {
    if pe.reloc_ranges.is_empty() {
        return Ok(());
    }
    let code_start = pe.code_base;
    let code_end = pe.code_base + (pe.code.len() as u64);
    for &(rvma, rlen) in &pe.reloc_ranges {
        let rend = rvma + (rlen as u64);
        if rvma < code_end && code_start < rend {
            return Err(format!(
                ".reloc gate `{label}`: base relocation {rvma:#x}..{rend:#x} overlaps .text [{code_start:#x}, {code_end:#x})"
            ));
        }
    }

    let rdata_start = pe.rdata_base;
    let rdata_end = pe.rdata_base + (pe.rdata.len() as u64);
    for f in bundle {
        // Also ensure no SecretRo static .rdata region (e.g. RAW_ORIGIN_VERIFY_TOKEN) overlaps any relocation:
        for r in &f.regions {
            if r.kind == RegionKind::SecretRo
                && let (Some(&SymNode::Const(cb)), Some(&SymNode::Const(cl))) = (
                    f.func_nodes.get(r.base_node as usize),
                    f.func_nodes.get(r.len_node as usize),
                )
                && cb >= rdata_start
                && cb + cl <= rdata_end
            {
                let cend = cb + cl;
                for &(rvma, rlen) in &pe.reloc_ranges {
                    let rend = rvma + (rlen as u64);
                    if cb < rend && rvma < cend {
                        return Err(format!(
                            ".reloc gate `{label}`: base relocation {rvma:#x}..{rend:#x} overlaps SecretRo .rdata [{cb:#x}, {cend:#x})"
                        ));
                    }
                }
            }
        }
        // Check `RdataFiniteCheck` across the entire function (including `precond_steps` and all
        // blocks/`REP` bodies) so a `LoadPub` or dynamic `.rdata` read in block A cannot slip past
        // a `RdataFiniteCheck` executed in block B.
        let func_has_rdata_eval = func_has_rdata_finite_check(f);
        check_load_pub_nodes_against_relocs(
            pe,
            label,
            f,
            "func_nodes",
            &f.func_nodes,
            &f.preconditions,
            func_has_rdata_eval,
        )?;
        for (bi, b) in f.blocks.iter().enumerate() {
            let mut block_constraints =
                Vec::with_capacity(f.preconditions.len() + b.assumptions.len() + b.steps.len());
            block_constraints.extend_from_slice(&f.preconditions);
            block_constraints.extend_from_slice(&b.assumptions);
            block_constraints.extend(b.steps.iter().map(|s| s.out));
            check_load_pub_nodes_against_relocs(
                pe,
                label,
                f,
                &format!("block {bi}"),
                &b.nodes,
                &block_constraints,
                func_has_rdata_eval,
            )?;
            let mut cur_rip = b.entry_core.rip;
            let extra_ft = match &b.term {
                uws_ct_explorer::explorer::OwnedTermCert::Fallthrough { last_hint, .. } => {
                    Some(last_hint)
                }
                _ => None,
            };
            for hint in b.inst_hints.iter().chain(extra_ft) {
                let off = (cur_rip - pe.code_base) as usize;
                let Some((dec_inst, dec_len)) = decode_x86_64(&pe.code, off, cur_rip) else {
                    return Err(format!(
                        ".reloc gate `{label}`: decode failed at {cur_rip:#x}"
                    ));
                };
                let wb = inst_mem_src_byte_len(&dec_inst) as u64;
                for mc in [hint.mem_src.as_ref(), hint.mem_dst.as_ref()]
                    .into_iter()
                    .flatten()
                {
                    check_rdata_access_against_relocs(
                        pe,
                        label,
                        f,
                        b,
                        &[],
                        func_has_rdata_eval,
                        cur_rip,
                        wb,
                        "read",
                        mc,
                    )?;
                }
                cur_rip = cur_rip.wrapping_add(dec_len as u64);
            }
            if let uws_ct_explorer::explorer::OwnedTermCert::Rep(rep) = &b.term {
                let off = (cur_rip - pe.code_base) as usize;
                let Some((dec_inst, _dec_len)) = decode_x86_64(&pe.code, off, cur_rip) else {
                    return Err(format!(
                        ".reloc gate `{label}`: decode failed at REP terminator {cur_rip:#x}"
                    ));
                };
                let wb = inst_mem_src_byte_len(&dec_inst) as u64;
                let mut rep_extra = Vec::with_capacity(rep.body_hyps.len() + rep.body_steps.len());
                rep_extra.extend_from_slice(&rep.body_hyps);
                rep_extra.extend(rep.body_steps.iter().map(|s| s.out));
                for mc in [rep.src_mem.as_ref(), rep.dst_mem.as_ref()]
                    .into_iter()
                    .flatten()
                {
                    check_rdata_access_against_relocs(
                        pe,
                        label,
                        f,
                        b,
                        &rep_extra,
                        func_has_rdata_eval,
                        cur_rip,
                        wb,
                        "REP read",
                        mc,
                    )?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod reloc_gate_tests {
    use super::*;
    use uws_ct_explorer::explorer::{OwnedBlockCert, OwnedRepCert, OwnedTermCert};
    use uws_x86_ct::symbolic::step::{InstCertHint, PubOpHint};

    fn dummy_pub_hint() -> PubOpHint {
        PubOpHint {
            node: 0,
            eq_step: None,
        }
    }

    fn dummy_mem_access(region_idx: u8, addr_node: u16, off_node: u16) -> MemAccessCert {
        MemAccessCert {
            base_node: None,
            index_node: None,
            raw_addr_node: addr_node,
            addr_node,
            addr_eq_step: None,
            region_idx,
            const_off: None,
            off_node,
            off_add_node: addr_node,
            off_eq_step: None,
            wb_add_node: off_node,
            no_ovf_step: None,
            bound_step: None,
            load_pub_node: None,
            sub_range: None,
            stride_slot: None,
            inv_val_cert: None,
        }
    }

    fn base_core(rip: u64) -> SymCoreState {
        SymCoreState {
            regs: [AbsByte::Secret; 128],
            flags: SymFlags {
                cf: AbsFlag::Secret,
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Const(false),
            },
            rip,
        }
    }

    fn make_func_with_block(
        entry_rip: u64,
        rdata_base: u64,
        rdata_len: u64,
        block: OwnedBlockCert,
    ) -> OwnedFuncCert {
        let func_nodes = vec![SymNode::Const(rdata_base), SymNode::Const(rdata_len)];
        let regions = vec![MemRegionSpec {
            kind: RegionKind::ImageRdata,
            base_node: 0,
            len_node: 1,
            default_class: RegionDefault::Secret,
            is_sink: false,
            is_dma: false,
        }];
        OwnedFuncCert {
            name: "test_fn".to_string(),
            entry_rip,
            expected_irq_rip: None,
            isr_frame_region: None,
            num_func_vars: 0,
            num_exit_vars: 0,
            entry_func_node_len: 2,
            ret_addr_node: 0,
            func_nodes,
            preconditions: Vec::new(),
            precond_steps: Vec::new(),
            postconditions: Vec::new(),
            regions,
            region_invs: Vec::new(),
            entry_core: base_core(entry_rip),
            entry_overrides: Vec::new(),
            exit_core: base_core(entry_rip),
            exit_overrides: Vec::new(),
            alt_exit: None,
            blocks: vec![block],
            uses_simd: false,
            block_entry_ymms: Vec::new(),
            exit_ymm: None,
        }
    }

    #[test]
    fn reloc_gate_checks_dynamic_rdata_read_bounds_without_false_positives() {
        // `mov al, [rax]` (0x8a, 0x00) at 0x1000; `.rdata` = [0x2000, 0x3000)
        let code_base = 0x1000u64;
        let rdata_base = 0x2000u64;
        let rdata_len = 0x1000u64;
        let mut pe = PeSections {
            image_base: 0x1000,
            entry_point: code_base,
            code_base,
            code: vec![0x8a, 0x00, 0xc3],
            rdata_base,
            rdata: vec![0u8; rdata_len as usize],
            reloc_ranges: vec![(0x2800, 8)], // relocation far past table [0x2100, 0x2200)
            rw_ranges: Vec::new(),
            section_rvas: Vec::new(),
        };

        let nodes = vec![
            SymNode::Const(rdata_base),
            SymNode::Const(rdata_len),
            SymNode::Var(0),
            SymNode::Const(0x100),
            SymNode::Const(0x200),
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: 3,
                b: 2,
                cf_in: uws_x86_ct::symbolic::domain::AbsFlagPub::Const(false),
            },
            SymNode::AddrVal {
                base: Some(0),
                index: Some(5),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            },
        ];
        let hint = InstCertHint {
            mem_src: Some(dummy_mem_access(0, 6, 5)),
            mem_dst: None,
            op1_pub: None,
            op2_pub: None,
            op3_pub: None,
            res_node: None,
            res_hi_node: None,
            aux_node: None,
            aux_step: None,
            flag_nodes: [None; 6],
            st_promote: None,
        };
        let block = OwnedBlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: 1,
            fresh_vars: Vec::new(),
            entry_node_len: nodes.len() as u16,
            nodes,
            assumptions: vec![Constraint::Ult { a: 2, b: 3 }],
            entry_core: base_core(code_base),
            entry_overrides: Vec::new(),
            steps: Vec::new(),
            inst_hints: vec![hint],
            term: OwnedTermCert::Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert {
                false_step: 0,
                alt_step: None,
            }),
        };
        let func = make_func_with_block(code_base, rdata_base, rdata_len, block);

        // Relocation at 0x2800..0x2808 is outside provable [0x2100, 0x2200) -> PASS.
        verify_no_reloc_touches_analysed_bytes(&pe, "dyn-disjoint", std::slice::from_ref(&func))
            .expect("disjoint .reloc must not trigger false positive on valid .rdata table");

        // Relocation at 0x2140..0x2148 overlaps provable [0x2100, 0x2200) -> FAIL.
        pe.reloc_ranges = vec![(0x2140, 8)];
        let err =
            verify_no_reloc_touches_analysed_bytes(&pe, "dyn-overlap", std::slice::from_ref(&func))
                .expect_err("dynamic .rdata read overlapping .reloc must fail closed");
        assert!(err.contains("dynamic .rdata read range"), "{err}");
    }

    #[test]
    fn reloc_gate_checks_rep_movsb_rdata_source() {
        // `rep movsb` (0xf3, 0xa4) at 0x1000; `.rdata` = [0x2000, 0x3000)
        let code_base = 0x1000u64;
        let rdata_base = 0x2000u64;
        let rdata_len = 0x1000u64;
        let mut pe = PeSections {
            image_base: 0x1000,
            entry_point: code_base,
            code_base,
            code: vec![0xf3, 0xa4, 0xc3],
            rdata_base,
            rdata: vec![0u8; rdata_len as usize],
            reloc_ranges: vec![(0x2900, 8)], // disjoint from [0x2000, 0x2100)
            rw_ranges: Vec::new(),
            section_rvas: Vec::new(),
        };

        let nodes = vec![
            SymNode::Const(rdata_base),
            SymNode::Const(rdata_len),
            SymNode::Var(0),       // off_node in [0, 0x100)
            SymNode::Const(0x100), // upper bound
            SymNode::AddrVal {
                base: Some(0),
                index: Some(2),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            },
        ];
        let rep = OwnedRepCert {
            rcx_hint: dummy_pub_hint(),
            zero_node: 0,
            done_edge: None,
            body_hyps: vec![Constraint::Ult { a: 2, b: 3 }],
            body_hyp_sources: vec![None],
            body_steps: Vec::new(),
            rsi_hint: None,
            rdi_hint: None,
            src_mem: Some(dummy_mem_access(0, 4, 2)),
            dst_mem: None,
            new_rsi_raw_node: 0,
            new_rsi_node: 0,
            new_rsi_eq_step: None,
            new_rdi_raw_node: 0,
            new_rdi_node: 0,
            new_rdi_eq_step: None,
            new_rcx_raw_node: 0,
            new_rcx_node: 0,
            new_rcx_eq_step: None,
            loop_edge: None,
        };
        let block = OwnedBlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: 0,
            fresh_vars: Vec::new(),
            entry_node_len: nodes.len() as u16,
            nodes,
            assumptions: Vec::new(),
            entry_core: base_core(code_base),
            entry_overrides: Vec::new(),
            steps: Vec::new(),
            inst_hints: Vec::new(),
            term: OwnedTermCert::Rep(Box::new(rep)),
        };
        let func = make_func_with_block(code_base, rdata_base, rdata_len, block);

        verify_no_reloc_touches_analysed_bytes(&pe, "rep-disjoint", std::slice::from_ref(&func))
            .expect("REP MOVSB with disjoint .reloc must pass");

        pe.reloc_ranges = vec![(0x2080, 8)];
        let err =
            verify_no_reloc_touches_analysed_bytes(&pe, "rep-overlap", std::slice::from_ref(&func))
                .expect_err("REP MOVSB overlapping .reloc must fail closed");
        assert!(err.contains("dynamic .rdata REP read range"), "{err}");
    }

    #[test]
    fn derive_node_intervals_shr_wrapping_above_width_mask_is_sound() {
        // w = W32, a in [0xffff_fffe, 0x1_0000_0002], cnt = 1:
        // concrete a = 0x1_0000_0000 yields (a & 0xffff_ffff) >> 1 = 0, so lo MUST be 0.
        let nodes = vec![
            SymNode::Var(0),
            SymNode::Const(0xffff_fffe),
            SymNode::Const(0x1_0000_0002),
            SymNode::Const(1),
            SymNode::ShiftVal {
                sh_op: ShiftOp::Shr,
                w: Width::W32,
                a: 0,
                cnt: 3,
            },
        ];
        let constraints = vec![
            Constraint::Ule { a: 1, b: 0 },
            Constraint::Ule { a: 0, b: 2 },
        ];
        let bounds = derive_node_intervals(&nodes, &constraints);
        assert_eq!(bounds[4], (0, 0xffff_ffffu64 >> 1));
    }

    #[test]
    fn derive_node_intervals_mul_lo_signed_and_w8_are_sound() {
        // Signed W64 imul (e.g. `imul rax, rdx, 0x3c0` with `rdx <= 63`): low 64 bits match unsigned.
        // W8 mul produces a 16-bit AX result in [0, 0xffff] (not truncated to 0xff).
        let nodes = vec![
            SymNode::Var(0),
            SymNode::Const(63),
            SymNode::Const(0x3c0),
            SymNode::MulLo {
                signed: true,
                w: Width::W64,
                a: 0,
                b: 2,
            },
            SymNode::Const(0xff),
            SymNode::MulLo {
                signed: false,
                w: Width::W8,
                a: 4,
                b: 4,
            },
            SymNode::MulLo {
                signed: true,
                w: Width::W8,
                a: 4,
                b: 4,
            },
        ];
        let constraints = vec![Constraint::Ule { a: 0, b: 1 }];
        let bounds = derive_node_intervals(&nodes, &constraints);
        assert_eq!(bounds[3], (0, 63 * 0x3c0));
        assert_eq!(bounds[5], (0xff * 0xff, 0xff * 0xff));
        assert_eq!(bounds[6], (0, 0xffff));
    }

    #[test]
    fn reloc_gate_parametric_full_rdata_read_vs_rdata_finite_check() {
        let code_base = 0x1000u64;
        let rdata_base = 0x2000u64;
        let rdata_len = 0x1000u64;
        let pe = PeSections {
            image_base: 0x1000,
            entry_point: code_base,
            code_base,
            code: vec![0x8a, 0x00, 0xc3], // mov al, [rax]; ret
            rdata_base,
            rdata: vec![0u8; rdata_len as usize],
            reloc_ranges: vec![(0x2800, 8)],
            rw_ranges: Vec::new(),
            section_rvas: Vec::new(),
        };

        // Parametric `&Content<'static>` pointer spanning full `.rdata` with no concrete
        // `.rdata` anchor and no `RdataFiniteCheck`: holds parametrically under relocation -> PASS.
        let nodes = vec![
            SymNode::Const(rdata_base),
            SymNode::Const(rdata_len),
            SymNode::Var(0), // arbitrary pointer in [rdata_base, rdata_base + rdata_len)
            SymNode::Const(rdata_base + rdata_len - 1),
            SymNode::Var(1), // 0-based offset in [0, rdata_len)
            SymNode::Const(rdata_len - 1),
        ];
        let hint = InstCertHint {
            mem_src: Some(dummy_mem_access(0, 2, 4)),
            mem_dst: None,
            op1_pub: None,
            op2_pub: None,
            op3_pub: None,
            res_node: None,
            res_hi_node: None,
            aux_node: None,
            aux_step: None,
            flag_nodes: [None; 6],
            st_promote: None,
        };
        let mut block = OwnedBlockCert {
            num_vars: 2,
            num_entry_vars: 2,
            num_entry_assumptions: 3,
            fresh_vars: Vec::new(),
            entry_node_len: nodes.len() as u16,
            nodes,
            assumptions: vec![
                Constraint::Ule { a: 0, b: 2 },
                Constraint::Ule { a: 2, b: 3 },
                Constraint::Ule { a: 4, b: 5 },
            ],
            entry_core: base_core(code_base),
            entry_overrides: Vec::new(),
            steps: Vec::new(),
            inst_hints: vec![hint],
            term: OwnedTermCert::Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert {
                false_step: 0,
                alt_step: None,
            }),
        };
        let func_param = make_func_with_block(code_base, rdata_base, rdata_len, block.clone());
        verify_no_reloc_touches_analysed_bytes(
            &pe,
            "parametric-rdata",
            std::slice::from_ref(&func_param),
        )
        .expect("parametric full-.rdata read without concrete bytes must pass");

        // Adding `ProofRule::RdataFiniteCheck` pins concrete `.rdata` bytes across the
        // full range -> overlapping `.reloc` at 0x2800 MUST fail closed.
        block
            .steps
            .push(uws_x86_ct::symbolic::domain::VerifiedStep {
                out: Constraint::Ule { a: 0, b: 2 },
                rule: uws_x86_ct::symbolic::domain::ProofRule::RdataFiniteCheck {
                    var_node: 2,
                    limit_step: 1,
                },
            });
        let func_concrete = make_func_with_block(code_base, rdata_base, rdata_len, block);
        let err = verify_no_reloc_touches_analysed_bytes(
            &pe,
            "finite-check-overlap",
            std::slice::from_ref(&func_concrete),
        )
        .expect_err("RdataFiniteCheck overlapping .reloc must fail closed");
        assert!(err.contains("dynamic .rdata read range"), "{err}");
    }

    #[test]
    fn reloc_gate_rejects_cross_block_load_pub_to_rdata_finite_check() {
        let code_base = 0x1000u64;
        let rdata_base = 0x2000u64;
        let rdata_len = 0x1000u64;
        let mut pe = PeSections {
            image_base: 0x1000,
            entry_point: code_base,
            code_base,
            code: vec![0x90, 0xc3],
            rdata_base,
            rdata: vec![0u8; rdata_len as usize],
            reloc_ranges: vec![(0x2e00, 8)],
            rw_ranges: Vec::new(),
            section_rvas: Vec::new(),
        };

        // Block 0 has a `SymNode::LoadPub` loading from `.rdata` range [0x2100, 0x2201)
        // (with NO `RdataFiniteCheck` and NO `mem_src` hint in block 0).
        let b0_nodes = vec![
            SymNode::Const(rdata_base),
            SymNode::Const(rdata_len),
            SymNode::Var(0),
            SymNode::Const(0x2100),
            SymNode::Const(0x2200),
            SymNode::LoadPub {
                addr: 2,
                w: Width::W8,
            },
        ];
        let b0 = OwnedBlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: 2,
            fresh_vars: Vec::new(),
            entry_node_len: b0_nodes.len() as u16,
            nodes: b0_nodes,
            assumptions: vec![
                Constraint::Ule { a: 3, b: 2 },
                Constraint::Ule { a: 2, b: 4 },
            ],
            entry_core: base_core(code_base),
            entry_overrides: Vec::new(),
            steps: Vec::new(),
            inst_hints: Vec::new(),
            term: OwnedTermCert::Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert {
                false_step: 0,
                alt_step: None,
            }),
        };

        // Block 1 runs `ProofRule::RdataFiniteCheck` with NO `LoadPub` and NO `.rdata` access.
        let b1_nodes = vec![
            SymNode::Const(rdata_base),
            SymNode::Const(rdata_len),
            SymNode::Var(0),
        ];
        let b1 = OwnedBlockCert {
            num_vars: 1,
            num_entry_vars: 1,
            num_entry_assumptions: 0,
            fresh_vars: Vec::new(),
            entry_node_len: b1_nodes.len() as u16,
            nodes: b1_nodes,
            assumptions: Vec::new(),
            entry_core: base_core(code_base + 1),
            entry_overrides: Vec::new(),
            steps: vec![uws_x86_ct::symbolic::domain::VerifiedStep {
                out: Constraint::Ule { a: 0, b: 2 },
                rule: uws_x86_ct::symbolic::domain::ProofRule::RdataFiniteCheck {
                    var_node: 2,
                    limit_step: 0,
                },
            }],
            inst_hints: Vec::new(),
            term: OwnedTermCert::Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert {
                false_step: 0,
                alt_step: None,
            }),
        };

        let mut func = make_func_with_block(code_base, rdata_base, rdata_len, b0);
        func.blocks.push(b1);

        // Disjoint relocation at 0x2e00..0x2e08 passes.
        verify_no_reloc_touches_analysed_bytes(
            &pe,
            "cross-block-disjoint",
            std::slice::from_ref(&func),
        )
        .expect("disjoint .reloc must pass cross-block LoadPub gate");

        // Overlapping relocation at 0x2140..0x2148 MUST fail closed even though LoadPub is in
        // block 0 and RdataFiniteCheck is in block 1.
        pe.reloc_ranges = vec![(0x2140, 8)];
        let err = verify_no_reloc_touches_analysed_bytes(
            &pe,
            "cross-block-overlap",
            std::slice::from_ref(&func),
        )
        .expect_err("cross-block LoadPub -> RdataFiniteCheck overlapping .reloc must fail closed");
        assert!(err.contains("LoadPub #5"), "{err}");

        // Also verify a cross-block full-section parametric `ImageRdata` mem_src in block 0 is
        // rejected when block 1 contains `RdataFiniteCheck`.
        pe.code = vec![0x8a, 0x00, 0xc3];
        let mut func_mem = func.clone();
        func_mem.blocks[0].nodes = vec![
            SymNode::Const(rdata_base),
            SymNode::Const(rdata_len),
            SymNode::Var(0),
            SymNode::Const(rdata_base + rdata_len - 1),
            SymNode::Var(1),
            SymNode::Const(rdata_len - 1),
        ];
        func_mem.blocks[0].assumptions = vec![
            Constraint::Ule { a: 0, b: 2 },
            Constraint::Ule { a: 2, b: 3 },
            Constraint::Ule { a: 4, b: 5 },
        ];
        func_mem.blocks[0].inst_hints = vec![InstCertHint {
            mem_src: Some(dummy_mem_access(0, 2, 4)),
            mem_dst: None,
            op1_pub: None,
            op2_pub: None,
            op3_pub: None,
            res_node: None,
            res_hi_node: None,
            aux_node: None,
            aux_step: None,
            flag_nodes: [None; 6],
            st_promote: None,
        }];
        let err_mem = verify_no_reloc_touches_analysed_bytes(
            &pe,
            "cross-block-mem-overlap",
            std::slice::from_ref(&func_mem),
        )
        .expect_err("cross-block dynamic .rdata read -> RdataFiniteCheck must fail closed");
        assert!(err_mem.contains("dynamic .rdata read range"), "{err_mem}");
    }
}
