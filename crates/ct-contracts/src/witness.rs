//! Concrete anti-vacuity witness builders and executable x86-64 validator.
//!
//! Mirrors the Verus specifications in `uws_x86_ct` (`spec_pub_mem_matches_rdata`,
//! `spec_all_constraints_hold`, `spec_regions_env_valid`, `spec_instantiate_rel`,
//! `rel_matches`, `rel_matches_perm_superset`, `spec_region_invs_hold`, `spec_h_boot_1`,
//! and `spec_h_boot_1_m3_pair`) in executable Rust so we can construct and validate
//! real concrete witnesses directly against the emitted `BOOTX64.EFI` layouts and
//! all 88 inductive M1 certificates.

use std::collections::{BTreeMap, BTreeSet};

use uws_ct_dag::pe::PeSections;
use uws_ct_explorer::explorer::OwnedSteadyStateLayout;
use uws_x86_ct::isa::decoder::decode_x86_64;
use uws_x86_ct::isa::model::{
    AluOp, ArchFlags, MemAddr, MulForm, Operand, RegOrMem, ShiftCount, Width, X86Inst,
    compute_adcx_adox_exec, compute_alu, compute_div, compute_double_shift, compute_mul128,
    compute_shift, compute_unary, parity8, sign_extend_val, width_mask,
};
use uws_x86_ct::isa::simd::{
    SimdAluOp, SimdBinImmOp, SimdElemWidth, SimdInst, eval_simd_bin_exec, eval_simd_bin_imm_exec,
    eval_simd_shift_imm_exec, eval_simd_shuffle_imm_exec,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault, RegionKind,
    RegionValInv, RegionValInvKind, SecRangeTable, SymFlags, SymNode, TrackedMemByte,
    regions_may_overlap_exec,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DstLoc {
    RegLoc(u8),
    MemLoc(u64),
}

use super::RootEntryBuilder;

const STACK_512K: u64 = 512 * 1024;
const ISR_GAP_MIN_BYTES: u64 = 128;

/// Concrete `PubEnv` mirroring `uws_x86_ct::symbolic::domain::PubEnv`.
#[derive(Clone, Debug)]
pub struct WitnessPubEnv {
    pub vars: Vec<u64>,
    pub pub_mem: BTreeMap<u64, u8>,
}

/// Abstract byte mirroring `uws_x86_ct::isa::model::SecByte`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessSecByte {
    Public(u8),
    Param(u8),
    CallerXmm(u8),
    Secret,
}

impl WitnessSecByte {
    pub fn matches(self, param_env: &[u8], cb: u8) -> bool {
        match self {
            WitnessSecByte::Public(v) => cb == v,
            WitnessSecByte::Param(slot) => {
                (slot as usize) < param_env.len() && cb == param_env[slot as usize]
            }
            WitnessSecByte::CallerXmm(slot) => {
                (slot as usize) < 160
                    && (slot as usize) + 128 < param_env.len()
                    && cb == param_env[(slot as usize) + 128]
            }
            WitnessSecByte::Secret => true,
        }
    }
}

/// Relational entry state mirroring `uws_x86_ct::isa::model::SpecRelState`.
#[derive(Clone, Debug)]
pub struct WitnessRelState {
    pub rip: u64,
    pub irq_handler_rip: Option<u64>,
    pub regs: [WitnessSecByte; 128],
    pub flags: SymFlags,
    pub mem_readable: BTreeSet<u64>,
    pub mem_writable: BTreeSet<u64>,
    pub mem_sink: BTreeSet<u64>,
    pub mem_dma: BTreeSet<u64>,
    pub mem: BTreeMap<u64, WitnessSecByte>,
}

/// Concrete machine state mirroring `uws_x86_ct::isa::model::SpecConcreteState`.
#[derive(Clone, Debug)]
pub struct WitnessConcreteState {
    pub rip: u64,
    pub irq_handler_rip: u64,
    pub regs: [u8; 128],
    pub ymm: [u8; 512],
    pub flags: ArchFlags,
    pub if_flag: bool,
    pub mem_readable: BTreeSet<u64>,
    pub mem_writable: BTreeSet<u64>,
    pub mem_sink: BTreeSet<u64>,
    pub mem_dma: BTreeSet<u64>,
    pub mem: BTreeMap<u64, u8>,
}

/// Summary report emitted by steady-state layout witness verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutWitnessReport {
    pub num_regions: usize,
    pub num_preconditions: usize,
    pub num_region_invs: usize,
    pub num_ptr_invs: usize,
    pub num_word_range_invs: usize,
    pub overlapping_word_range_pairs: usize,
    pub isr_gap_bytes: u64,
    pub stack_ret_addr_ro_in_rel_rw_in_s: bool,
    pub secret_diff_bytes: usize,
    pub secret_ro_diff_bytes: usize,
    pub stack_frame_diff_bytes: usize,
    pub strided_secret_diff_bytes: usize,
}

/// Summary report emitted by M1 entry witness & execution verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafCtWitnessReport {
    pub label: String,
    pub entry_rip: u64,
    pub steps_s1: usize,
    pub steps_s2: usize,
    pub secret_input_diff_bytes: usize,
    pub has_secret_inputs: bool,
}

fn eval_width_bytes(w: Width) -> u64 {
    match w {
        Width::W8 => 1,
        Width::W16 => 2,
        Width::W32 => 4,
        Width::W64 => 8,
    }
}

fn eval_flag_pub(nodes: &[SymNode], f: AbsFlagPub, env: &WitnessPubEnv) -> bool {
    match f {
        AbsFlagPub::Const(b) => b,
        AbsFlagPub::Sym(n) => (eval_sym_node(nodes, n as usize, env) & 1) != 0,
    }
}

fn flag_by_id(f: ArchFlags, id: FlagId) -> bool {
    match id {
        FlagId::Cf => f.cf,
        FlagId::Pf => f.pf,
        FlagId::Af => f.af,
        FlagId::Zf => f.zf,
        FlagId::Sf => f.sf,
        FlagId::Of => f.of,
    }
}

fn eval_cond_concrete(f: ArchFlags, cc: u8) -> bool {
    match cc {
        0x0 => f.of,
        0x1 => !f.of,
        0x2 => f.cf,
        0x3 => !f.cf,
        0x4 => f.zf,
        0x5 => !f.zf,
        0x6 => f.cf || f.zf,
        0x7 => !f.cf && !f.zf,
        0x8 => f.sf,
        0x9 => !f.sf,
        0xa => f.pf,
        0xb => !f.pf,
        0xc => f.sf != f.of,
        0xd => f.sf == f.of,
        0xe => f.zf || (f.sf != f.of),
        0xf => !f.zf && (f.sf == f.of),
        _ => false,
    }
}

fn flags_match_with_env(
    nodes: &[SymNode],
    rf: SymFlags,
    cf: ArchFlags,
    env: &WitnessPubEnv,
) -> bool {
    let check = |af: AbsFlag, b: bool| match af {
        AbsFlag::Const(c) => b == c,
        AbsFlag::Sym(node) => b == ((eval_sym_node(nodes, node as usize, env) & 1) != 0),
        AbsFlag::Secret => true,
    };
    check(rf.cf, cf.cf)
        && check(rf.pf, cf.pf)
        && check(rf.af, cf.af)
        && check(rf.zf, cf.zf)
        && check(rf.sf, cf.sf)
        && check(rf.of, cf.of)
        && check(rf.df, cf.df)
}

fn base_flags(cf: bool) -> ArchFlags {
    ArchFlags {
        cf,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: false,
        df: false,
    }
}

/// Evaluate a `SymNode` under concrete `WitnessPubEnv`, mirroring `spec_eval_node`.
pub fn eval_sym_node(nodes: &[SymNode], idx: usize, env: &WitnessPubEnv) -> u64 {
    if idx >= nodes.len() {
        return 0;
    }
    match nodes[idx] {
        SymNode::Const(v) => v,
        SymNode::Var(v) => env.vars.get(v as usize).copied().unwrap_or(0),
        SymNode::AluVal {
            bin_op,
            w,
            a,
            b,
            cf_in,
        } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let vb = eval_sym_node(nodes, b as usize, env);
            let cf = eval_flag_pub(nodes, cf_in, env);
            let (res, _) = compute_alu(bin_op, w, va, vb, cf, false);
            res
        }
        SymNode::UnaryVal { un_op, w, a } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let (res, _) = compute_unary(un_op, w, va, base_flags(false));
            res
        }
        SymNode::ShiftVal { sh_op, w, a, cnt } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let vc = (eval_sym_node(nodes, cnt as usize, env) & 0xff) as u8;
            let (res, _) = compute_shift(sh_op, w, va, vc, base_flags(false));
            res
        }
        SymNode::DoubleShiftVal {
            left,
            w,
            dst,
            src,
            cnt,
        } => {
            let vd = eval_sym_node(nodes, dst as usize, env);
            let vs = eval_sym_node(nodes, src as usize, env);
            let vc = (eval_sym_node(nodes, cnt as usize, env) & 0xff) as u8;
            let (res, _) = compute_double_shift(left, w, vd, vs, vc, base_flags(false));
            res
        }
        SymNode::SignExt { src_w, dst_w, a } => {
            sign_extend_val(eval_sym_node(nodes, a as usize, env), src_w, dst_w)
        }
        SymNode::CqoVal { w, a } => {
            let val = eval_sym_node(nodes, a as usize, env);
            let sign_bit = match w {
                Width::W16 => 1u64 << 15,
                Width::W32 => 1u64 << 31,
                _ => 1u64 << 63,
            };
            if (val & sign_bit) != 0 {
                width_mask(w)
            } else {
                0
            }
        }
        SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask,
        } => {
            let b = base
                .map(|n| eval_sym_node(nodes, n as usize, env))
                .unwrap_or(0);
            let i = index
                .map(|n| eval_sym_node(nodes, n as usize, env))
                .unwrap_or(0);
            b.wrapping_add(i.wrapping_mul(scale as u64))
                .wrapping_add(disp)
                & mask
        }
        SymNode::MulLo { signed, w, a, b } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let vb = eval_sym_node(nodes, b as usize, env);
            compute_mul128(signed, w, va, vb).0
        }
        SymNode::MulHi { signed, w, a, b } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let vb = eval_sym_node(nodes, b as usize, env);
            compute_mul128(signed, w, va, vb).1
        }
        SymNode::DivQuot {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            let vh = eval_sym_node(nodes, hi as usize, env);
            let vl = eval_sym_node(nodes, lo as usize, env);
            let vd = eval_sym_node(nodes, div as usize, env);
            compute_div(signed, w, vh, vl, vd)
                .map(|(q, _)| q)
                .unwrap_or(0)
        }
        SymNode::DivRem {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            let vh = eval_sym_node(nodes, hi as usize, env);
            let vl = eval_sym_node(nodes, lo as usize, env);
            let vd = eval_sym_node(nodes, div as usize, env);
            compute_div(signed, w, vh, vl, vd)
                .map(|(_, r)| r)
                .unwrap_or(0)
        }
        SymNode::BitSetVal { w, a, bit_off } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let bits = eval_width_bytes(w) * 8;
            let off = eval_sym_node(nodes, bit_off as usize, env) % bits;
            (va | (1u64 << off)) & width_mask(w)
        }
        SymNode::Ite { cond, t_val, f_val } => {
            if eval_flag_pub(nodes, cond, env) {
                eval_sym_node(nodes, t_val as usize, env)
            } else {
                eval_sym_node(nodes, f_val as usize, env)
            }
        }
        SymNode::SetccVal { cond } => eval_flag_pub(nodes, cond, env) as u64,
        SymNode::LoadPub { addr, w } => {
            let a = eval_sym_node(nodes, addr as usize, env);
            let mut acc = 0u64;
            for k in 0..eval_width_bytes(w) {
                let b = env.pub_mem.get(&a.wrapping_add(k)).copied().unwrap_or(0);
                acc |= (b as u64) << (8 * k);
            }
            acc
        }
        SymNode::PackBytes {
            b0,
            b1,
            b2,
            b3,
            b4,
            b5,
            b6,
            b7,
        } => {
            let bytes = [b0, b1, b2, b3, b4, b5, b6, b7];
            let mut acc = 0u64;
            for (k, &bp) in bytes.iter().enumerate() {
                let b = match bp {
                    uws_x86_ct::symbolic::domain::AbsBytePub::Const(c) => c,
                    uws_x86_ct::symbolic::domain::AbsBytePub::SymByte { node, byte_idx } => {
                        ((eval_sym_node(nodes, node as usize, env) >> (8 * (byte_idx as usize)))
                            & 0xff) as u8
                    }
                };
                acc |= (b as u64) << (8 * k);
            }
            acc
        }
        SymNode::AluFlag {
            bin_op,
            w,
            a,
            b,
            cf_in,
            which,
        } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let vb = eval_sym_node(nodes, b as usize, env);
            let cf = eval_flag_pub(nodes, cf_in, env);
            let (_, f) = compute_alu(bin_op, w, va, vb, cf, false);
            flag_by_id(f, which) as u64
        }
        SymNode::UnaryFlag { un_op, w, a, which } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let (_, f) = compute_unary(un_op, w, va, base_flags(false));
            flag_by_id(f, which) as u64
        }
        SymNode::ShiftFlag {
            sh_op,
            w,
            a,
            cnt,
            which,
        } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let vc = (eval_sym_node(nodes, cnt as usize, env) & 0xff) as u8;
            let (_, f) = compute_shift(sh_op, w, va, vc, base_flags(false));
            flag_by_id(f, which) as u64
        }
        SymNode::DoubleShiftFlag {
            left,
            w,
            dst,
            src,
            cnt,
            which,
        } => {
            let vd = eval_sym_node(nodes, dst as usize, env);
            let vs = eval_sym_node(nodes, src as usize, env);
            let vc = (eval_sym_node(nodes, cnt as usize, env) & 0xff) as u8;
            let (_, f) = compute_double_shift(left, w, vd, vs, vc, base_flags(false));
            flag_by_id(f, which) as u64
        }
        SymNode::MulOvf { signed, w, a, b } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let vb = eval_sym_node(nodes, b as usize, env);
            compute_mul128(signed, w, va, vb).2 as u64
        }
        SymNode::BtCf { w, a, bit_off } => {
            let va = eval_sym_node(nodes, a as usize, env);
            let bits = eval_width_bytes(w) * 8;
            let off = eval_sym_node(nodes, bit_off as usize, env) % bits;
            (va >> off) & 1
        }
        SymNode::CondCode {
            cc,
            cf,
            pf,
            zf,
            sf,
            of,
        } => {
            let get = |af: AbsFlag| match af {
                AbsFlag::Const(b) => b,
                AbsFlag::Sym(node) => (eval_sym_node(nodes, node as usize, env) & 1) != 0,
                AbsFlag::Secret => false,
            };
            let f = ArchFlags {
                cf: get(cf),
                pf: get(pf),
                af: false,
                zf: get(zf),
                sf: get(sf),
                of: get(of),
                df: false,
            };
            eval_cond_concrete(f, cc) as u64
        }
    }
}

/// Evaluate a `Constraint` under concrete `WitnessPubEnv`, mirroring `spec_eval_constraint`.
pub fn eval_constraint(nodes: &[SymNode], c: Constraint, env: &WitnessPubEnv) -> bool {
    match c {
        Constraint::Eq { a, b } => {
            eval_sym_node(nodes, a as usize, env) == eval_sym_node(nodes, b as usize, env)
        }
        Constraint::Ne { a, b } => {
            eval_sym_node(nodes, a as usize, env) != eval_sym_node(nodes, b as usize, env)
        }
        Constraint::Ule { a, b } => {
            eval_sym_node(nodes, a as usize, env) <= eval_sym_node(nodes, b as usize, env)
        }
        Constraint::Ult { a, b } => {
            eval_sym_node(nodes, a as usize, env) < eval_sym_node(nodes, b as usize, env)
        }
        Constraint::NoOverflowAdd { a, b } => {
            let va = eval_sym_node(nodes, a as usize, env) as u128;
            let vb = eval_sym_node(nodes, b as usize, env) as u128;
            va + vb <= (u64::MAX as u128)
        }
        Constraint::RegionValid { base, len } => {
            let vb = eval_sym_node(nodes, base as usize, env) as u128;
            let vl = eval_sym_node(nodes, len as usize, env) as u128;
            vb + vl <= (u64::MAX as u128) + 1
        }
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            let vb1 = eval_sym_node(nodes, b1 as usize, env) as u128;
            let vl1 = eval_sym_node(nodes, l1 as usize, env) as u128;
            let vb2 = eval_sym_node(nodes, b2 as usize, env) as u128;
            let vl2 = eval_sym_node(nodes, l2 as usize, env) as u128;
            vl1 == 0 || vl2 == 0 || (vb1 + vl1 <= vb2) || (vb2 + vl2 <= vb1)
        }
        Constraint::FlagEq { flag_node, val } => {
            ((eval_sym_node(nodes, flag_node as usize, env) & 1) != 0) == val
        }
        Constraint::DivValid {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            let vl = eval_sym_node(nodes, lo as usize, env);
            let vh = eval_sym_node(nodes, hi as usize, env);
            let vd = eval_sym_node(nodes, div as usize, env);
            compute_div(signed, w, vh, vl, vd).is_some()
        }
    }
}

pub fn check_all_constraints_hold(
    nodes: &[SymNode],
    cs: &[Constraint],
    env: &WitnessPubEnv,
) -> Result<(), String> {
    for (i, &c) in cs.iter().enumerate() {
        if !eval_constraint(nodes, c, env) {
            return Err(format!("precondition[{i}] failed: {c:?}"));
        }
    }
    Ok(())
}

pub fn check_pub_mem_matches_rdata(
    rdata_base: u64,
    rdata: &[u8],
    pub_mem: &BTreeMap<u64, u8>,
) -> Result<(), String> {
    if (rdata_base as u128) + (rdata.len() as u128) > (u64::MAX as u128) + 1 {
        return Err("rdata overflows u64 address space".to_string());
    }
    for (k, &expected) in rdata.iter().enumerate() {
        let addr = rdata_base + (k as u64);
        match pub_mem.get(&addr).copied() {
            Some(actual) if actual == expected => {}
            other => {
                return Err(format!(
                    "pub_mem mismatch at {addr:#x}: expected {expected:#x}, got {other:?}"
                ));
            }
        }
    }
    Ok(())
}

pub fn check_regions_env_valid(
    nodes: &[SymNode],
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    env: &WitnessPubEnv,
) -> Result<(), String> {
    if regions.len() > 255 {
        return Err(format!("regions.len() {} > 255", regions.len()));
    }
    let mut resolved = Vec::with_capacity(regions.len());
    for (i, reg) in regions.iter().enumerate() {
        let b = eval_sym_node(nodes, reg.base_node as usize, env);
        let l = eval_sym_node(nodes, reg.len_node as usize, env);
        if (b as u128) + (l as u128) > (u64::MAX as u128) + 1 {
            return Err(format!("region[{i}] [{b:#x}, +{l:#x}) overflows u64"));
        }
        match reg.kind {
            RegionKind::StackRetAddr { .. } => {
                if l != 8 {
                    return Err(format!("region[{i}] StackRetAddr has len {l} != 8"));
                }
            }
            RegionKind::ImageRdata => {
                if b < rdata_base || (b - rdata_base) as u128 + (l as u128) > (rdata.len() as u128)
                {
                    return Err(format!(
                        "region[{i}] ImageRdata [{b:#x}, +{l:#x}) outside .rdata [{rdata_base:#x}, +{:#x})",
                        rdata.len()
                    ));
                }
                check_pub_mem_matches_rdata(rdata_base, rdata, &env.pub_mem)?;
            }
            _ => {}
        }
        resolved.push((reg.kind, b, l));
    }
    for r1 in 0..resolved.len() {
        for r2 in (r1 + 1)..resolved.len() {
            let (k1, b1, l1) = resolved[r1];
            let (k2, b2, l2) = resolved[r2];
            if !regions_may_overlap_exec(k1, k2) {
                let disjoint = l1 == 0
                    || l2 == 0
                    || (b1 as u128) + (l1 as u128) <= (b2 as u128)
                    || (b2 as u128) + (l2 as u128) <= (b1 as u128);
                if !disjoint {
                    return Err(format!(
                        "regions {r1} ({k1:?} [{b1:#x}, +{l1:#x})) and {r2} ({k2:?} [{b2:#x}, +{l2:#x})) overlap"
                    ));
                }
            }
        }
    }
    Ok(())
}

fn eval_abs_byte(nodes: &[SymNode], ab: AbsByte, env: &WitnessPubEnv) -> WitnessSecByte {
    match ab {
        AbsByte::Secret => WitnessSecByte::Secret,
        AbsByte::Const(v) => WitnessSecByte::Public(v),
        AbsByte::Param(slot) => WitnessSecByte::Param(slot),
        AbsByte::CallerXmm(slot) => WitnessSecByte::CallerXmm(slot),
        AbsByte::PubExpr { node, byte_idx } => {
            let val = eval_sym_node(nodes, node as usize, env);
            WitnessSecByte::Public(((val >> (8 * (byte_idx as usize))) & 0xff) as u8)
        }
    }
}

fn region_kind_is_writable(kind: RegionKind) -> bool {
    matches!(kind, RegionKind::StackFrame | RegionKind::BufferRw)
}

fn range_contains(table: &SecRangeTable, n: u8, off: u64) -> bool {
    let ranges = [
        table.r0, table.r1, table.r2, table.r3, table.r4, table.r5, table.r6, table.r7,
    ];
    for r in ranges.iter().take(n.min(8) as usize) {
        if off >= (r.start as u64) && off < (r.end as u64) {
            return true;
        }
    }
    false
}

fn region_default_byte(
    nodes: &[SymNode],
    reg: &MemRegionSpec,
    off: u64,
    addr: u64,
    env: &WitnessPubEnv,
) -> WitnessSecByte {
    match reg.kind {
        RegionKind::ImageRdata | RegionKind::PublicRo => {
            WitnessSecByte::Public(env.pub_mem.get(&addr).copied().unwrap_or(0))
        }
        RegionKind::StackRetAddr { ret_node } => {
            let ret_val = eval_sym_node(nodes, ret_node as usize, env);
            WitnessSecByte::Public(((ret_val >> (8 * (off as usize))) & 0xff) as u8)
        }
        RegionKind::SecretRo => WitnessSecByte::Secret,
        _ => match reg.default_class {
            RegionDefault::Secret => WitnessSecByte::Secret,
            RegionDefault::PubUnknown => {
                // Public unknown byte: instantiate as concrete Public(0) for the witness.
                WitnessSecByte::Public(0)
            }
            RegionDefault::StridedPubPrefix {
                stride,
                pub_prefix_len,
            } => {
                let s = if stride == 0 { 1 } else { stride as u64 };
                if (off % s) < (pub_prefix_len as u64) {
                    WitnessSecByte::Public(0)
                } else {
                    WitnessSecByte::Secret
                }
            }
            RegionDefault::StridedSecretRanges {
                stride,
                num_ranges,
                ranges,
            } => {
                let s = if stride == 0 { 1 } else { stride as u64 };
                let in_stride = off % s;
                if range_contains(&ranges, num_ranges, in_stride) {
                    WitnessSecByte::Secret
                } else {
                    WitnessSecByte::Public(0)
                }
            }
        },
    }
}

/// Check if an address is covered by a `RegionDefault::Secret`, `StridedPubPrefix`,
/// `StridedSecretRanges` secret slot, or `RegionKind::SecretRo`.
fn region_byte_class_is_secret(reg: &MemRegionSpec, off: u64) -> bool {
    match reg.kind {
        RegionKind::ImageRdata | RegionKind::PublicRo | RegionKind::StackRetAddr { .. } => false,
        RegionKind::SecretRo => true,
        _ => match reg.default_class {
            RegionDefault::Secret => true,
            RegionDefault::PubUnknown => false,
            RegionDefault::StridedPubPrefix {
                stride,
                pub_prefix_len,
            } => {
                let s = if stride == 0 { 1 } else { stride as u64 };
                (off % s) >= (pub_prefix_len as u64)
            }
            RegionDefault::StridedSecretRanges {
                stride,
                num_ranges,
                ranges,
            } => {
                let s = if stride == 0 { 1 } else { stride as u64 };
                range_contains(&ranges, num_ranges, off % s)
            }
        },
    }
}

/// Read an explicit `override` value if one exists for `(region_idx, off)`.
fn lookup_override(overrides: &[TrackedMemByte], region_idx: u8, off: u32) -> Option<AbsByte> {
    for ov in overrides.iter().rev() {
        if ov.region_idx == region_idx && ov.off == off {
            return Some(ov.val);
        }
    }
    None
}

/// Check `spec_inv_slot_active` + `spec_inv_value_ok` for every `RegionValInv` in `region_invs`.
pub fn check_region_invs_hold(
    nodes: &[SymNode],
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    env: &WitnessPubEnv,
    s: &WitnessConcreteState,
) -> Result<(), String> {
    for (idx, inv) in region_invs.iter().enumerate() {
        let reg = regions.get(inv.region_idx as usize).ok_or_else(|| {
            format!(
                "inv[{idx}] references invalid region_idx {}",
                inv.region_idx
            )
        })?;
        let rbase = eval_sym_node(nodes, reg.base_node as usize, env);
        let rlen = eval_sym_node(nodes, reg.len_node as usize, env);
        let w = match inv.kind {
            RegionValInvKind::WordRange { width, .. } => width,
            RegionValInvKind::PtrInRegion { .. } => Width::W64,
        };
        let slot_bytes = eval_width_bytes(w);
        let stride = inv.stride as u64;
        if stride == 0 {
            return Err(format!("inv[{idx}] has stride 0"));
        }
        let start = inv.start_off as u64;
        let end = (inv.end_off as u64).min(rlen);
        let mut off = start + (inv.field_off as u64);
        while off + slot_bytes <= end {
            let mut word = 0u64;
            for k in 0..slot_bytes {
                let b = s.mem.get(&(rbase + off + k)).copied().unwrap_or(0);
                word |= (b as u64) << (8 * k);
            }
            match inv.kind {
                RegionValInvKind::WordRange { lo, hi, .. } => {
                    if word < lo || word > hi {
                        return Err(format!(
                            "inv[{idx}] WordRange failed at r{} +{off:#x}: {word:#x} not in [{lo:#x}, {hi:#x}]",
                            inv.region_idx
                        ));
                    }
                }
                RegionValInvKind::PtrInRegion {
                    target_region,
                    min_rem_len,
                    ..
                } => {
                    let treg = regions.get(target_region as usize).ok_or_else(|| {
                        format!("inv[{idx}] PtrInRegion invalid target_region {target_region}")
                    })?;
                    let tbase = eval_sym_node(nodes, treg.base_node as usize, env);
                    let tlen = eval_sym_node(nodes, treg.len_node as usize, env);
                    if word < tbase
                        || (word as u128) + (min_rem_len as u128) > (tbase as u128) + (tlen as u128)
                    {
                        return Err(format!(
                            "inv[{idx}] PtrInRegion failed at r{} +{off:#x}: ptr={word:#x}, target=[{tbase:#x}, +{tlen:#x}), min_rem={min_rem_len:#x}",
                            inv.region_idx
                        ));
                    }
                }
            }
            off += stride;
        }
    }
    Ok(())
}

/// Count overlapping `WordRange` invariant pairs (e.g. `W64` + `W32` covering the same offset).
fn count_overlapping_word_ranges(invs: &[RegionValInv]) -> usize {
    let mut pairs = 0usize;
    for i in 0..invs.len() {
        let RegionValInvKind::WordRange { .. } = invs[i].kind else {
            continue;
        };
        for j in (i + 1)..invs.len() {
            let RegionValInvKind::WordRange { .. } = invs[j].kind else {
                continue;
            };
            if invs[i].region_idx == invs[j].region_idx
                && invs[i].start_off < invs[j].end_off
                && invs[j].start_off < invs[i].end_off
            {
                pairs += 1;
            }
        }
    }
    pairs
}

/// Construct a concrete witness `(env, s0)` for a `SteadyStateLayout` emitted by
/// `build_steady_state_layout` (or `build_secrecy_steady_state_layout`) and verify every
/// clause of `spec_h_boot_1`.
pub fn build_and_verify_h_boot_1_witness(
    layout: &OwnedSteadyStateLayout,
    rdata_base: u64,
    rdata: &[u8],
) -> Result<LayoutWitnessReport, String> {
    let (report, _) = build_and_verify_layout_pair_internal(layout, rdata_base, rdata, false)?;
    Ok(report)
}

/// Construct a concrete secret-differing witness pair `(env, s1, s2)` for a
/// `SteadyStateLayout` emitted by `build_secrecy_steady_state_layout` and verify every
/// clause of `spec_h_boot_1_m3_pair`, including non-zero differing secret bytes across
/// `SecretRo`, `StackFrame`, and `StridedSecretRanges`.
pub fn build_and_verify_h_boot_1_secrecy_pair_witness(
    layout: &OwnedSteadyStateLayout,
    rdata_base: u64,
    rdata: &[u8],
) -> Result<LayoutWitnessReport, String> {
    let (report, _) = build_and_verify_layout_pair_internal(layout, rdata_base, rdata, true)?;
    if report.secret_diff_bytes == 0 {
        return Err("M3 pair witness had 0 differing secret bytes".to_string());
    }
    Ok(report)
}

/// Verify a post-synthesis `OwnedSteadyStateLayout` (e.g. after `verify-m2`/`verify-m3`
/// populates `target_len_bound_step` and interns proof-helper nodes) against `spec_h_boot_1`
/// (`is_m3 == false`) or `spec_h_boot_1_m3_pair` (`is_m3 == true`).
pub fn verify_post_synthesis_layout_witness(
    layout: &OwnedSteadyStateLayout,
    rdata_base: u64,
    rdata: &[u8],
    is_m3: bool,
) -> Result<LayoutWitnessReport, String> {
    if is_m3 {
        build_and_verify_h_boot_1_secrecy_pair_witness(layout, rdata_base, rdata)
    } else {
        build_and_verify_h_boot_1_witness(layout, rdata_base, rdata)
    }
}

fn build_and_verify_layout_pair_internal(
    layout: &OwnedSteadyStateLayout,
    rdata_base: u64,
    rdata: &[u8],
    check_pair_secret_diff: bool,
) -> Result<
    (
        LayoutWitnessReport,
        (WitnessConcreteState, WitnessConcreteState),
    ),
    String,
> {
    if layout.stack_top < STACK_512K {
        return Err(format!(
            "stack_top {:#x} < 512 KiB ({:#x})",
            layout.stack_top, STACK_512K
        ));
    }
    let stack_lo = layout.stack_top - STACK_512K;

    // 1. Build shared `WitnessPubEnv` matching `.rdata` byte-for-byte.
    let mut pub_mem = BTreeMap::new();
    for (k, &b) in rdata.iter().enumerate() {
        pub_mem.insert(rdata_base + (k as u64), b);
    }
    populate_fixed_public_ro_caps(&layout.func_nodes, &layout.regions, &mut pub_mem);
    let env = WitnessPubEnv {
        vars: vec![0u64; layout.num_func_vars as usize],
        pub_mem,
    };

    check_pub_mem_matches_rdata(rdata_base, rdata, &env.pub_mem)?;
    check_all_constraints_hold(&layout.func_nodes, &layout.preconditions, &env)?;
    check_regions_env_valid(&layout.func_nodes, &layout.regions, rdata_base, rdata, &env)?;

    // 2. Check the 128 B ISR stack headroom gap below `regions[0]` (`StackFrame`).
    if layout.regions.is_empty() || layout.regions[0].kind != RegionKind::StackFrame {
        return Err("expected layout.regions[0] to be RegionKind::StackFrame".to_string());
    }
    let r0_base = eval_sym_node(
        &layout.func_nodes,
        layout.regions[0].base_node as usize,
        &env,
    );
    if r0_base < stack_lo {
        return Err(format!(
            "StackFrame base {r0_base:#x} < stack_lo {stack_lo:#x}"
        ));
    }
    let isr_gap_bytes = r0_base - stack_lo;
    if isr_gap_bytes < ISR_GAP_MIN_BYTES {
        return Err(format!(
            "ISR gap {isr_gap_bytes} B < required {ISR_GAP_MIN_BYTES} B (stack_lo={stack_lo:#x}, r0_base={r0_base:#x})"
        ));
    }

    // 3. Instantiate real permission sets for every region from `layout.regions`.
    let mut rel_writable_intervals: Vec<(u64, u64)> = Vec::new();
    let mut rel_readable_intervals: Vec<(u64, u64)> = Vec::new();
    let mut mem_readable: BTreeSet<u64> = BTreeSet::new();
    let mut mem_writable: BTreeSet<u64> = BTreeSet::new();
    let mut mem_sink: BTreeSet<u64> = BTreeSet::new();
    let mut mem_dma: BTreeSet<u64> = BTreeSet::new();
    let mut stack_ret_addr_ro_in_rel_rw_in_s = false;

    let mut mem1: BTreeMap<u64, u8> = BTreeMap::new();
    let mut mem2: BTreeMap<u64, u8> = BTreeMap::new();
    let mut secret_ro_diff_bytes = 0usize;
    let mut stack_frame_diff_bytes = 0usize;
    let mut strided_secret_diff_bytes = 0usize;
    let mut secret_diff_bytes = 0usize;

    // Collect `entry_overrides` bytes per `(region_idx, off)`.
    let mut override_map: BTreeMap<(u8, u32), AbsByte> = BTreeMap::new();
    for ov in &layout.entry_overrides {
        override_map.insert((ov.region_idx, ov.off), ov.val);
    }

    // Populate region-by-region concrete witness values (exact for overrides, full .rdata,
    // StackRetAddr, and sampled/all secret bytes where `s1 != s2`).
    let mut ret_addr_checked = false;
    for (ri, reg) in layout.regions.iter().enumerate() {
        let base = eval_sym_node(&layout.func_nodes, reg.base_node as usize, &env);
        let len = eval_sym_node(&layout.func_nodes, reg.len_node as usize, &env);
        if len > 0 {
            rel_readable_intervals.push((base, base + len));
            let is_w = region_kind_is_writable(reg.kind);
            if is_w {
                rel_writable_intervals.push((base, base + len));
            }
            for k in 0..len {
                let addr = base + k;
                mem_readable.insert(addr);
                if is_w {
                    mem_writable.insert(addr);
                }
                if reg.is_sink {
                    mem_sink.insert(addr);
                }
                if reg.is_dma {
                    mem_dma.insert(addr);
                }
            }
        }
        match reg.kind {
            RegionKind::StackRetAddr { ret_node } => {
                // Must be read-only in `rel`, and inside writable 512 KiB stack in `s0`/`s1`/`s2`!
                let ret_val = eval_sym_node(&layout.func_nodes, ret_node as usize, &env);
                if region_kind_is_writable(reg.kind) {
                    return Err("StackRetAddr must be read-only in rel".to_string());
                }
                if base < stack_lo || base + len > layout.stack_top {
                    return Err(format!(
                        "StackRetAddr [{base:#x}, +{len}) outside 512 KiB stack [{stack_lo:#x}, {:#x})",
                        layout.stack_top
                    ));
                }
                for k in 0..8u64 {
                    let b = ((ret_val >> (8 * k)) & 0xff) as u8;
                    mem1.insert(base + k, b);
                    mem2.insert(base + k, b);
                }
                stack_ret_addr_ro_in_rel_rw_in_s = true;
                ret_addr_checked = true;
            }
            RegionKind::SecretRo => {
                for k in 0..len {
                    let b1 = 0x5au8;
                    let b2 = if check_pair_secret_diff {
                        0xa5u8
                    } else {
                        0x5au8
                    };
                    mem1.insert(base + k, b1);
                    mem2.insert(base + k, b2);
                    if b1 != b2 {
                        secret_ro_diff_bytes += 1;
                        secret_diff_bytes += 1;
                    }
                }
            }
            RegionKind::ImageRdata => {
                // Populate and verify the FULL `.rdata` region against `env.pub_mem`.
                for k in 0..len {
                    let addr = base + k;
                    let b = env.pub_mem.get(&addr).copied().ok_or_else(|| {
                        format!("ImageRdata byte missing from pub_mem at {addr:#x}")
                    })?;
                    mem1.insert(addr, b);
                    mem2.insert(addr, b);
                }
            }
            RegionKind::PublicRo => {
                for k in 0..len {
                    let addr = base + k;
                    let b = env.pub_mem.get(&addr).copied().unwrap_or(0);
                    mem1.insert(addr, b);
                    mem2.insert(addr, b);
                }
            }
            RegionKind::StackFrame => {
                if check_pair_secret_diff && matches!(reg.default_class, RegionDefault::Secret) {
                    // Record concrete differing secret witness bytes at the top & bottom of StackFrame
                    // (and every non-overridden entry byte covered by `entry_overrides`).
                    for k in [0u64, 1, 2, 3, len.saturating_sub(16), len.saturating_sub(8)] {
                        if k < len && !override_map.contains_key(&(ri as u8, k as u32)) {
                            mem1.insert(base + k, 0x5au8);
                            mem2.insert(base + k, 0xa5u8);
                            stack_frame_diff_bytes += 1;
                            secret_diff_bytes += 1;
                        }
                    }
                }
            }
            _ => {
                if check_pair_secret_diff {
                    match reg.default_class {
                        RegionDefault::Secret => {
                            if len > 0 && !override_map.contains_key(&(ri as u8, 0)) {
                                mem1.insert(base, 0x5au8);
                                mem2.insert(base, 0xa5u8);
                                secret_diff_bytes += 1;
                            }
                        }
                        RegionDefault::StridedSecretRanges {
                            stride,
                            num_ranges,
                            ranges,
                        } => {
                            if num_ranges > 0 {
                                let r0 = ranges.r0;
                                let off = r0.start as u64;
                                if off < len
                                    && off < (stride as u64)
                                    && !override_map.contains_key(&(ri as u8, off as u32))
                                {
                                    mem1.insert(base + off, 0x5au8);
                                    mem2.insert(base + off, 0xa5u8);
                                    strided_secret_diff_bytes += 1;
                                    secret_diff_bytes += 1;
                                }
                            }
                        }
                        RegionDefault::StridedPubPrefix {
                            stride,
                            pub_prefix_len,
                        } => {
                            let off = pub_prefix_len as u64;
                            if off < len
                                && off < (stride as u64)
                                && !override_map.contains_key(&(ri as u8, off as u32))
                            {
                                mem1.insert(base + off, 0x5au8);
                                mem2.insert(base + off, 0xa5u8);
                                strided_secret_diff_bytes += 1;
                                secret_diff_bytes += 1;
                            }
                        }
                        RegionDefault::PubUnknown => {}
                    }
                }
            }
        }
    }
    if !ret_addr_checked {
        return Err("missing StackRetAddr region in layout".to_string());
    }

    // Apply all `entry_overrides` cleanly (shared between `s1` and `s2`).
    for (&(ridx, off), &val) in &override_map {
        let reg = &layout.regions[ridx as usize];
        let base = eval_sym_node(&layout.func_nodes, reg.base_node as usize, &env);
        let addr = base + (off as u64);
        match eval_abs_byte(&layout.func_nodes, val, &env) {
            WitnessSecByte::Public(v) => {
                mem1.insert(addr, v);
                mem2.insert(addr, v);
            }
            WitnessSecByte::Param(_) | WitnessSecByte::CallerXmm(_) => {
                mem1.insert(addr, 0x11);
                mem2.insert(addr, 0x11);
            }
            WitnessSecByte::Secret => {
                mem1.insert(addr, 0x5a);
                mem2.insert(addr, if check_pair_secret_diff { 0xa5 } else { 0x5a });
            }
        }
    }

    // 4. Solve and populate every `RegionValInv` slot, intersecting overlapping
    //    `WordRange` bounds both at identical `(region_idx, off)` tuples and across
    //    partially overlapping byte intervals `[off, off + width)`.
    let mut num_ptr_invs = 0usize;
    let mut num_word_range_invs = 0usize;
    let mut word_bounds: BTreeMap<(u8, u64), (u64, u64, Width)> = BTreeMap::new();
    let mut word_spans: Vec<(u8, u64, u64, u64, u64)> = Vec::new();
    for inv in &layout.region_invs {
        let reg = &layout.regions[inv.region_idx as usize];
        let rbase = eval_sym_node(&layout.func_nodes, reg.base_node as usize, &env);
        let rlen = eval_sym_node(&layout.func_nodes, reg.len_node as usize, &env);
        match inv.kind {
            RegionValInvKind::WordRange { width, lo, hi } => {
                num_word_range_invs += 1;
                let slot_bytes = eval_width_bytes(width);
                let mut off = (inv.start_off as u64) + (inv.field_off as u64);
                let end = (inv.end_off as u64).min(rlen);
                while off + slot_bytes <= end {
                    // Track full byte interval `[off, off + slot_bytes)` for partial-overlap checks.
                    word_spans.push((inv.region_idx, off, off + slot_bytes, lo, hi));
                    let entry =
                        word_bounds
                            .entry((inv.region_idx, off))
                            .or_insert((0, u64::MAX, width));
                    entry.0 = entry.0.max(lo);
                    entry.1 = entry.1.min(hi);
                    if eval_width_bytes(width) > eval_width_bytes(entry.2) {
                        entry.2 = width;
                    }
                    if entry.0 > entry.1 {
                        return Err(format!(
                            "unsatisfiable overlapping WordRange on r{} +{off:#x}: [{:#x}, {:#x}]",
                            inv.region_idx, entry.0, entry.1
                        ));
                    }
                    off += inv.stride as u64;
                }
            }
            RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_len,
                ..
            } => {
                num_ptr_invs += 1;
                let treg = &layout.regions[target_region as usize];
                let tbase = eval_sym_node(&layout.func_nodes, treg.base_node as usize, &env);
                let tlen = eval_sym_node(&layout.func_nodes, treg.len_node as usize, &env);
                if min_rem_len > tlen {
                    return Err(format!(
                        "unsatisfiable PtrInRegion: min_rem_len {min_rem_len:#x} > target len {tlen:#x}"
                    ));
                }
                let mut off = (inv.start_off as u64) + (inv.field_off as u64);
                let end = (inv.end_off as u64).min(rlen);
                while off + 8 <= end {
                    for k in 0..8u64 {
                        let b = ((tbase >> (8 * k)) & 0xff) as u8;
                        mem1.insert(rbase + off + k, b);
                        mem2.insert(rbase + off + k, b);
                    }
                    off += inv.stride as u64;
                }
            }
        }
    }
    // Check byte-interval overlaps between `WordRange` entries at distinct start offsets.
    for i in 0..word_spans.len() {
        let (r1, s1, e1, _lo1, _hi1) = word_spans[i];
        for &(r2, s2, e2, _lo2, _hi2) in &word_spans[(i + 1)..] {
            if r1 == r2 && s1 != s2 && s1 < e2 && s2 < e1 {
                return Err(format!(
                    "partially overlapping WordRange byte intervals on r{r1}: [{s1:#x}, {e1:#x}) and [{s2:#x}, {e2:#x})"
                ));
            }
        }
    }
    for (&(ridx, off), &(lo, _hi, width)) in &word_bounds {
        let rbase = eval_sym_node(
            &layout.func_nodes,
            layout.regions[ridx as usize].base_node as usize,
            &env,
        );
        let chosen = lo;
        let bytes = eval_width_bytes(width);
        for k in 0..bytes {
            let b = ((chosen >> (8 * k)) & 0xff) as u8;
            mem1.insert(rbase + off + k, b);
            mem2.insert(rbase + off + k, b);
        }
    }

    // 5. Build concrete entry register states & flags satisfying `entry_core`.
    let mut regs1 = [0x5au8; 128];
    let mut regs2 = if check_pair_secret_diff {
        [0xa5u8; 128]
    } else {
        [0x5au8; 128]
    };
    let param_env1 = [0x11u8; 288];
    let param_env2 = [0x11u8; 288];
    for i in 0..128 {
        let sb = eval_abs_byte(&layout.func_nodes, layout.entry_core.regs[i], &env);
        match sb {
            WitnessSecByte::Public(v) => {
                regs1[i] = v;
                regs2[i] = v;
            }
            WitnessSecByte::Param(_) | WitnessSecByte::CallerXmm(_) => {
                regs1[i] = 0x11;
                regs2[i] = 0x11;
            }
            WitnessSecByte::Secret => {}
        }
        if !sb.matches(&param_env1, regs1[i]) || !sb.matches(&param_env2, regs2[i]) {
            return Err(format!("entry register byte[{i}] failed rel_matches"));
        }
    }
    let flags = ArchFlags {
        cf: false,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: false,
        df: false,
    };
    if !flags_match_with_env(&layout.func_nodes, layout.entry_core.flags, flags, &env) {
        return Err("entry flags unsatisfied by default false flags".to_string());
    }
    if flags.df {
        return Err("spec_h_boot_1 requires !s0.flags.df".to_string());
    }

    // 6. Verify `rel_matches_perm_superset` permission property for the 512 KiB stack:
    //    every byte writable in `rel` is distinct from `StackRetAddr` (which is RO in `rel`),
    //    and `s1`/`s2` grant RW (not sink) to all `[stack_top - 512 KiB, stack_top)`.
    for &(lo, hi) in &rel_writable_intervals {
        for (ri, reg) in layout.regions.iter().enumerate() {
            if matches!(reg.kind, RegionKind::StackRetAddr { .. }) {
                let rb = eval_sym_node(&layout.func_nodes, reg.base_node as usize, &env);
                let rl = eval_sym_node(&layout.func_nodes, reg.len_node as usize, &env);
                if lo < rb + rl && rb < hi {
                    return Err(format!(
                        "rel writable interval [{lo:#x}, {hi:#x}) overlaps StackRetAddr region[{ri}]"
                    ));
                }
            }
        }
    }
    // Expand concrete state `s1`/`s2` permissions to cover the full 512 KiB stack (RW, !sink).
    for addr in stack_lo..layout.stack_top {
        if mem_sink.contains(&addr) {
            return Err(format!(
                "stack byte {addr:#x} in [{stack_lo:#x}, {:#x}) marked as sink",
                layout.stack_top
            ));
        }
        mem_readable.insert(addr);
        mem_writable.insert(addr);
    }
    for &(lo, hi) in &rel_readable_intervals {
        if lo < hi && (!mem_readable.contains(&lo) || !mem_readable.contains(&(hi - 1))) {
            return Err(format!(
                "readable interval [{lo:#x}, {hi:#x}) missing from concrete mem_readable"
            ));
        }
    }

    let s1 = WitnessConcreteState {
        rip: layout.run_network_rip,
        irq_handler_rip: layout.isr_entry_rip,
        regs: regs1,
        ymm: [0u8; 512],
        flags,
        if_flag: false,
        mem_readable: mem_readable.clone(),
        mem_writable: mem_writable.clone(),
        mem_sink: mem_sink.clone(),
        mem_dma: mem_dma.clone(),
        mem: mem1,
    };
    let s2 = WitnessConcreteState {
        rip: layout.run_network_rip,
        irq_handler_rip: layout.isr_entry_rip,
        regs: regs2,
        ymm: [0u8; 512],
        flags,
        if_flag: false,
        mem_readable,
        mem_writable,
        mem_sink,
        mem_dma,
        mem: mem2,
    };

    // 7. Final read-only verification pass after step 4 mutates `mem1`/`mem2`:
    //    (a) Verify ALL `entry_overrides` still hold in both `s1` and `s2`.
    for ov in &layout.entry_overrides {
        let reg = &layout.regions[ov.region_idx as usize];
        let base = eval_sym_node(&layout.func_nodes, reg.base_node as usize, &env);
        let addr = base + (ov.off as u64);
        let sb = eval_abs_byte(&layout.func_nodes, ov.val, &env);
        let b1 = s1.mem.get(&addr).copied().ok_or_else(|| {
            format!(
                "final check: missing s1 byte for entry_override r{} +{:#x} ({addr:#x})",
                ov.region_idx, ov.off
            )
        })?;
        let b2 = s2.mem.get(&addr).copied().ok_or_else(|| {
            format!(
                "final check: missing s2 byte for entry_override r{} +{:#x} ({addr:#x})",
                ov.region_idx, ov.off
            )
        })?;
        if !sb.matches(&param_env1, b1) || !sb.matches(&param_env2, b2) {
            return Err(format!(
                "final check: entry_override r{} +{:#x} ({addr:#x}) violated after RegionValInv write (sb={sb:?}, s1={b1:#x}, s2={b2:#x})",
                ov.region_idx, ov.off
            ));
        }
    }
    //    (b) Verify ALL `ImageRdata` bytes match `env.pub_mem` in both `s1` and `s2`.
    for reg in &layout.regions {
        if matches!(reg.kind, RegionKind::ImageRdata) {
            let base = eval_sym_node(&layout.func_nodes, reg.base_node as usize, &env);
            let len = eval_sym_node(&layout.func_nodes, reg.len_node as usize, &env);
            for k in 0..len {
                let addr = base + k;
                let expected = env.pub_mem[&addr];
                if s1.mem.get(&addr).copied() != Some(expected)
                    || s2.mem.get(&addr).copied() != Some(expected)
                {
                    return Err(format!(
                        "final check: ImageRdata byte mismatch at {addr:#x} (expected {expected:#x})"
                    ));
                }
            }
        }
    }
    //    (c) Independently check ALL `RegionValInv`s on both `s1` and `s2`.
    check_region_invs_hold(
        &layout.func_nodes,
        &layout.regions,
        &layout.region_invs,
        &env,
        &s1,
    )?;
    check_region_invs_hold(
        &layout.func_nodes,
        &layout.regions,
        &layout.region_invs,
        &env,
        &s2,
    )?;

    let overlapping_word_range_pairs = count_overlapping_word_ranges(&layout.region_invs);
    Ok((
        LayoutWitnessReport {
            num_regions: layout.regions.len(),
            num_preconditions: layout.preconditions.len(),
            num_region_invs: layout.region_invs.len(),
            num_ptr_invs,
            num_word_range_invs,
            overlapping_word_range_pairs,
            isr_gap_bytes,
            stack_ret_addr_ro_in_rel_rw_in_s,
            secret_diff_bytes,
            secret_ro_diff_bytes,
            stack_frame_diff_bytes,
            strided_secret_diff_bytes,
        },
        (s1, s2),
    ))
}

// ============================================================================
// Deliverable #2: M1 Entry Witness & Concrete Execution to `sentinel_rip`
// ============================================================================

/// Read a concrete register value according to `Width` and `has_rex`.
pub fn read_reg_concrete(regs: &[u8; 128], reg: u8, w: Width, has_rex: bool) -> u64 {
    if w == Width::W8 && !has_rex && (4..8).contains(&reg) {
        return regs[((reg - 4) as usize) * 8 + 1] as u64;
    }
    let bytes = eval_width_bytes(w) as usize;
    let base = (reg as usize) * 8;
    let mut val = 0u64;
    for k in 0..bytes {
        val |= (regs[base + k] as u64) << (8 * k);
    }
    val
}

/// Write a concrete register value according to `Width` and `has_rex` (W32 zero-extends to 64).
pub fn write_reg_concrete(regs: &mut [u8; 128], reg: u8, w: Width, has_rex: bool, val: u64) {
    if w == Width::W8 && !has_rex && (4..8).contains(&reg) {
        regs[((reg - 4) as usize) * 8 + 1] = val as u8;
        return;
    }
    let base = (reg as usize) * 8;
    let bytes = eval_width_bytes(w) as usize;
    if w == Width::W32 {
        for k in 0..8 {
            regs[base + k] = ((val >> (8 * k)) & 0xff) as u8;
        }
        for k in 4..8 {
            regs[base + k] = 0;
        }
    } else {
        for k in 0..bytes {
            regs[base + k] = ((val >> (8 * k)) & 0xff) as u8;
        }
    }
}

fn eval_addr_concrete(s: &WitnessConcreteState, addr: MemAddr, fallthrough: u64) -> u64 {
    let base = if addr.rip_rel {
        fallthrough
    } else {
        match addr.base {
            Some(r) => read_reg_concrete(&s.regs, r, Width::W64, true),
            None => 0,
        }
    };
    let index = match addr.index {
        Some((r, scale)) => {
            read_reg_concrete(&s.regs, r, Width::W64, true).wrapping_mul(scale as u64)
        }
        None => 0,
    };
    base.wrapping_add(index).wrapping_add(addr.disp as u64)
}

fn read_mem_concrete(s: &WitnessConcreteState, ea: u64, w: Width) -> Result<u64, String> {
    let bytes = eval_width_bytes(w);
    let mut val = 0u64;
    for k in 0..bytes {
        let a = ea.wrapping_add(k);
        if !s.mem_readable.contains(&a) {
            return Err(format!("read fault at {a:#x} (rip={:#x})", s.rip));
        }
        let b = s.mem.get(&a).copied().unwrap_or(0);
        val |= (b as u64) << (8 * k);
    }
    Ok(val)
}

fn write_mem_concrete(
    s: &mut WitnessConcreteState,
    ea: u64,
    w: Width,
    val: u64,
) -> Result<(), String> {
    let bytes = eval_width_bytes(w);
    for k in 0..bytes {
        let a = ea.wrapping_add(k);
        if !s.mem_writable.contains(&a) {
            return Err(format!("write fault at {a:#x} (rip={:#x})", s.rip));
        }
        s.mem.insert(a, ((val >> (8 * k)) & 0xff) as u8);
    }
    Ok(())
}

fn resolve_rm_concrete(s: &WitnessConcreteState, rm: RegOrMem, fallthrough: u64) -> DstLoc {
    match rm {
        RegOrMem::Reg(r) => DstLoc::RegLoc(r),
        RegOrMem::Mem(addr) => DstLoc::MemLoc(eval_addr_concrete(s, addr, fallthrough)),
    }
}

fn read_loc_concrete(
    s: &WitnessConcreteState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
) -> Result<u64, String> {
    match loc {
        DstLoc::RegLoc(r) => Ok(read_reg_concrete(&s.regs, r, w, has_rex)),
        DstLoc::MemLoc(ea) => read_mem_concrete(s, ea, w),
    }
}

fn write_loc_concrete(
    s: &mut WitnessConcreteState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
    val: u64,
) -> Result<(), String> {
    match loc {
        DstLoc::RegLoc(r) => {
            write_reg_concrete(&mut s.regs, r, w, has_rex, val);
            Ok(())
        }
        DstLoc::MemLoc(ea) => write_mem_concrete(s, ea, w, val),
    }
}

fn read_operand_concrete(
    s: &WitnessConcreteState,
    op: Operand,
    w: Width,
    has_rex: bool,
    fallthrough: u64,
) -> Result<u64, String> {
    match op {
        Operand::Reg(r) => Ok(read_reg_concrete(&s.regs, r, w, has_rex)),
        Operand::Imm(imm) => Ok(imm & width_mask(w)),
        Operand::Mem(addr) => {
            let ea = eval_addr_concrete(s, addr, fallthrough);
            read_mem_concrete(s, ea, w)
        }
    }
}

/// Execute `pe.text` from `s.rip` until `s.rip == stop_rip`, returning the number of steps taken.
pub fn exec_concrete_until(
    pe: &PeSections,
    s: &mut WitnessConcreteState,
    stop_rip: u64,
    max_steps: usize,
) -> Result<usize, String> {
    let mut steps = 0usize;
    while s.rip != stop_rip {
        if steps >= max_steps {
            return Err(format!(
                "step budget exceeded ({max_steps}) at rip={:#x} waiting for {stop_rip:#x}",
                s.rip
            ));
        }
        let off = s
            .rip
            .checked_sub(pe.code_base)
            .ok_or_else(|| format!("rip {:#x} below code_base {:#x}", s.rip, pe.code_base))?
            as usize;
        if off >= pe.code.len() {
            return Err(format!("rip {:#x} out of .text bounds", s.rip));
        }
        let (inst, len) = decode_x86_64(&pe.code, off, s.rip)
            .ok_or_else(|| format!("failed to decode instruction at rip={:#x}", s.rip))?;
        let fallthrough = s.rip.wrapping_add(len as u64);
        match inst {
            X86Inst::Nop | X86Inst::Lfence => s.rip = fallthrough,
            X86Inst::Cld => {
                s.flags.df = false;
                s.rip = fallthrough;
            }
            X86Inst::Std => {
                s.flags.df = true;
                s.rip = fallthrough;
            }
            X86Inst::Mov {
                width,
                has_rex,
                dst,
                src_op,
            } => {
                let loc = resolve_rm_concrete(s, dst, fallthrough);
                let val = read_operand_concrete(s, src_op, width, has_rex, fallthrough)?;
                write_loc_concrete(s, loc, width, has_rex, val)?;
                s.rip = fallthrough;
            }
            X86Inst::Movzx {
                dst_width,
                src_width,
                src_has_rex,
                dst_reg,
                src,
            } => {
                let loc = resolve_rm_concrete(s, src, fallthrough);
                let val =
                    read_loc_concrete(s, loc, src_width, src_has_rex)? & width_mask(src_width);
                write_reg_concrete(&mut s.regs, dst_reg, dst_width, true, val);
                s.rip = fallthrough;
            }
            X86Inst::Movsx {
                dst_width,
                src_width,
                src_has_rex,
                dst_reg,
                src,
            } => {
                let loc = resolve_rm_concrete(s, src, fallthrough);
                let val = read_loc_concrete(s, loc, src_width, src_has_rex)?;
                let sval = sign_extend_val(val, src_width, dst_width);
                write_reg_concrete(&mut s.regs, dst_reg, dst_width, true, sval);
                s.rip = fallthrough;
            }
            X86Inst::Cdqe { width } => {
                let src_w = match width {
                    Width::W16 => Width::W8,
                    Width::W32 => Width::W16,
                    _ => Width::W32,
                };
                let val = read_reg_concrete(&s.regs, 0, src_w, true);
                let sval = sign_extend_val(val, src_w, width);
                write_reg_concrete(&mut s.regs, 0, width, true, sval);
                s.rip = fallthrough;
            }
            X86Inst::Cqo { width } => {
                let val = read_reg_concrete(&s.regs, 0, width, true);
                let sign_bit = match width {
                    Width::W16 => 1u64 << 15,
                    Width::W32 => 1u64 << 31,
                    _ => 1u64 << 63,
                };
                let fill = if (val & sign_bit) != 0 {
                    width_mask(width)
                } else {
                    0
                };
                write_reg_concrete(&mut s.regs, 2, width, true, fill);
                s.rip = fallthrough;
            }
            X86Inst::Lea {
                width,
                dst_reg,
                addr,
            } => {
                let ea = eval_addr_concrete(s, addr, fallthrough) & width_mask(width);
                write_reg_concrete(&mut s.regs, dst_reg, width, true, ea);
                s.rip = fallthrough;
            }
            X86Inst::AluBin {
                bin_op,
                width,
                has_rex,
                dst,
                src_op,
            } => {
                let loc = resolve_rm_concrete(s, dst, fallthrough);
                let a = read_loc_concrete(s, loc, width, has_rex)?;
                let b = read_operand_concrete(s, src_op, width, has_rex, fallthrough)?;
                let (res, f_out) = compute_alu(bin_op, width, a, b, s.flags.cf, s.flags.df);
                if !matches!(bin_op, AluOp::Cmp | AluOp::Test) {
                    write_loc_concrete(s, loc, width, has_rex, res)?;
                }
                s.flags = f_out;
                s.rip = fallthrough;
            }
            X86Inst::AluUnary {
                un_op,
                width,
                has_rex,
                dst,
            } => {
                let loc = resolve_rm_concrete(s, dst, fallthrough);
                let a = read_loc_concrete(s, loc, width, has_rex)?;
                let (res, f_out) = compute_unary(un_op, width, a, s.flags);
                write_loc_concrete(s, loc, width, has_rex, res)?;
                s.flags = f_out;
                s.rip = fallthrough;
            }
            X86Inst::Shift {
                sh_op,
                width,
                has_rex,
                dst,
                count,
            } => {
                let loc = resolve_rm_concrete(s, dst, fallthrough);
                let a = read_loc_concrete(s, loc, width, has_rex)?;
                let cnt = match count {
                    ShiftCount::Imm(c) => c,
                    ShiftCount::Cl => read_reg_concrete(&s.regs, 1, Width::W8, true) as u8,
                };
                let (res, f_out) = compute_shift(sh_op, width, a, cnt, s.flags);
                write_loc_concrete(s, loc, width, has_rex, res)?;
                s.flags = f_out;
                s.rip = fallthrough;
            }
            X86Inst::DoubleShift {
                left,
                width,
                dst,
                src_reg,
                count,
            } => {
                let loc = resolve_rm_concrete(s, dst, fallthrough);
                let a = read_loc_concrete(s, loc, width, true)?;
                let b = read_reg_concrete(&s.regs, src_reg, width, true);
                let cnt = match count {
                    ShiftCount::Imm(c) => c,
                    ShiftCount::Cl => read_reg_concrete(&s.regs, 1, Width::W8, true) as u8,
                };
                let (res, f_out) = compute_double_shift(left, width, a, b, cnt, s.flags);
                write_loc_concrete(s, loc, width, true, res)?;
                s.flags = f_out;
                s.rip = fallthrough;
            }
            X86Inst::BitTest {
                set_bit,
                width,
                base,
                bit_off,
            } => {
                let loc = resolve_rm_concrete(s, base, fallthrough);
                let off = read_operand_concrete(s, bit_off, width, true, fallthrough)?;
                let bits = eval_width_bytes(width) * 8;
                let idx = off % bits;
                let v = read_loc_concrete(s, loc, width, true)?;
                s.flags.cf = ((v >> idx) & 1) != 0;
                if set_bit {
                    write_loc_concrete(s, loc, width, true, v | (1u64 << idx))?;
                }
                s.rip = fallthrough;
            }
            X86Inst::Mul {
                signed,
                width,
                form,
            } => match form {
                MulForm::OneOp { src } => {
                    let loc = resolve_rm_concrete(s, src, fallthrough);
                    let a = read_reg_concrete(&s.regs, 0, width, true);
                    let b = read_loc_concrete(s, loc, width, true)?;
                    let (lo, hi, ovf) = compute_mul128(signed, width, a, b);
                    if width == Width::W8 {
                        write_reg_concrete(&mut s.regs, 0, Width::W16, true, lo | (hi << 8));
                    } else {
                        write_reg_concrete(&mut s.regs, 0, width, true, lo);
                        write_reg_concrete(&mut s.regs, 2, width, true, hi);
                    }
                    s.flags.cf = ovf;
                    s.flags.of = ovf;
                    s.rip = fallthrough;
                }
                MulForm::TwoOp { dst_reg, src } => {
                    let loc = resolve_rm_concrete(s, src, fallthrough);
                    let a = read_reg_concrete(&s.regs, dst_reg, width, true);
                    let b = read_loc_concrete(s, loc, width, true)?;
                    let (lo, _hi, ovf) = compute_mul128(true, width, a, b);
                    write_reg_concrete(&mut s.regs, dst_reg, width, true, lo);
                    s.flags.cf = ovf;
                    s.flags.of = ovf;
                    s.rip = fallthrough;
                }
                MulForm::ThreeOp { dst_reg, src, imm } => {
                    let loc = resolve_rm_concrete(s, src, fallthrough);
                    let a = read_loc_concrete(s, loc, width, true)?;
                    let b = imm & width_mask(width);
                    let (lo, _hi, ovf) = compute_mul128(true, width, a, b);
                    write_reg_concrete(&mut s.regs, dst_reg, width, true, lo);
                    s.flags.cf = ovf;
                    s.flags.of = ovf;
                    s.rip = fallthrough;
                }
            },
            X86Inst::Div { signed, width, src } => {
                let loc = resolve_rm_concrete(s, src, fallthrough);
                let d = read_loc_concrete(s, loc, width, true)?;
                let (hi, lo) = if width == Width::W8 {
                    let ax = read_reg_concrete(&s.regs, 0, Width::W16, true);
                    (ax >> 8, ax & 0xff)
                } else {
                    (
                        read_reg_concrete(&s.regs, 2, width, true),
                        read_reg_concrete(&s.regs, 0, width, true),
                    )
                };
                let (q, r) = compute_div(signed, width, hi, lo, d)
                    .ok_or_else(|| format!("div fault at rip={:#x}", s.rip))?;
                if width == Width::W8 {
                    write_reg_concrete(
                        &mut s.regs,
                        0,
                        Width::W16,
                        true,
                        (q & 0xff) | ((r & 0xff) << 8),
                    );
                } else {
                    write_reg_concrete(&mut s.regs, 0, width, true, q);
                    write_reg_concrete(&mut s.regs, 2, width, true, r);
                }
                s.rip = fallthrough;
            }
            X86Inst::Bswap { width, reg } => {
                let v = read_reg_concrete(&s.regs, reg, width, true);
                let out = match width {
                    Width::W32 => (v as u32).swap_bytes() as u64,
                    Width::W64 => v.swap_bytes(),
                    _ => v & width_mask(width),
                };
                write_reg_concrete(&mut s.regs, reg, width, true, out);
                s.rip = fallthrough;
            }
            X86Inst::Setcc { cc, has_rex, dst } => {
                let loc = resolve_rm_concrete(s, dst, fallthrough);
                let val = eval_cond_concrete(s.flags, cc) as u64;
                write_loc_concrete(s, loc, Width::W8, has_rex, val)?;
                s.rip = fallthrough;
            }
            X86Inst::Cmovcc {
                cc,
                width,
                dst_reg,
                src,
            } => {
                let loc = resolve_rm_concrete(s, src, fallthrough);
                let val = read_loc_concrete(s, loc, width, true)?;
                if eval_cond_concrete(s.flags, cc) {
                    write_reg_concrete(&mut s.regs, dst_reg, width, true, val);
                } else if width == Width::W32 {
                    let cur = read_reg_concrete(&s.regs, dst_reg, Width::W32, true);
                    write_reg_concrete(&mut s.regs, dst_reg, Width::W32, true, cur);
                }
                s.rip = fallthrough;
            }
            X86Inst::Push { src_op } => {
                let val = read_operand_concrete(s, src_op, Width::W64, true, fallthrough)?;
                let rsp = read_reg_concrete(&s.regs, 4, Width::W64, true).wrapping_sub(8);
                write_mem_concrete(s, rsp, Width::W64, val)?;
                write_reg_concrete(&mut s.regs, 4, Width::W64, true, rsp);
                s.rip = fallthrough;
            }
            X86Inst::Pop { dst_reg } => {
                let rsp = read_reg_concrete(&s.regs, 4, Width::W64, true);
                let val = read_mem_concrete(s, rsp, Width::W64)?;
                write_reg_concrete(&mut s.regs, 4, Width::W64, true, rsp.wrapping_add(8));
                write_reg_concrete(&mut s.regs, dst_reg, Width::W64, true, val);
                s.rip = fallthrough;
            }
            X86Inst::Leave => {
                let rbp = read_reg_concrete(&s.regs, 5, Width::W64, true);
                let saved = read_mem_concrete(s, rbp, Width::W64)?;
                write_reg_concrete(&mut s.regs, 5, Width::W64, true, saved);
                write_reg_concrete(&mut s.regs, 4, Width::W64, true, rbp.wrapping_add(8));
                s.rip = fallthrough;
            }
            X86Inst::Jmp { target } => s.rip = target,
            X86Inst::Jcc { cc, target } => {
                s.rip = if eval_cond_concrete(s.flags, cc) {
                    target
                } else {
                    fallthrough
                };
            }
            X86Inst::Call { target } => {
                let rsp = read_reg_concrete(&s.regs, 4, Width::W64, true).wrapping_sub(8);
                write_mem_concrete(s, rsp, Width::W64, fallthrough)?;
                write_reg_concrete(&mut s.regs, 4, Width::W64, true, rsp);
                s.rip = target;
            }
            X86Inst::Ret => {
                let rsp = read_reg_concrete(&s.regs, 4, Width::W64, true);
                let target = read_mem_concrete(s, rsp, Width::W64)?;
                write_reg_concrete(&mut s.regs, 4, Width::W64, true, rsp.wrapping_add(8));
                s.rip = target;
            }
            X86Inst::RepMovs { width } => {
                let step = eval_width_bytes(width);
                let mut rcx = read_reg_concrete(&s.regs, 1, Width::W64, true);
                let mut rdi = read_reg_concrete(&s.regs, 7, Width::W64, true);
                let mut rsi = read_reg_concrete(&s.regs, 6, Width::W64, true);
                while rcx > 0 {
                    let v = read_mem_concrete(s, rsi, width)?;
                    write_mem_concrete(s, rdi, width, v)?;
                    if s.flags.df {
                        rsi = rsi.wrapping_sub(step);
                        rdi = rdi.wrapping_sub(step);
                    } else {
                        rsi = rsi.wrapping_add(step);
                        rdi = rdi.wrapping_add(step);
                    }
                    rcx -= 1;
                }
                write_reg_concrete(&mut s.regs, 1, Width::W64, true, 0);
                write_reg_concrete(&mut s.regs, 7, Width::W64, true, rdi);
                write_reg_concrete(&mut s.regs, 6, Width::W64, true, rsi);
                s.rip = fallthrough;
            }
            X86Inst::RepStos { width } => {
                let step = eval_width_bytes(width);
                let mut rcx = read_reg_concrete(&s.regs, 1, Width::W64, true);
                let mut rdi = read_reg_concrete(&s.regs, 7, Width::W64, true);
                let val = read_reg_concrete(&s.regs, 0, width, true);
                while rcx > 0 {
                    write_mem_concrete(s, rdi, width, val)?;
                    if s.flags.df {
                        rdi = rdi.wrapping_sub(step);
                    } else {
                        rdi = rdi.wrapping_add(step);
                    }
                    rcx -= 1;
                }
                write_reg_concrete(&mut s.regs, 1, Width::W64, true, 0);
                write_reg_concrete(&mut s.regs, 7, Width::W64, true, rdi);
                s.rip = fallthrough;
            }
            X86Inst::Xchg {
                width,
                has_rex,
                reg,
                rm,
            } => {
                let loc = resolve_rm_concrete(s, rm, fallthrough);
                let a = read_reg_concrete(&s.regs, reg, width, has_rex);
                let b = read_loc_concrete(s, loc, width, has_rex)?;
                write_reg_concrete(&mut s.regs, reg, width, has_rex, b);
                write_loc_concrete(s, loc, width, has_rex, a)?;
                s.rip = fallthrough;
            }
            X86Inst::Xadd {
                width,
                has_rex,
                dst,
                src_reg,
            } => {
                let loc = resolve_rm_concrete(s, dst, fallthrough);
                let a = read_loc_concrete(s, loc, width, has_rex)?;
                let b = read_reg_concrete(&s.regs, src_reg, width, has_rex);
                let (sum, f_out) = compute_alu(AluOp::Add, width, a, b, s.flags.cf, s.flags.df);
                write_reg_concrete(&mut s.regs, src_reg, width, has_rex, a);
                write_loc_concrete(s, loc, width, has_rex, sum)?;
                s.flags = f_out;
                s.rip = fallthrough;
            }
            X86Inst::Cmpxchg {
                width,
                has_rex,
                dst,
                src_reg,
            } => {
                let loc = resolve_rm_concrete(s, dst, fallthrough);
                let acc = read_reg_concrete(&s.regs, 0, width, true);
                let d = read_loc_concrete(s, loc, width, has_rex)?;
                let (_, f_out) = compute_alu(AluOp::Cmp, width, acc, d, s.flags.cf, s.flags.df);
                s.flags = f_out;
                if f_out.zf {
                    let src = read_reg_concrete(&s.regs, src_reg, width, has_rex);
                    write_loc_concrete(s, loc, width, has_rex, src)?;
                } else {
                    write_reg_concrete(&mut s.regs, 0, width, true, d);
                    // Memory-dst CMPXCHG performs an atomic write-back on mismatch; register-dst
                    // CMPXCHG leaves `dst` unmodified on real Intel/AMD silicon and QEMU TCG.
                    if matches!(loc, DstLoc::MemLoc(_)) {
                        write_loc_concrete(s, loc, width, has_rex, d)?;
                    }
                }
                s.rip = fallthrough;
            }
            X86Inst::Sti => {
                s.if_flag = true;
                s.rip = fallthrough;
            }
            X86Inst::Cli => {
                s.if_flag = false;
                s.rip = fallthrough;
            }
            X86Inst::Mulx {
                width,
                dst_hi,
                dst_lo,
                src,
            } => {
                if !matches!(width, Width::W32 | Width::W64) || dst_hi >= 16 || dst_lo >= 16 {
                    return Err(format!("invalid MULX operands at rip={:#x}", s.rip));
                }
                let loc = resolve_rm_concrete(s, src, fallthrough);
                let vb = read_loc_concrete(s, loc, width, true)?;
                let va = read_reg_concrete(&s.regs, 2, width, true);
                let (lo, hi, _ovf) = compute_mul128(false, width, va, vb);
                // Per Intel SDM: if dst_lo == dst_hi, dst_hi receives the high half.
                write_reg_concrete(&mut s.regs, dst_lo, width, true, lo);
                write_reg_concrete(&mut s.regs, dst_hi, width, true, hi);
                s.rip = fallthrough;
            }
            X86Inst::Adcx {
                width,
                dst_reg,
                src,
            } => {
                if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16 {
                    return Err(format!("invalid ADCX operands at rip={:#x}", s.rip));
                }
                let loc = resolve_rm_concrete(s, src, fallthrough);
                let vb = read_loc_concrete(s, loc, width, true)?;
                let va = read_reg_concrete(&s.regs, dst_reg, width, true);
                let (res, cf_out) = compute_adcx_adox_exec(va, vb, s.flags.cf, width);
                write_reg_concrete(&mut s.regs, dst_reg, width, true, res);
                s.flags.cf = cf_out;
                s.rip = fallthrough;
            }
            X86Inst::Adox {
                width,
                dst_reg,
                src,
            } => {
                if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16 {
                    return Err(format!("invalid ADOX operands at rip={:#x}", s.rip));
                }
                let loc = resolve_rm_concrete(s, src, fallthrough);
                let vb = read_loc_concrete(s, loc, width, true)?;
                let va = read_reg_concrete(&s.regs, dst_reg, width, true);
                let (res, of_out) = compute_adcx_adox_exec(va, vb, s.flags.of, width);
                write_reg_concrete(&mut s.regs, dst_reg, width, true, res);
                s.flags.of = of_out;
                s.rip = fallthrough;
            }
            X86Inst::Simd(si) => {
                step_simd_concrete(s, si, fallthrough)?;
            }
            other => {
                return Err(format!(
                    "unsupported instruction {other:?} at rip={:#x}",
                    s.rip
                ));
            }
        }
        let _ = parity8(0);
        steps += 1;
    }
    Ok(steps)
}

fn populate_fixed_public_ro_caps(
    nodes: &[SymNode],
    regions: &[MemRegionSpec],
    pub_mem: &mut BTreeMap<u64, u8>,
) {
    let caps_bytes = 0x7u64.to_le_bytes();
    for reg in regions {
        if reg.kind == RegionKind::PublicRo
            && let (Some(&SymNode::Const(base)), Some(&SymNode::Const(len))) = (
                nodes.get(reg.base_node as usize),
                nodes.get(reg.len_node as usize),
            )
            && len == 8
        {
            for (k, &b) in caps_bytes.iter().enumerate() {
                pub_mem.entry(base.wrapping_add(k as u64)).or_insert(b);
            }
        }
    }
}

fn read_ymm_concrete(ymm: &[u8; 512], reg: u8) -> [u8; 32] {
    let mut out = [0u8; 32];
    let base = (reg as usize) * 32;
    out.copy_from_slice(&ymm[base..base + 32]);
    out
}

fn write_ymm_concrete(ymm: &mut [u8; 512], reg: u8, val: &[u8; 32]) {
    let base = (reg as usize) * 32;
    ymm[base..base + 32].copy_from_slice(val);
}

fn write_xmm_preserve_upper_concrete(ymm: &mut [u8; 512], reg: u8, val16: &[u8; 16]) {
    let base = (reg as usize) * 32;
    ymm[base..base + 16].copy_from_slice(val16);
}

fn zero_upper_32(mut v: [u8; 32], is_256: bool) -> [u8; 32] {
    if !is_256 {
        v[16..32].fill(0);
    }
    v
}

fn read_vec_mem_concrete(s: &WitnessConcreteState, ea: u64, n: usize) -> Result<[u8; 32], String> {
    if (ea as u128) + (n as u128) > (u64::MAX as u128) + 1 {
        return Err(format!(
            "vector read wraparound at {ea:#x} (len={n}, rip={:#x})",
            s.rip
        ));
    }
    let mut out = [0u8; 32];
    for (k, slot) in out.iter_mut().take(n).enumerate() {
        let a = ea + (k as u64);
        if !s.mem_readable.contains(&a) {
            return Err(format!("vector read fault at {a:#x} (rip={:#x})", s.rip));
        }
        *slot = s.mem.get(&a).copied().unwrap_or(0);
    }
    Ok(out)
}

fn write_vec_mem_concrete(
    s: &mut WitnessConcreteState,
    ea: u64,
    n: usize,
    val: &[u8; 32],
) -> Result<(), String> {
    if (ea as u128) + (n as u128) > (u64::MAX as u128) + 1 {
        return Err(format!(
            "vector write wraparound at {ea:#x} (len={n}, rip={:#x})",
            s.rip
        ));
    }
    for k in 0..n {
        let a = ea + (k as u64);
        if !s.mem_writable.contains(&a) || s.mem_sink.contains(&a) {
            return Err(format!("vector write fault at {a:#x} (rip={:#x})", s.rip));
        }
    }
    for (k, &b) in val.iter().take(n).enumerate() {
        s.mem.insert(ea + (k as u64), b);
    }
    Ok(())
}

fn simd_elem_width(e: SimdElemWidth) -> Width {
    match e {
        SimdElemWidth::B8 => Width::W8,
        SimdElemWidth::W16 => Width::W16,
        SimdElemWidth::D32 => Width::W32,
        SimdElemWidth::Q64 => Width::W64,
    }
}

fn eval_broadcast_concrete(elem: SimdElemWidth, is_256: bool, src: &[u8; 32]) -> [u8; 32] {
    let eb = match elem {
        SimdElemWidth::B8 => 1,
        SimdElemWidth::W16 => 2,
        SimdElemWidth::D32 => 4,
        SimdElemWidth::Q64 => 8,
    };
    let n = if is_256 { 32 } else { 16 };
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().take(n).enumerate() {
        *slot = src[i % eb];
    }
    out
}

fn step_simd_concrete(
    s: &mut WitnessConcreteState,
    si: SimdInst,
    fallthrough: u64,
) -> Result<(), String> {
    match si {
        SimdInst::Vzeroupper => {
            for reg in 0..16 {
                let base = reg * 32;
                s.ymm[base + 16..base + 32].fill(0);
            }
        }
        SimdInst::Vzeroall => {
            s.ymm.fill(0);
        }
        SimdInst::PxorSse { dst, src } => {
            if dst >= 16 || src >= 16 {
                return Err(format!("invalid PXOR reg at rip={:#x}", s.rip));
            }
            let a = read_ymm_concrete(&s.ymm, dst);
            let b = read_ymm_concrete(&s.ymm, src);
            let mut out16 = [0u8; 16];
            for i in 0..16 {
                out16[i] = a[i] ^ b[i];
            }
            write_xmm_preserve_upper_concrete(&mut s.ymm, dst, &out16);
        }
        SimdInst::VmovdquReg { is_256, dst, src } | SimdInst::VmovdqaReg { is_256, dst, src } => {
            if dst >= 16 || src >= 16 {
                return Err(format!("invalid VMOVDQ* reg at rip={:#x}", s.rip));
            }
            let v = zero_upper_32(read_ymm_concrete(&s.ymm, src), is_256);
            write_ymm_concrete(&mut s.ymm, dst, &v);
        }
        SimdInst::VmovdquLoad { is_256, dst, src } => {
            if dst >= 16 {
                return Err(format!("invalid VMOVDQU load reg at rip={:#x}", s.rip));
            }
            let n = if is_256 { 32 } else { 16 };
            let ea = eval_addr_concrete(s, src, fallthrough);
            let v = read_vec_mem_concrete(s, ea, n)?;
            write_ymm_concrete(&mut s.ymm, dst, &v);
        }
        SimdInst::VmovdqaLoad { is_256, dst, src } => {
            if dst >= 16 {
                return Err(format!("invalid VMOVDQA load reg at rip={:#x}", s.rip));
            }
            let n = if is_256 { 32 } else { 16 };
            let align_mask = if is_256 { 31u64 } else { 15u64 };
            let ea = eval_addr_concrete(s, src, fallthrough);
            if (ea & align_mask) != 0 {
                return Err(format!(
                    "unaligned VMOVDQA load at {ea:#x} (rip={:#x})",
                    s.rip
                ));
            }
            let v = read_vec_mem_concrete(s, ea, n)?;
            write_ymm_concrete(&mut s.ymm, dst, &v);
        }
        SimdInst::VmovdquStore { is_256, dst, src } => {
            if src >= 16 {
                return Err(format!("invalid VMOVDQU store reg at rip={:#x}", s.rip));
            }
            let n = if is_256 { 32 } else { 16 };
            let ea = eval_addr_concrete(s, dst, fallthrough);
            let v = read_ymm_concrete(&s.ymm, src);
            write_vec_mem_concrete(s, ea, n, &v)?;
        }
        SimdInst::VmovdqaStore { is_256, dst, src } => {
            if src >= 16 {
                return Err(format!("invalid VMOVDQA store reg at rip={:#x}", s.rip));
            }
            let n = if is_256 { 32 } else { 16 };
            let align_mask = if is_256 { 31u64 } else { 15u64 };
            let ea = eval_addr_concrete(s, dst, fallthrough);
            if (ea & align_mask) != 0 {
                return Err(format!(
                    "unaligned VMOVDQA store at {ea:#x} (rip={:#x})",
                    s.rip
                ));
            }
            let v = read_ymm_concrete(&s.ymm, src);
            write_vec_mem_concrete(s, ea, n, &v)?;
        }
        SimdInst::VmovdToXmm { dst, src } => {
            if dst >= 16 {
                return Err(format!("invalid VMOVD dst at rip={:#x}", s.rip));
            }
            let v = match src {
                RegOrMem::Reg(r) if r < 16 => read_reg_concrete(&s.regs, r, Width::W32, true),
                RegOrMem::Mem(addr) => {
                    let ea = eval_addr_concrete(s, addr, fallthrough);
                    read_mem_concrete(s, ea, Width::W32)?
                }
                _ => return Err(format!("invalid VMOVD src at rip={:#x}", s.rip)),
            };
            let mut out = [0u8; 32];
            out[0..4].copy_from_slice(&(v as u32).to_le_bytes());
            write_ymm_concrete(&mut s.ymm, dst, &out);
        }
        SimdInst::VmovqToXmm { dst, src } => {
            if dst >= 16 {
                return Err(format!("invalid VMOVQ dst at rip={:#x}", s.rip));
            }
            let v = match src {
                RegOrMem::Reg(r) if r < 16 => read_reg_concrete(&s.regs, r, Width::W64, true),
                RegOrMem::Mem(addr) => {
                    let ea = eval_addr_concrete(s, addr, fallthrough);
                    read_mem_concrete(s, ea, Width::W64)?
                }
                _ => return Err(format!("invalid VMOVQ src at rip={:#x}", s.rip)),
            };
            let mut out = [0u8; 32];
            out[0..8].copy_from_slice(&v.to_le_bytes());
            write_ymm_concrete(&mut s.ymm, dst, &out);
        }
        SimdInst::VmovdFromXmm { dst, src } => {
            if src >= 16 {
                return Err(format!("invalid VMOVD src at rip={:#x}", s.rip));
            }
            let y = read_ymm_concrete(&s.ymm, src);
            let v = u32::from_le_bytes([y[0], y[1], y[2], y[3]]) as u64;
            match dst {
                RegOrMem::Reg(r) if r < 16 => {
                    write_reg_concrete(&mut s.regs, r, Width::W32, true, v);
                }
                RegOrMem::Mem(addr) => {
                    let ea = eval_addr_concrete(s, addr, fallthrough);
                    write_mem_concrete(s, ea, Width::W32, v)?;
                }
                _ => return Err(format!("invalid VMOVD dst at rip={:#x}", s.rip)),
            }
        }
        SimdInst::VmovqFromXmm { dst, src } => {
            if src >= 16 {
                return Err(format!("invalid VMOVQ src at rip={:#x}", s.rip));
            }
            let y = read_ymm_concrete(&s.ymm, src);
            let v = u64::from_le_bytes([y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7]]);
            match dst {
                RegOrMem::Reg(r) if r < 16 => {
                    write_reg_concrete(&mut s.regs, r, Width::W64, true, v);
                }
                RegOrMem::Mem(addr) => {
                    let ea = eval_addr_concrete(s, addr, fallthrough);
                    write_mem_concrete(s, ea, Width::W64, v)?;
                }
                _ => return Err(format!("invalid VMOVQ dst at rip={:#x}", s.rip)),
            }
        }
        SimdInst::Vpbroadcast {
            is_256,
            elem,
            dst,
            src_is_mem,
            src_reg,
            src_mem,
        } => {
            if dst >= 16 {
                return Err(format!("invalid VPBROADCAST dst at rip={:#x}", s.rip));
            }
            let src_bytes = if !src_is_mem {
                if src_reg >= 16 {
                    return Err(format!("invalid VPBROADCAST src reg at rip={:#x}", s.rip));
                }
                read_ymm_concrete(&s.ymm, src_reg)
            } else {
                let w = simd_elem_width(elem);
                let ea = eval_addr_concrete(s, src_mem, fallthrough);
                let v = read_mem_concrete(s, ea, w)?;
                let mut bs = [0u8; 32];
                bs[0..8].copy_from_slice(&v.to_le_bytes());
                bs
            };
            let out = eval_broadcast_concrete(elem, is_256, &src_bytes);
            write_ymm_concrete(&mut s.ymm, dst, &out);
        }
        SimdInst::Vbroadcasti128 { dst, src } => {
            if dst >= 16 {
                return Err(format!("invalid VBROADCASTI128 dst at rip={:#x}", s.rip));
            }
            let ea = eval_addr_concrete(s, src, fallthrough);
            let v = read_vec_mem_concrete(s, ea, 16)?;
            let mut out = [0u8; 32];
            out[0..16].copy_from_slice(&v[0..16]);
            out[16..32].copy_from_slice(&v[0..16]);
            write_ymm_concrete(&mut s.ymm, dst, &out);
        }
        SimdInst::SimdBin {
            op,
            is_256,
            dst,
            src1,
            src2_is_mem,
            src2_reg,
            src2_mem,
        } => {
            let n = if is_256 { 32 } else { 16 };
            if dst >= 16 || src1 >= 16 || (matches!(op, SimdAluOp::Vpermd) && !is_256) {
                return Err(format!("invalid SimdBin operands at rip={:#x}", s.rip));
            }
            let a = read_ymm_concrete(&s.ymm, src1);
            let b = if !src2_is_mem {
                if src2_reg >= 16 {
                    return Err(format!("invalid SimdBin src2 reg at rip={:#x}", s.rip));
                }
                read_ymm_concrete(&s.ymm, src2_reg)
            } else {
                let ea = eval_addr_concrete(s, src2_mem, fallthrough);
                read_vec_mem_concrete(s, ea, n)?
            };
            let out = eval_simd_bin_exec(op, &a, &b, is_256);
            write_ymm_concrete(&mut s.ymm, dst, &out);
        }
        SimdInst::SimdShiftImm {
            op,
            is_256,
            dst,
            src,
            imm,
        } => {
            if dst >= 16 || src >= 16 {
                return Err(format!("invalid SimdShiftImm operands at rip={:#x}", s.rip));
            }
            let a = read_ymm_concrete(&s.ymm, src);
            let out = eval_simd_shift_imm_exec(op, &a, imm, is_256);
            write_ymm_concrete(&mut s.ymm, dst, &out);
        }
        SimdInst::SimdShuffleImm {
            op,
            is_256,
            dst,
            src_is_mem,
            src_reg,
            src_mem,
            imm,
        } => {
            let n = if is_256 { 32 } else { 16 };
            if dst >= 16 {
                return Err(format!("invalid SimdShuffleImm dst at rip={:#x}", s.rip));
            }
            let a = if !src_is_mem {
                if src_reg >= 16 {
                    return Err(format!(
                        "invalid SimdShuffleImm src reg at rip={:#x}",
                        s.rip
                    ));
                }
                read_ymm_concrete(&s.ymm, src_reg)
            } else {
                let ea = eval_addr_concrete(s, src_mem, fallthrough);
                read_vec_mem_concrete(s, ea, n)?
            };
            let out = eval_simd_shuffle_imm_exec(op, &a, imm, is_256);
            write_ymm_concrete(&mut s.ymm, dst, &out);
        }
        SimdInst::SimdBinImm {
            op,
            is_256,
            dst,
            src1,
            src2_is_mem,
            src2_reg,
            src2_mem,
            imm,
        } => {
            let n = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 {
                16
            } else {
                32
            };
            if dst >= 16
                || src1 >= 16
                || (matches!(op, SimdBinImmOp::Vperm2i128 | SimdBinImmOp::Vinserti128) && !is_256)
            {
                return Err(format!("invalid SimdBinImm operands at rip={:#x}", s.rip));
            }
            let a = read_ymm_concrete(&s.ymm, src1);
            let b = if !src2_is_mem {
                if src2_reg >= 16 {
                    return Err(format!("invalid SimdBinImm src2 reg at rip={:#x}", s.rip));
                }
                read_ymm_concrete(&s.ymm, src2_reg)
            } else {
                let ea = eval_addr_concrete(s, src2_mem, fallthrough);
                read_vec_mem_concrete(s, ea, n)?
            };
            let out = eval_simd_bin_imm_exec(op, &a, &b, imm, is_256);
            write_ymm_concrete(&mut s.ymm, dst, &out);
        }
        SimdInst::Vextracti128 {
            dst_is_mem,
            dst_reg,
            dst_mem,
            src,
            imm,
        } => {
            if src >= 16 {
                return Err(format!("invalid VEXTRACTI128 src at rip={:#x}", s.rip));
            }
            let y = read_ymm_concrete(&s.ymm, src);
            let off = if (imm & 1) != 0 { 16 } else { 0 };
            let mut out = [0u8; 32];
            out[0..16].copy_from_slice(&y[off..off + 16]);
            if !dst_is_mem {
                if dst_reg >= 16 {
                    return Err(format!("invalid VEXTRACTI128 dst reg at rip={:#x}", s.rip));
                }
                write_ymm_concrete(&mut s.ymm, dst_reg, &out);
            } else {
                let ea = eval_addr_concrete(s, dst_mem, fallthrough);
                write_vec_mem_concrete(s, ea, 16, &out)?;
            }
        }
    }
    s.rip = fallthrough;
    Ok(())
}

/// Solve a concrete `WitnessPubEnv` for an M1 `RootEntryBuilder` by assigning scalar variables
/// to satisfy all `Ule`/`Ult` bounds and assigning symbolic-base regions to disjoint 16-byte-aligned
/// virtual addresses well away from `.rdata` and `.text`.
fn solve_leaf_ct_entry_env(
    pe: &PeSections,
    builder: &RootEntryBuilder,
) -> Result<WitnessPubEnv, String> {
    let nodes = &builder.dag.nodes;
    let num_vars = builder.dag.num_vars as usize;
    let mut vars = vec![0u64; num_vars];
    let mut pub_mem = BTreeMap::new();
    for (k, &b) in pe.rdata.iter().enumerate() {
        pub_mem.insert(pe.rdata_base + (k as u64), b);
    }
    populate_fixed_public_ro_caps(nodes, &builder.regions, &mut pub_mem);

    // Pass 1: find tightest lower/upper bounds for direct `Var(v)` nodes appearing in `Ule`/`Ult`.
    let mut lo = vec![0u64; num_vars];
    let mut hi = vec![u64::MAX; num_vars];
    for &c in &builder.preconditions {
        match c {
            Constraint::Ule { a, b } => match (nodes.get(a as usize), nodes.get(b as usize)) {
                (Some(SymNode::Var(va)), Some(SymNode::Const(cb))) => {
                    hi[*va as usize] = hi[*va as usize].min(*cb);
                }
                (Some(SymNode::Const(ca)), Some(SymNode::Var(vb))) => {
                    lo[*vb as usize] = lo[*vb as usize].max(*ca);
                }
                _ => {}
            },
            Constraint::Ult { a, b } => match (nodes.get(a as usize), nodes.get(b as usize)) {
                (Some(SymNode::Var(va)), Some(SymNode::Const(cb))) => {
                    hi[*va as usize] = hi[*va as usize].min(cb.saturating_sub(1));
                }
                (Some(SymNode::Const(ca)), Some(SymNode::Var(vb))) => {
                    lo[*vb as usize] = lo[*vb as usize].max(ca.saturating_add(1));
                }
                _ => {}
            },
            Constraint::Eq { a, b } => match (nodes.get(a as usize), nodes.get(b as usize)) {
                (Some(SymNode::Var(va)), Some(SymNode::Const(cb))) => {
                    lo[*va as usize] = lo[*va as usize].max(*cb);
                    hi[*va as usize] = hi[*va as usize].min(*cb);
                }
                (Some(SymNode::Const(ca)), Some(SymNode::Var(vb))) => {
                    lo[*vb as usize] = lo[*vb as usize].max(*ca);
                    hi[*vb as usize] = hi[*vb as usize].min(*ca);
                }
                _ => {}
            },
            _ => {}
        }
    }

    // Identify which `Var(v)` indices are region bases (so they get placed in our disjoint arena).
    let mut base_vars: BTreeSet<u16> = BTreeSet::new();
    for reg in &builder.regions {
        if let Some(SymNode::Var(v)) = nodes.get(reg.base_node as usize) {
            base_vars.insert(*v);
        }
    }

    // Pick concrete values for non-base scalar vars first (using `lo[v]`, or `1` if `lo == 0` and
    // another `Ult { a: Var(other), b: Var(v) }` needs headroom).
    for v in 0..num_vars {
        if !base_vars.contains(&(v as u16)) {
            if lo[v] > hi[v] {
                return Err(format!(
                    "unsatisfiable scalar var v{v}: [{}, {}]",
                    lo[v], hi[v]
                ));
            }
            vars[v] = lo[v];
        }
    }
    // Relax `Ule`/`Ult` constraints referencing non-base scalar vars iteratively (up to 32 passes).
    // Handles both `Var(a) <= Var(b)` and `expr <= Var(b)` (e.g. `pt_len + 22 <= out_len`).
    for _ in 0..32 {
        let mut changed = false;
        let snapshot = WitnessPubEnv {
            vars: vars.clone(),
            pub_mem: pub_mem.clone(),
        };
        for &c in &builder.preconditions {
            match c {
                Constraint::Ule { a, b } => {
                    if let Some(SymNode::Var(vb)) = nodes.get(b as usize) {
                        if !base_vars.contains(vb) {
                            let va = eval_sym_node(nodes, a as usize, &snapshot);
                            let ib = *vb as usize;
                            if va > vars[ib] {
                                vars[ib] = va.min(hi[ib]);
                                changed = true;
                            }
                        }
                    }
                }
                Constraint::Ult { a, b } => {
                    if let Some(SymNode::Var(vb)) = nodes.get(b as usize) {
                        if !base_vars.contains(vb) {
                            let va = eval_sym_node(nodes, a as usize, &snapshot);
                            let ib = *vb as usize;
                            if va >= vars[ib] {
                                vars[ib] = va.saturating_add(1).min(hi[ib]);
                                changed = true;
                            }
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

    // Place every symbolic-base region at a clean, 64-byte-aligned disjoint address above 0x4000_0000_0000.
    let mut cursor: u64 = 0x0000_4000_0000_0000;
    let temp_env = WitnessPubEnv {
        vars: vars.clone(),
        pub_mem: pub_mem.clone(),
    };
    let mut assigned_var_span: BTreeMap<u16, u64> = BTreeMap::new();
    for reg in &builder.regions {
        if let Some(SymNode::Var(v)) = nodes.get(reg.base_node as usize) {
            let l = eval_sym_node(nodes, reg.len_node as usize, &temp_env);
            let span = if *v == 0 {
                // Region 0 is the root stack frame (`[sb, sb + 65536 + 8 + 0x60)`).
                l.max(super::ROOT_TOTAL_STACK_SPAN)
            } else {
                l
            };
            let entry = assigned_var_span.entry(*v).or_insert(0);
            *entry = (*entry).max(span);
        }
    }
    for (v, span) in assigned_var_span {
        vars[v as usize] = cursor;
        let step = (span.max(64) + 0xfff) & !0xfff;
        cursor = cursor.wrapping_add(step + 0x1000);
    }

    Ok(WitnessPubEnv { vars, pub_mem })
}

/// For a single M1 entry certificate, verify:
/// 1. Entry non-vacuity: construct a concrete `(env, s1, s2)` pair (differing on secret bytes where
///    entry has secret inputs) satisfying `spec_pub_mem_matches_rdata`, `spec_all_constraints_hold`,
///    `spec_regions_env_valid`, `rel_matches`, and `spec_func_region_invs_hold` (empty for M1).
/// 2. Concrete execution: execute the actual `BOOTX64.EFI` machine code from `entry_rip` on BOTH
///    `s1` and `s2` and assert both reach `sentinel_rip` cleanly without faulting!
pub fn verify_leaf_ct_entry_witness_and_exec(
    pe: &PeSections,
    label: &str,
    entry_rip: u64,
    sentinel_rip: u64,
    builder: &RootEntryBuilder,
    max_steps: usize,
) -> Result<LeafCtWitnessReport, String> {
    let env = solve_leaf_ct_entry_env(pe, builder)?;
    let nodes = &builder.dag.nodes;

    // Verify all entry preconditions, `.rdata`, and region validity.
    check_pub_mem_matches_rdata(pe.rdata_base, &pe.rdata, &env.pub_mem)?;
    check_all_constraints_hold(nodes, &builder.preconditions, &env)
        .map_err(|e| format!("[{label}] entry precondition failed: {e}"))?;
    check_regions_env_valid(nodes, &builder.regions, pe.rdata_base, &pe.rdata, &env)
        .map_err(|e| format!("[{label}] entry region invalid: {e}"))?;

    // Instantiate `s1` and `s2` matching `rel_matches` (exact permissions, exact public bytes,
    // differing secret bytes `0x5a` vs `0xa5` where entry has secret inputs).
    let mut mem_readable = BTreeSet::new();
    let mut mem_writable = BTreeSet::new();
    let mut mem1 = BTreeMap::new();
    let mut mem2 = BTreeMap::new();
    let mut secret_input_diff_bytes = 0usize;

    for (ri, reg) in builder.regions.iter().enumerate() {
        let base = eval_sym_node(nodes, reg.base_node as usize, &env);
        let len = eval_sym_node(nodes, reg.len_node as usize, &env);
        for k in 0..len {
            let addr = base + k;
            mem_readable.insert(addr);
            if region_kind_is_writable(reg.kind) {
                mem_writable.insert(addr);
            }
            if let Some(ov) = lookup_override(&builder.overrides, ri as u8, k as u32) {
                match eval_abs_byte(nodes, ov, &env) {
                    WitnessSecByte::Public(v) => {
                        mem1.insert(addr, v);
                        mem2.insert(addr, v);
                    }
                    WitnessSecByte::Param(_) | WitnessSecByte::CallerXmm(_) => {
                        mem1.insert(addr, 0x11);
                        mem2.insert(addr, 0x11);
                    }
                    WitnessSecByte::Secret => {
                        mem1.insert(addr, 0x5a);
                        mem2.insert(addr, 0xa5);
                        secret_input_diff_bytes += 1;
                    }
                }
            } else {
                match region_default_byte(nodes, reg, k, addr, &env) {
                    WitnessSecByte::Public(v) => {
                        mem1.insert(addr, v);
                        mem2.insert(addr, v);
                    }
                    WitnessSecByte::Param(_) | WitnessSecByte::CallerXmm(_) => {
                        mem1.insert(addr, 0x11);
                        mem2.insert(addr, 0x11);
                    }
                    WitnessSecByte::Secret => {
                        if region_byte_class_is_secret(reg, k) {
                            mem1.insert(addr, 0x5a);
                            mem2.insert(addr, 0xa5);
                            secret_input_diff_bytes += 1;
                        } else {
                            mem1.insert(addr, 0);
                            mem2.insert(addr, 0);
                        }
                    }
                }
            }
        }
    }

    let mut regs1 = [0x5au8; 128];
    let mut regs2 = [0xa5u8; 128];
    for i in 0..128 {
        match eval_abs_byte(nodes, builder.regs[i], &env) {
            WitnessSecByte::Public(v) => {
                regs1[i] = v;
                regs2[i] = v;
            }
            WitnessSecByte::Param(_) | WitnessSecByte::CallerXmm(_) => {
                regs1[i] = 0x11;
                regs2[i] = 0x11;
            }
            WitnessSecByte::Secret => {
                secret_input_diff_bytes += 1;
            }
        }
    }

    let flags = ArchFlags {
        cf: false,
        pf: false,
        af: false,
        zf: false,
        sf: false,
        of: false,
        df: false,
    };

    let mut s1 = WitnessConcreteState {
        rip: entry_rip,
        irq_handler_rip: 0,
        regs: regs1,
        ymm: [0u8; 512],
        flags,
        if_flag: false,
        mem_readable: mem_readable.clone(),
        mem_writable: mem_writable.clone(),
        mem_sink: BTreeSet::new(),
        mem_dma: BTreeSet::new(),
        mem: mem1,
    };
    let mut s2 = WitnessConcreteState {
        rip: entry_rip,
        irq_handler_rip: 0,
        regs: regs2,
        ymm: [0u8; 512],
        flags,
        if_flag: false,
        mem_readable,
        mem_writable,
        mem_sink: BTreeSet::new(),
        mem_dma: BTreeSet::new(),
        mem: mem2,
    };

    // Check `spec_func_region_invs_hold` (empty for M1 root specs, still verified explicitly).
    check_region_invs_hold(nodes, &builder.regions, &[], &env, &s1)?;
    check_region_invs_hold(nodes, &builder.regions, &[], &env, &s2)?;

    // Execute real machine code on BOTH `s1` and `s2` until `sentinel_rip`.
    let steps_s1 = exec_concrete_until(pe, &mut s1, sentinel_rip, max_steps)
        .map_err(|e| format!("[{label}] concrete exec s1 failed: {e}"))?;
    let steps_s2 = exec_concrete_until(pe, &mut s2, sentinel_rip, max_steps)
        .map_err(|e| format!("[{label}] concrete exec s2 failed: {e}"))?;
    if steps_s1 == 0 || steps_s2 == 0 {
        return Err(format!("[{label}] concrete exec took 0 steps"));
    }

    Ok(LeafCtWitnessReport {
        label: label.to_string(),
        entry_rip,
        steps_s1,
        steps_s2,
        secret_input_diff_bytes,
        has_secret_inputs: secret_input_diff_bytes > 0,
    })
}
