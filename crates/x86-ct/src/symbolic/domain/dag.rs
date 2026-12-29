//! Symbolic expression/flag DAG (`SymNode`), `PubEnv`, evaluation, embedding, and subsumption.

use crate::isa::model::*;
use crate::isa::semantics::*;
use vstd::prelude::*;

verus! {

pub const MAX_BLOCK_NODES: usize = 4096;

// ============================================================================
// Public Environment & Unified Symbolic Expression / Flag DAG (`SymNode`)
// ============================================================================

/// Concrete assignment to a block/function's symbolic public `u64` variables,
/// together with the immutable read-only public memory map (`ImageRdata` & `PublicRo`)
/// and the current public writable memory witness (`RegionDefault::PubUnknown` / `StridedPubPrefix`).
pub struct PubEnv {
    pub vars: Seq<u64>,
    pub pub_mem: Map<u64, u8>,
    pub rw_pub_mem: Map<u64, u8>,
}

/// Architectural status flag selector for `SymNode` flag projections.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FlagId {
    Cf,
    Pf,
    Af,
    Zf,
    Sf,
    Of,
}

/// Public byte source for `SymNode::PackBytes`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AbsBytePub {
    Const(u8),
    SymByte { node: u16, byte_idx: u8 },
}

/// Symbolic relational byte lattice:
/// - `Secret`: arbitrary secret/tainted byte (`SecByte::Secret`)
/// - `Const(v)`: concrete public byte (`SecByte::Public(v)`)
/// - `Param(slot)`: entry MS x64 non-volatile register byte (`SecByte::Param(slot)`, `slot < 128`)
/// - `CallerXmm(slot)`: entry MS x64 non-volatile `XMM6..XMM15[127:0]` byte (`slot < 160`)
/// - `PubExpr`: byte `byte_idx` (`0..8`) of symbolic public `u64` node `node`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AbsByte {
    Secret,
    Const(u8),
    Param(u8),
    CallerXmm(u8),
    PubExpr { node: u16, byte_idx: u8 },
}

/// 8-byte symbolic word matching `SecWord`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AbsWord {
    pub bytes: [AbsByte; 8],
}

/// Public boolean flag source (`false`/`true` constant or boolean `SymNode` index).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AbsFlagPub {
    Const(bool),
    Sym(u16),
}

/// Symbolic relational flag (`Secret`, `Const(bool)`, or boolean `SymNode` index).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AbsFlag {
    Secret,
    Const(bool),
    Sym(u16),
}

/// Symbolic `RFLAGS` + `IF` state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SymFlags {
    pub cf: AbsFlag,
    pub pf: AbsFlag,
    pub af: AbsFlag,
    pub zf: AbsFlag,
    pub sf: AbsFlag,
    pub of: AbsFlag,
    pub df: AbsFlag,
    pub if_flag: AbsFlag,
}

/// Unified acyclic symbolic DAG node (`u64` value nodes + `0/1`-encoded boolean flag nodes).
/// Every node at index `i` may only reference node indices strictly `< i`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SymNode {
    Const(u64),
    Var(u16),
    AluVal { bin_op: AluOp, w: Width, a: u16, b: u16, cf_in: AbsFlagPub },
    UnaryVal { un_op: UnaryOp, w: Width, a: u16 },
    ShiftVal { sh_op: ShiftOp, w: Width, a: u16, cnt: u16 },
    DoubleShiftVal { left: bool, w: Width, dst: u16, src: u16, cnt: u16 },
    SignExt { src_w: Width, dst_w: Width, a: u16 },
    CqoVal { w: Width, a: u16 },
    AddrVal { base: Option<u16>, index: Option<u16>, scale: u8, disp: u64, mask: u64 },
    MulLo { signed: bool, w: Width, a: u16, b: u16 },
    MulHi { signed: bool, w: Width, a: u16, b: u16 },
    DivQuot { signed: bool, w: Width, lo: u16, hi: u16, div: u16 },
    DivRem { signed: bool, w: Width, lo: u16, hi: u16, div: u16 },
    BitSetVal { w: Width, a: u16, bit_off: u16 },
    Ite { cond: AbsFlagPub, t_val: u16, f_val: u16 },
    SetccVal { cond: AbsFlagPub },
    LoadPub { addr: u16, w: Width },
    PackBytes {
        b0: AbsBytePub,
        b1: AbsBytePub,
        b2: AbsBytePub,
        b3: AbsBytePub,
        b4: AbsBytePub,
        b5: AbsBytePub,
        b6: AbsBytePub,
        b7: AbsBytePub,
    },
    // Boolean flag nodes (evaluate to `1u64` for `true`, `0u64` for `false`):
    AluFlag { bin_op: AluOp, w: Width, a: u16, b: u16, cf_in: AbsFlagPub, which: FlagId },
    UnaryFlag { un_op: UnaryOp, w: Width, a: u16, which: FlagId },
    ShiftFlag { sh_op: ShiftOp, w: Width, a: u16, cnt: u16, which: FlagId },
    DoubleShiftFlag { left: bool, w: Width, dst: u16, src: u16, cnt: u16, which: FlagId },
    MulOvf { signed: bool, w: Width, a: u16, b: u16 },
    BtCf { w: Width, a: u16, bit_off: u16 },
    CondCode { cc: u8, cf: AbsFlag, pf: AbsFlag, zf: AbsFlag, sf: AbsFlag, of: AbsFlag },
}

// ============================================================================
// Verified Structural Equality Helpers for ISA & Symbolic Domain Types
// ============================================================================

pub fn width_eq_exec(x: Width, y: Width) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (Width::W8, Width::W8)
        | (Width::W16, Width::W16)
        | (Width::W32, Width::W32)
        | (Width::W64, Width::W64) => true,
        _ => false,
    }
}

pub fn alu_op_eq_exec(x: AluOp, y: AluOp) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (AluOp::Add, AluOp::Add)
        | (AluOp::Or, AluOp::Or)
        | (AluOp::Adc, AluOp::Adc)
        | (AluOp::Sbb, AluOp::Sbb)
        | (AluOp::And, AluOp::And)
        | (AluOp::Sub, AluOp::Sub)
        | (AluOp::Xor, AluOp::Xor)
        | (AluOp::Cmp, AluOp::Cmp)
        | (AluOp::Test, AluOp::Test) => true,
        _ => false,
    }
}

pub fn unary_op_eq_exec(x: UnaryOp, y: UnaryOp) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (UnaryOp::Inc, UnaryOp::Inc)
        | (UnaryOp::Dec, UnaryOp::Dec)
        | (UnaryOp::Not, UnaryOp::Not)
        | (UnaryOp::Neg, UnaryOp::Neg) => true,
        _ => false,
    }
}

pub fn shift_op_eq_exec(x: ShiftOp, y: ShiftOp) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (ShiftOp::Rol, ShiftOp::Rol)
        | (ShiftOp::Ror, ShiftOp::Ror)
        | (ShiftOp::Shl, ShiftOp::Shl)
        | (ShiftOp::Shr, ShiftOp::Shr)
        | (ShiftOp::Sar, ShiftOp::Sar) => true,
        _ => false,
    }
}

pub fn flag_id_eq_exec(x: FlagId, y: FlagId) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (FlagId::Cf, FlagId::Cf)
        | (FlagId::Pf, FlagId::Pf)
        | (FlagId::Af, FlagId::Af)
        | (FlagId::Zf, FlagId::Zf)
        | (FlagId::Sf, FlagId::Sf)
        | (FlagId::Of, FlagId::Of) => true,
        _ => false,
    }
}

pub fn abs_flag_pub_eq_exec(x: AbsFlagPub, y: AbsFlagPub) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (AbsFlagPub::Const(a), AbsFlagPub::Const(b)) => a == b,
        (AbsFlagPub::Sym(a), AbsFlagPub::Sym(b)) => a == b,
        _ => false,
    }
}

pub fn abs_flag_eq_exec(x: AbsFlag, y: AbsFlag) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (AbsFlag::Secret, AbsFlag::Secret) => true,
        (AbsFlag::Const(a), AbsFlag::Const(b)) => a == b,
        (AbsFlag::Sym(a), AbsFlag::Sym(b)) => a == b,
        _ => false,
    }
}

pub fn abs_byte_pub_eq_exec(x: AbsBytePub, y: AbsBytePub) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (AbsBytePub::Const(a), AbsBytePub::Const(b)) => a == b,
        (
            AbsBytePub::SymByte { node: n1, byte_idx: i1 },
            AbsBytePub::SymByte { node: n2, byte_idx: i2 },
        ) => n1 == n2 && i1 == i2,
        _ => false,
    }
}

pub fn abs_byte_eq_exec(x: AbsByte, y: AbsByte) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (AbsByte::Secret, AbsByte::Secret) => true,
        (AbsByte::Const(a), AbsByte::Const(b)) => a == b,
        (AbsByte::Param(a), AbsByte::Param(b)) => a == b,
        (AbsByte::CallerXmm(a), AbsByte::CallerXmm(b)) => a == b,
        (
            AbsByte::PubExpr { node: n1, byte_idx: i1 },
            AbsByte::PubExpr { node: n2, byte_idx: i2 },
        ) => n1 == n2 && i1 == i2,
        _ => false,
    }
}

pub fn opt_u16_eq_exec(x: Option<u16>, y: Option<u16>) -> (eq: bool)
    ensures eq == (x == y),
{
    match (x, y) {
        (None, None) => true,
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

pub fn sym_node_eq(x: SymNode, y: SymNode) -> (eq: bool)
    ensures
        eq == (x == y),
{
    match (x, y) {
        (SymNode::Const(a), SymNode::Const(b)) => a == b,
        (SymNode::Var(a), SymNode::Var(b)) => a == b,
        (
            SymNode::AluVal { bin_op: o1, w: w1, a: a1, b: b1, cf_in: c1 },
            SymNode::AluVal { bin_op: o2, w: w2, a: a2, b: b2, cf_in: c2 },
        ) => alu_op_eq_exec(o1, o2) && width_eq_exec(w1, w2) && a1 == a2 && b1 == b2 && abs_flag_pub_eq_exec(c1, c2),
        (
            SymNode::UnaryVal { un_op: o1, w: w1, a: a1 },
            SymNode::UnaryVal { un_op: o2, w: w2, a: a2 },
        ) => unary_op_eq_exec(o1, o2) && width_eq_exec(w1, w2) && a1 == a2,
        (
            SymNode::ShiftVal { sh_op: o1, w: w1, a: a1, cnt: c1 },
            SymNode::ShiftVal { sh_op: o2, w: w2, a: a2, cnt: c2 },
        ) => shift_op_eq_exec(o1, o2) && width_eq_exec(w1, w2) && a1 == a2 && c1 == c2,
        (
            SymNode::DoubleShiftVal { left: l1, w: w1, dst: d1, src: s1, cnt: c1 },
            SymNode::DoubleShiftVal { left: l2, w: w2, dst: d2, src: s2, cnt: c2 },
        ) => l1 == l2 && width_eq_exec(w1, w2) && d1 == d2 && s1 == s2 && c1 == c2,
        (
            SymNode::SignExt { src_w: s1, dst_w: d1, a: a1 },
            SymNode::SignExt { src_w: s2, dst_w: d2, a: a2 },
        ) => width_eq_exec(s1, s2) && width_eq_exec(d1, d2) && a1 == a2,
        (
            SymNode::CqoVal { w: w1, a: a1 },
            SymNode::CqoVal { w: w2, a: a2 },
        ) => width_eq_exec(w1, w2) && a1 == a2,
        (
            SymNode::AddrVal { base: b1, index: i1, scale: s1, disp: d1, mask: m1 },
            SymNode::AddrVal { base: b2, index: i2, scale: s2, disp: d2, mask: m2 },
        ) => opt_u16_eq_exec(b1, b2) && opt_u16_eq_exec(i1, i2) && s1 == s2 && d1 == d2 && m1 == m2,
        (
            SymNode::MulLo { signed: s1, w: w1, a: a1, b: b1 },
            SymNode::MulLo { signed: s2, w: w2, a: a2, b: b2 },
        ) => s1 == s2 && width_eq_exec(w1, w2) && a1 == a2 && b1 == b2,
        (
            SymNode::MulHi { signed: s1, w: w1, a: a1, b: b1 },
            SymNode::MulHi { signed: s2, w: w2, a: a2, b: b2 },
        ) => s1 == s2 && width_eq_exec(w1, w2) && a1 == a2 && b1 == b2,
        (
            SymNode::DivQuot { signed: s1, w: w1, lo: l1, hi: h1, div: d1 },
            SymNode::DivQuot { signed: s2, w: w2, lo: l2, hi: h2, div: d2 },
        ) => s1 == s2 && width_eq_exec(w1, w2) && l1 == l2 && h1 == h2 && d1 == d2,
        (
            SymNode::DivRem { signed: s1, w: w1, lo: l1, hi: h1, div: d1 },
            SymNode::DivRem { signed: s2, w: w2, lo: l2, hi: h2, div: d2 },
        ) => s1 == s2 && width_eq_exec(w1, w2) && l1 == l2 && h1 == h2 && d1 == d2,
        (
            SymNode::BitSetVal { w: w1, a: a1, bit_off: b1 },
            SymNode::BitSetVal { w: w2, a: a2, bit_off: b2 },
        ) => width_eq_exec(w1, w2) && a1 == a2 && b1 == b2,
        (
            SymNode::Ite { cond: c1, t_val: t1, f_val: f1 },
            SymNode::Ite { cond: c2, t_val: t2, f_val: f2 },
        ) => abs_flag_pub_eq_exec(c1, c2) && t1 == t2 && f1 == f2,
        (SymNode::SetccVal { cond: c1 }, SymNode::SetccVal { cond: c2 }) => abs_flag_pub_eq_exec(c1, c2),
        (
            SymNode::LoadPub { addr: a1, w: w1 },
            SymNode::LoadPub { addr: a2, w: w2 },
        ) => a1 == a2 && width_eq_exec(w1, w2),
        (
            SymNode::PackBytes { b0: x0, b1: x1, b2: x2, b3: x3, b4: x4, b5: x5, b6: x6, b7: x7 },
            SymNode::PackBytes { b0: y0, b1: y1, b2: y2, b3: y3, b4: y4, b5: y5, b6: y6, b7: y7 },
        ) =>
            abs_byte_pub_eq_exec(x0, y0)
            && abs_byte_pub_eq_exec(x1, y1)
            && abs_byte_pub_eq_exec(x2, y2)
            && abs_byte_pub_eq_exec(x3, y3)
            && abs_byte_pub_eq_exec(x4, y4)
            && abs_byte_pub_eq_exec(x5, y5)
            && abs_byte_pub_eq_exec(x6, y6)
            && abs_byte_pub_eq_exec(x7, y7),
        (
            SymNode::AluFlag { bin_op: o1, w: w1, a: a1, b: b1, cf_in: c1, which: f1 },
            SymNode::AluFlag { bin_op: o2, w: w2, a: a2, b: b2, cf_in: c2, which: f2 },
        ) => alu_op_eq_exec(o1, o2) && width_eq_exec(w1, w2) && a1 == a2 && b1 == b2 && abs_flag_pub_eq_exec(c1, c2) && flag_id_eq_exec(f1, f2),
        (
            SymNode::UnaryFlag { un_op: o1, w: w1, a: a1, which: f1 },
            SymNode::UnaryFlag { un_op: o2, w: w2, a: a2, which: f2 },
        ) => unary_op_eq_exec(o1, o2) && width_eq_exec(w1, w2) && a1 == a2 && flag_id_eq_exec(f1, f2),
        (
            SymNode::ShiftFlag { sh_op: o1, w: w1, a: a1, cnt: c1, which: f1 },
            SymNode::ShiftFlag { sh_op: o2, w: w2, a: a2, cnt: c2, which: f2 },
        ) => shift_op_eq_exec(o1, o2) && width_eq_exec(w1, w2) && a1 == a2 && c1 == c2 && flag_id_eq_exec(f1, f2),
        (
            SymNode::DoubleShiftFlag { left: l1, w: w1, dst: d1, src: s1, cnt: c1, which: f1 },
            SymNode::DoubleShiftFlag { left: l2, w: w2, dst: d2, src: s2, cnt: c2, which: f2 },
        ) => l1 == l2 && width_eq_exec(w1, w2) && d1 == d2 && s1 == s2 && c1 == c2 && flag_id_eq_exec(f1, f2),
        (
            SymNode::MulOvf { signed: s1, w: w1, a: a1, b: b1 },
            SymNode::MulOvf { signed: s2, w: w2, a: a2, b: b2 },
        ) => s1 == s2 && width_eq_exec(w1, w2) && a1 == a2 && b1 == b2,
        (
            SymNode::BtCf { w: w1, a: a1, bit_off: b1 },
            SymNode::BtCf { w: w2, a: a2, bit_off: b2 },
        ) => width_eq_exec(w1, w2) && a1 == a2 && b1 == b2,
        (
            SymNode::CondCode { cc: c1, cf: cf1, pf: pf1, zf: zf1, sf: sf1, of: of1 },
            SymNode::CondCode { cc: c2, cf: cf2, pf: pf2, zf: zf2, sf: sf2, of: of2 },
        ) =>
            c1 == c2
            && abs_flag_eq_exec(cf1, cf2)
            && abs_flag_eq_exec(pf1, pf2)
            && abs_flag_eq_exec(zf1, zf2)
            && abs_flag_eq_exec(sf1, sf2)
            && abs_flag_eq_exec(of1, of2),
        _ => false,
    }
}

// ============================================================================
// Well-Formedness Checkers
// ============================================================================

pub open spec fn spec_dummy_arch_flags() -> ArchFlags {
    ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false }
}

pub fn dummy_arch_flags_exec() -> (f: ArchFlags)
    ensures
        f == spec_dummy_arch_flags(),
{
    ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false }
}

pub open spec fn spec_pick_arch_flag(f: ArchFlags, which: FlagId) -> bool {
    match which {
        FlagId::Cf => f.cf,
        FlagId::Pf => f.pf,
        FlagId::Af => f.af,
        FlagId::Zf => f.zf,
        FlagId::Sf => f.sf,
        FlagId::Of => f.of,
    }
}

pub fn pick_arch_flag_exec(f: ArchFlags, which: FlagId) -> (b: bool)
    ensures
        b == spec_pick_arch_flag(f, which),
{
    match which {
        FlagId::Cf => f.cf,
        FlagId::Pf => f.pf,
        FlagId::Af => f.af,
        FlagId::Zf => f.zf,
        FlagId::Sf => f.sf,
        FlagId::Of => f.of,
    }
}

pub open spec fn spec_abs_flag_pub_wf(f: AbsFlagPub, bound: int) -> bool {
    match f {
        AbsFlagPub::Const(_) => true,
        AbsFlagPub::Sym(n) => (n as int) < bound,
    }
}

pub fn check_abs_flag_pub_wf(f: AbsFlagPub, bound: usize) -> (ok: bool)
    ensures
        ok == spec_abs_flag_pub_wf(f, bound as int),
{
    match f {
        AbsFlagPub::Const(_) => true,
        AbsFlagPub::Sym(n) => (n as usize) < bound,
    }
}

pub open spec fn spec_abs_flag_wf(f: AbsFlag, bound: int) -> bool {
    match f {
        AbsFlag::Secret | AbsFlag::Const(_) => true,
        AbsFlag::Sym(n) => (n as int) < bound,
    }
}

pub fn check_abs_flag_wf(f: AbsFlag, bound: usize) -> (ok: bool)
    ensures
        ok == spec_abs_flag_wf(f, bound as int),
{
    match f {
        AbsFlag::Secret | AbsFlag::Const(_) => true,
        AbsFlag::Sym(n) => (n as usize) < bound,
    }
}

pub open spec fn spec_abs_byte_pub_wf(b: AbsBytePub, bound: int) -> bool {
    match b {
        AbsBytePub::Const(_) => true,
        AbsBytePub::SymByte { node, byte_idx } => (node as int) < bound && byte_idx < 8u8,
    }
}

pub fn check_abs_byte_pub_wf(b: AbsBytePub, bound: usize) -> (ok: bool)
    ensures
        ok == spec_abs_byte_pub_wf(b, bound as int),
{
    match b {
        AbsBytePub::Const(_) => true,
        AbsBytePub::SymByte { node, byte_idx } => (node as usize) < bound && byte_idx < 8,
    }
}

pub open spec fn spec_abs_byte_wf(b: AbsByte, bound: int) -> bool {
    match b {
        AbsByte::Secret | AbsByte::Const(_) => true,
        AbsByte::Param(slot) => slot < 128u8,
        AbsByte::CallerXmm(slot) => slot < 160u8,
        AbsByte::PubExpr { node, byte_idx } => (node as int) < bound && byte_idx < 8u8,
    }
}

pub fn check_abs_byte_wf(b: AbsByte, bound: usize) -> (ok: bool)
    ensures
        ok == spec_abs_byte_wf(b, bound as int),
{
    match b {
        AbsByte::Secret | AbsByte::Const(_) => true,
        AbsByte::Param(slot) => slot < 128,
        AbsByte::CallerXmm(slot) => slot < 160,
        AbsByte::PubExpr { node, byte_idx } => (node as usize) < bound && byte_idx < 8,
    }
}

pub open spec fn spec_cond_flags_non_secret(
    cc: u8,
    cf: AbsFlag,
    pf: AbsFlag,
    zf: AbsFlag,
    sf: AbsFlag,
    of: AbsFlag,
) -> bool {
    let low = cc & 0xfu8;
    if low == 0x0u8 || low == 0x1u8 {
        !matches!(of, AbsFlag::Secret)
    } else if low == 0x2u8 || low == 0x3u8 {
        !matches!(cf, AbsFlag::Secret)
    } else if low == 0x4u8 || low == 0x5u8 {
        !matches!(zf, AbsFlag::Secret)
    } else if low == 0x6u8 || low == 0x7u8 {
        !matches!(cf, AbsFlag::Secret) && !matches!(zf, AbsFlag::Secret)
    } else if low == 0x8u8 || low == 0x9u8 {
        !matches!(sf, AbsFlag::Secret)
    } else if low == 0xau8 || low == 0xbu8 {
        !matches!(pf, AbsFlag::Secret)
    } else if low == 0xcu8 || low == 0xdu8 {
        !matches!(sf, AbsFlag::Secret) && !matches!(of, AbsFlag::Secret)
    } else {
        !matches!(zf, AbsFlag::Secret) && !matches!(sf, AbsFlag::Secret) && !matches!(of, AbsFlag::Secret)
    }
}

pub fn check_cond_flags_non_secret(
    cc: u8,
    cf: AbsFlag,
    pf: AbsFlag,
    zf: AbsFlag,
    sf: AbsFlag,
    of: AbsFlag,
) -> (ok: bool)
    ensures
        ok == spec_cond_flags_non_secret(cc, cf, pf, zf, sf, of),
{
    let low = cc & 0xf;
    if low == 0x0 || low == 0x1 {
        !matches!(of, AbsFlag::Secret)
    } else if low == 0x2 || low == 0x3 {
        !matches!(cf, AbsFlag::Secret)
    } else if low == 0x4 || low == 0x5 {
        !matches!(zf, AbsFlag::Secret)
    } else if low == 0x6 || low == 0x7 {
        !matches!(cf, AbsFlag::Secret) && !matches!(zf, AbsFlag::Secret)
    } else if low == 0x8 || low == 0x9 {
        !matches!(sf, AbsFlag::Secret)
    } else if low == 0xa || low == 0xb {
        !matches!(pf, AbsFlag::Secret)
    } else if low == 0xc || low == 0xd {
        !matches!(sf, AbsFlag::Secret) && !matches!(of, AbsFlag::Secret)
    } else {
        !matches!(zf, AbsFlag::Secret) && !matches!(sf, AbsFlag::Secret) && !matches!(of, AbsFlag::Secret)
    }
}

/// Well-formedness of `node` at DAG position `idx` (strictly referencing indices `< idx`).
pub open spec fn spec_node_wf(node: SymNode, idx: int, num_vars: int) -> bool {
    match node {
        SymNode::Const(_) => true,
        SymNode::Var(v) => (v as int) < num_vars,
        SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } =>
            (a as int) < idx && (b as int) < idx && spec_abs_flag_pub_wf(cf_in, idx),
        SymNode::UnaryVal { a, .. }
        | SymNode::UnaryFlag { a, .. }
        | SymNode::SignExt { a, .. }
        | SymNode::CqoVal { a, .. }
        | SymNode::LoadPub { addr: a, .. } => (a as int) < idx,
        SymNode::ShiftVal { a, cnt, .. }
        | SymNode::ShiftFlag { a, cnt, .. }
        | SymNode::MulLo { a, b: cnt, .. }
        | SymNode::MulHi { a, b: cnt, .. }
        | SymNode::MulOvf { a, b: cnt, .. }
        | SymNode::BitSetVal { a, bit_off: cnt, .. }
        | SymNode::BtCf { a, bit_off: cnt, .. } => (a as int) < idx && (cnt as int) < idx,
        SymNode::DoubleShiftVal { dst, src, cnt, .. }
        | SymNode::DoubleShiftFlag { dst, src, cnt, .. }
        | SymNode::DivQuot { lo: dst, hi: src, div: cnt, .. }
        | SymNode::DivRem { lo: dst, hi: src, div: cnt, .. } =>
            (dst as int) < idx && (src as int) < idx && (cnt as int) < idx,
        SymNode::AddrVal { base, index, scale, .. } =>
            (match base { None => true, Some(b) => (b as int) < idx })
            && (match index { None => true, Some(ix) => (ix as int) < idx })
            && (scale == 1u8 || scale == 2u8 || scale == 4u8 || scale == 8u8),
        SymNode::Ite { cond, t_val, f_val } =>
            spec_abs_flag_pub_wf(cond, idx) && (t_val as int) < idx && (f_val as int) < idx,
        SymNode::SetccVal { cond } => spec_abs_flag_pub_wf(cond, idx),
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } =>
            spec_abs_byte_pub_wf(b0, idx)
            && spec_abs_byte_pub_wf(b1, idx)
            && spec_abs_byte_pub_wf(b2, idx)
            && spec_abs_byte_pub_wf(b3, idx)
            && spec_abs_byte_pub_wf(b4, idx)
            && spec_abs_byte_pub_wf(b5, idx)
            && spec_abs_byte_pub_wf(b6, idx)
            && spec_abs_byte_pub_wf(b7, idx),
        SymNode::CondCode { cc, cf, pf, zf, sf, of } =>
            spec_abs_flag_wf(cf, idx)
            && spec_abs_flag_wf(pf, idx)
            && spec_abs_flag_wf(zf, idx)
            && spec_abs_flag_wf(sf, idx)
            && spec_abs_flag_wf(of, idx)
            && spec_cond_flags_non_secret(cc, cf, pf, zf, sf, of),
    }
}

pub fn check_node_wf(node: SymNode, idx: usize, num_vars: u16) -> (ok: bool)
    ensures
        ok == spec_node_wf(node, idx as int, num_vars as int),
{
    match node {
        SymNode::Const(_) => true,
        SymNode::Var(v) => v < num_vars,
        SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } =>
            (a as usize) < idx && (b as usize) < idx && check_abs_flag_pub_wf(cf_in, idx),
        SymNode::UnaryVal { a, .. }
        | SymNode::UnaryFlag { a, .. }
        | SymNode::SignExt { a, .. }
        | SymNode::CqoVal { a, .. }
        | SymNode::LoadPub { addr: a, .. } => (a as usize) < idx,
        SymNode::ShiftVal { a, cnt, .. }
        | SymNode::ShiftFlag { a, cnt, .. }
        | SymNode::MulLo { a, b: cnt, .. }
        | SymNode::MulHi { a, b: cnt, .. }
        | SymNode::MulOvf { a, b: cnt, .. }
        | SymNode::BitSetVal { a, bit_off: cnt, .. }
        | SymNode::BtCf { a, bit_off: cnt, .. } => (a as usize) < idx && (cnt as usize) < idx,
        SymNode::DoubleShiftVal { dst, src, cnt, .. }
        | SymNode::DoubleShiftFlag { dst, src, cnt, .. }
        | SymNode::DivQuot { lo: dst, hi: src, div: cnt, .. }
        | SymNode::DivRem { lo: dst, hi: src, div: cnt, .. } =>
            (dst as usize) < idx && (src as usize) < idx && (cnt as usize) < idx,
        SymNode::AddrVal { base, index, scale, .. } => {
            let bok = match base { None => true, Some(b) => (b as usize) < idx };
            let iok = match index { None => true, Some(ix) => (ix as usize) < idx };
            bok && iok && (scale == 1 || scale == 2 || scale == 4 || scale == 8)
        }
        SymNode::Ite { cond, t_val, f_val } =>
            check_abs_flag_pub_wf(cond, idx) && (t_val as usize) < idx && (f_val as usize) < idx,
        SymNode::SetccVal { cond } => check_abs_flag_pub_wf(cond, idx),
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } =>
            check_abs_byte_pub_wf(b0, idx)
            && check_abs_byte_pub_wf(b1, idx)
            && check_abs_byte_pub_wf(b2, idx)
            && check_abs_byte_pub_wf(b3, idx)
            && check_abs_byte_pub_wf(b4, idx)
            && check_abs_byte_pub_wf(b5, idx)
            && check_abs_byte_pub_wf(b6, idx)
            && check_abs_byte_pub_wf(b7, idx),
        SymNode::CondCode { cc, cf, pf, zf, sf, of } =>
            check_abs_flag_wf(cf, idx)
            && check_abs_flag_wf(pf, idx)
            && check_abs_flag_wf(zf, idx)
            && check_abs_flag_wf(sf, idx)
            && check_abs_flag_wf(of, idx)
            && check_cond_flags_non_secret(cc, cf, pf, zf, sf, of),
    }
}

pub open spec fn spec_nodes_wf(nodes: Seq<SymNode>, num_vars: int) -> bool {
    nodes.len() <= 65535
        && (forall|i: int| 0 <= i < nodes.len() ==> #[trigger] spec_node_wf(nodes[i], i, num_vars))
}

pub fn check_nodes_wf(nodes: &[SymNode], num_vars: u16) -> (ok: bool)
    ensures
        ok == spec_nodes_wf(nodes@, num_vars as int),
{
    if nodes.len() > 65535 {
        return false;
    }
    let mut i: usize = 0;
    while i < nodes.len()
        invariant
            0 <= i <= nodes@.len(),
            nodes@.len() <= 65535,
            forall|j: int| 0 <= j < i ==> #[trigger] spec_node_wf(nodes@[j], j, num_vars as int),
        decreases nodes@.len() - i,
    {
        if !check_node_wf(nodes[i], i, num_vars) {
            proof {
                assert(!spec_node_wf(nodes@[i as int], i as int, num_vars as int));
            }
            return false;
        }
        i += 1;
    }
    true
}

// ============================================================================
// Pure Symbolic Evaluation (`spec_eval_node`) with Opaque Leaf Operators
// ============================================================================

#[verifier::opaque]
pub open spec fn spec_pack_pub_mem(pub_mem: Map<u64, u8>, addr: u64, w: Width) -> u64 {
    let b0 = pub_mem[addr];
    let b1 = if w.spec_bytes() >= 2 { pub_mem[addr.wrapping_add(1u64)] } else { 0u8 };
    let b2 = if w.spec_bytes() >= 4 { pub_mem[addr.wrapping_add(2u64)] } else { 0u8 };
    let b3 = if w.spec_bytes() >= 4 { pub_mem[addr.wrapping_add(3u64)] } else { 0u8 };
    let b4 = if w.spec_bytes() >= 8 { pub_mem[addr.wrapping_add(4u64)] } else { 0u8 };
    let b5 = if w.spec_bytes() >= 8 { pub_mem[addr.wrapping_add(5u64)] } else { 0u8 };
    let b6 = if w.spec_bytes() >= 8 { pub_mem[addr.wrapping_add(6u64)] } else { 0u8 };
    let b7 = if w.spec_bytes() >= 8 { pub_mem[addr.wrapping_add(7u64)] } else { 0u8 };
    spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)
}

#[verifier::opaque]
pub open spec fn spec_eval_alu_val(bin_op: AluOp, w: Width, va: u64, vb: u64, cf_b: bool) -> u64 {
    spec_compute_alu(bin_op, w, va, vb, cf_b, false).0
}

#[verifier::opaque]
pub open spec fn spec_eval_alu_flag(bin_op: AluOp, w: Width, va: u64, vb: u64, cf_b: bool, which: FlagId) -> u64 {
    if spec_pick_arch_flag(spec_compute_alu(bin_op, w, va, vb, cf_b, false).1, which) { 1u64 } else { 0u64 }
}

#[verifier::opaque]
pub open spec fn spec_eval_unary_val(un_op: UnaryOp, w: Width, va: u64) -> u64 {
    spec_compute_unary(un_op, w, va, spec_dummy_arch_flags()).0
}

#[verifier::opaque]
pub open spec fn spec_eval_unary_flag(un_op: UnaryOp, w: Width, va: u64, which: FlagId) -> u64 {
    if spec_pick_arch_flag(spec_compute_unary(un_op, w, va, spec_dummy_arch_flags()).1, which) { 1u64 } else { 0u64 }
}

#[verifier::opaque]
pub open spec fn spec_eval_shift_val(sh_op: ShiftOp, w: Width, va: u64, vc: u64) -> u64 {
    spec_compute_shift(sh_op, w, va, spec_extract_byte(vc, 0), spec_dummy_arch_flags()).0
}

#[verifier::opaque]
pub open spec fn spec_eval_shift_flag(sh_op: ShiftOp, w: Width, va: u64, vc: u64, which: FlagId) -> u64 {
    if spec_pick_arch_flag(spec_compute_shift(sh_op, w, va, spec_extract_byte(vc, 0), spec_dummy_arch_flags()).1, which) { 1u64 } else { 0u64 }
}

#[verifier::opaque]
pub open spec fn spec_eval_dshift_val(left: bool, w: Width, vd: u64, vs: u64, vc: u64) -> u64 {
    spec_compute_double_shift(left, w, vd, vs, spec_extract_byte(vc, 0), spec_dummy_arch_flags()).0
}

#[verifier::opaque]
pub open spec fn spec_eval_dshift_flag(left: bool, w: Width, vd: u64, vs: u64, vc: u64, which: FlagId) -> u64 {
    if spec_pick_arch_flag(spec_compute_double_shift(left, w, vd, vs, spec_extract_byte(vc, 0), spec_dummy_arch_flags()).1, which) { 1u64 } else { 0u64 }
}

#[verifier::opaque]
pub open spec fn spec_eval_mul_lo(signed: bool, w: Width, va: u64, vb: u64) -> u64 {
    spec_compute_mul128(signed, w, va, vb).0
}

#[verifier::opaque]
pub open spec fn spec_eval_mul_hi(signed: bool, w: Width, va: u64, vb: u64) -> u64 {
    spec_compute_mul128(signed, w, va, vb).1
}

#[verifier::opaque]
pub open spec fn spec_eval_mul_ovf(signed: bool, w: Width, va: u64, vb: u64) -> u64 {
    if spec_compute_mul128(signed, w, va, vb).2 { 1u64 } else { 0u64 }
}

#[verifier::opaque]
pub open spec fn spec_eval_cond_node(
    cc: u8,
    rcf: SecBit,
    rpf: SecBit,
    rzf: SecBit,
    rsf: SecBit,
    rof: SecBit,
) -> u64 {
    let rf = RelFlags { cf: rcf, pf: rpf, af: SecBit::Secret, zf: rzf, sf: rsf, of: rof, df: SecBit::Public(false) };
    match spec_eval_cond_ct(rf, cc) {
        SecBit::Public(true) => 1u64,
        _ => 0u64,
    }
}

#[verifier::opaque]
pub open spec fn spec_eval_pack_bytes_u64(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
) -> u64 {
    spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)
}

/// Evaluate node `id` in `nodes` under environment `env`.
/// Terminates unconditionally via `decreases id` because well-formed nodes only
/// reference strictly smaller node indices `< id`.
#[verifier::opaque]
pub open spec fn spec_eval_node(nodes: Seq<SymNode>, id: nat, env: PubEnv) -> u64
    decreases id,
{
    if id >= nodes.len() {
        0u64
    } else {
        match nodes[id as int] {
            SymNode::Const(c) => c,
            SymNode::Var(v) => if (v as int) < env.vars.len() { env.vars[v as int] } else { 0u64 },
            SymNode::AluVal { bin_op, w, a, b, cf_in } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vb = if (b as nat) < id { spec_eval_node(nodes, b as nat, env) } else { 0u64 };
                let cf_b = match cf_in {
                    AbsFlagPub::Const(c) => c,
                    AbsFlagPub::Sym(n) => if (n as nat) < id { spec_eval_node(nodes, n as nat, env) != 0u64 } else { false },
                };
                spec_eval_alu_val(bin_op, w, va, vb, cf_b)
            }
            SymNode::UnaryVal { un_op, w, a } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                spec_eval_unary_val(un_op, w, va)
            }
            SymNode::ShiftVal { sh_op, w, a, cnt } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vc = if (cnt as nat) < id { spec_eval_node(nodes, cnt as nat, env) } else { 0u64 };
                spec_eval_shift_val(sh_op, w, va, vc)
            }
            SymNode::DoubleShiftVal { left, w, dst, src, cnt } => {
                let vd = if (dst as nat) < id { spec_eval_node(nodes, dst as nat, env) } else { 0u64 };
                let vs = if (src as nat) < id { spec_eval_node(nodes, src as nat, env) } else { 0u64 };
                let vc = if (cnt as nat) < id { spec_eval_node(nodes, cnt as nat, env) } else { 0u64 };
                spec_eval_dshift_val(left, w, vd, vs, vc)
            }
            SymNode::SignExt { src_w, dst_w, a } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                spec_sign_extend(va, src_w, dst_w)
            }
            SymNode::CqoVal { w, a } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                if (va & spec_width_sign_bit(w)) != 0u64 { spec_width_mask(w) } else { 0u64 }
            }
            SymNode::AddrVal { base, index, scale, disp, mask } => {
                let bv = match base {
                    None => 0u64,
                    Some(b) => if (b as nat) < id { spec_eval_node(nodes, b as nat, env) } else { 0u64 },
                };
                let iv = match index {
                    None => 0u64,
                    Some(ix) => if (ix as nat) < id {
                        spec_eval_node(nodes, ix as nat, env).wrapping_mul(scale as u64)
                    } else {
                        0u64
                    },
                };
                (bv.wrapping_add(iv).wrapping_add(disp)) & mask
            }
            SymNode::MulLo { signed, w, a, b } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vb = if (b as nat) < id { spec_eval_node(nodes, b as nat, env) } else { 0u64 };
                spec_eval_mul_lo(signed, w, va, vb)
            }
            SymNode::MulHi { signed, w, a, b } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vb = if (b as nat) < id { spec_eval_node(nodes, b as nat, env) } else { 0u64 };
                spec_eval_mul_hi(signed, w, va, vb)
            }
            SymNode::DivQuot { signed, w, lo, hi, div } => {
                let vlo = if (lo as nat) < id { spec_eval_node(nodes, lo as nat, env) } else { 0u64 };
                let vhi = if (hi as nat) < id { spec_eval_node(nodes, hi as nat, env) } else { 0u64 };
                let vd = if (div as nat) < id { spec_eval_node(nodes, div as nat, env) } else { 0u64 };
                match spec_compute_div(signed, w, vlo, vhi, vd) {
                    Some((q, _r)) => q,
                    None => 0u64,
                }
            }
            SymNode::DivRem { signed, w, lo, hi, div } => {
                let vlo = if (lo as nat) < id { spec_eval_node(nodes, lo as nat, env) } else { 0u64 };
                let vhi = if (hi as nat) < id { spec_eval_node(nodes, hi as nat, env) } else { 0u64 };
                let vd = if (div as nat) < id { spec_eval_node(nodes, div as nat, env) } else { 0u64 };
                match spec_compute_div(signed, w, vlo, vhi, vd) {
                    Some((_q, r)) => r,
                    None => 0u64,
                }
            }
            SymNode::BitSetVal { w, a, bit_off } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vb = if (bit_off as nat) < id { spec_eval_node(nodes, bit_off as nat, env) } else { 0u64 };
                let bidx = vb & spec_width_bits(w).wrapping_sub(1u64);
                (va | (1u64 << bidx)) & spec_width_mask(w)
            }
            SymNode::Ite { cond, t_val, f_val } => {
                let cb = match cond {
                    AbsFlagPub::Const(c) => c,
                    AbsFlagPub::Sym(n) => if (n as nat) < id { spec_eval_node(nodes, n as nat, env) != 0u64 } else { false },
                };
                let vt = if (t_val as nat) < id { spec_eval_node(nodes, t_val as nat, env) } else { 0u64 };
                let vf = if (f_val as nat) < id { spec_eval_node(nodes, f_val as nat, env) } else { 0u64 };
                if cb { vt } else { vf }
            }
            SymNode::SetccVal { cond } => {
                let cb = match cond {
                    AbsFlagPub::Const(c) => c,
                    AbsFlagPub::Sym(n) => if (n as nat) < id { spec_eval_node(nodes, n as nat, env) != 0u64 } else { false },
                };
                if cb { 1u64 } else { 0u64 }
            }
            SymNode::LoadPub { addr, w } => {
                let ea = if (addr as nat) < id { spec_eval_node(nodes, addr as nat, env) } else { 0u64 };
                spec_pack_pub_mem(env.pub_mem, ea, w)
            }
            SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
                let ev0 = match b0 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
                let ev1 = match b1 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
                let ev2 = match b2 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
                let ev3 = match b3 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
                let ev4 = match b4 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
                let ev5 = match b5 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
                let ev6 = match b6 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
                let ev7 = match b7 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < id { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
                spec_eval_pack_bytes_u64(ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7)
            }
            SymNode::AluFlag { bin_op, w, a, b, cf_in, which } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vb = if (b as nat) < id { spec_eval_node(nodes, b as nat, env) } else { 0u64 };
                let cf_b = match cf_in {
                    AbsFlagPub::Const(c) => c,
                    AbsFlagPub::Sym(n) => if (n as nat) < id { spec_eval_node(nodes, n as nat, env) != 0u64 } else { false },
                };
                spec_eval_alu_flag(bin_op, w, va, vb, cf_b, which)
            }
            SymNode::UnaryFlag { un_op, w, a, which } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                spec_eval_unary_flag(un_op, w, va, which)
            }
            SymNode::ShiftFlag { sh_op, w, a, cnt, which } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vc = if (cnt as nat) < id { spec_eval_node(nodes, cnt as nat, env) } else { 0u64 };
                spec_eval_shift_flag(sh_op, w, va, vc, which)
            }
            SymNode::DoubleShiftFlag { left, w, dst, src, cnt, which } => {
                let vd = if (dst as nat) < id { spec_eval_node(nodes, dst as nat, env) } else { 0u64 };
                let vs = if (src as nat) < id { spec_eval_node(nodes, src as nat, env) } else { 0u64 };
                let vc = if (cnt as nat) < id { spec_eval_node(nodes, cnt as nat, env) } else { 0u64 };
                spec_eval_dshift_flag(left, w, vd, vs, vc, which)
            }
            SymNode::MulOvf { signed, w, a, b } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vb = if (b as nat) < id { spec_eval_node(nodes, b as nat, env) } else { 0u64 };
                spec_eval_mul_ovf(signed, w, va, vb)
            }
            SymNode::BtCf { w, a, bit_off } => {
                let va = if (a as nat) < id { spec_eval_node(nodes, a as nat, env) } else { 0u64 };
                let vb = if (bit_off as nat) < id { spec_eval_node(nodes, bit_off as nat, env) } else { 0u64 };
                let bidx = vb & spec_width_bits(w).wrapping_sub(1u64);
                if ((va >> bidx) & 1u64) != 0u64 { 1u64 } else { 0u64 }
            }
            SymNode::CondCode { cc, cf, pf, zf, sf, of } => {
                let rcf = match cf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } };
                let rpf = match pf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } };
                let rzf = match zf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } };
                let rsf = match sf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } };
                let rof = match of { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(b) => SecBit::Public(b), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes, n as nat, env) != 0u64) } else { SecBit::Secret } };
                spec_eval_cond_node(cc, rcf, rpf, rzf, rsf, rof)
            }
        }
    }
}

pub open spec fn spec_eval_flag_node(nodes: Seq<SymNode>, id: nat, env: PubEnv) -> bool {
    spec_eval_node(nodes, id, env) != 0u64
}

pub open spec fn spec_eval_abs_flag_pub(nodes: Seq<SymNode>, f: AbsFlagPub, env: PubEnv) -> bool {
    match f {
        AbsFlagPub::Const(b) => b,
        AbsFlagPub::Sym(n) => spec_eval_flag_node(nodes, n as nat, env),
    }
}

pub open spec fn spec_instantiate_flag(nodes: Seq<SymNode>, f: AbsFlag, env: PubEnv) -> SecBit {
    match f {
        AbsFlag::Secret => SecBit::Secret,
        AbsFlag::Const(b) => SecBit::Public(b),
        AbsFlag::Sym(n) => SecBit::Public(spec_eval_flag_node(nodes, n as nat, env)),
    }
}

pub open spec fn spec_instantiate_flags(nodes: Seq<SymNode>, sf: SymFlags, env: PubEnv) -> RelFlags {
    RelFlags {
        cf: spec_instantiate_flag(nodes, sf.cf, env),
        pf: spec_instantiate_flag(nodes, sf.pf, env),
        af: spec_instantiate_flag(nodes, sf.af, env),
        zf: spec_instantiate_flag(nodes, sf.zf, env),
        sf: spec_instantiate_flag(nodes, sf.sf, env),
        of: spec_instantiate_flag(nodes, sf.of, env),
        df: spec_instantiate_flag(nodes, sf.df, env),
    }
}

pub open spec fn spec_instantiate_byte(nodes: Seq<SymNode>, b: AbsByte, env: PubEnv) -> SecByte {
    match b {
        AbsByte::Secret => SecByte::Secret,
        AbsByte::Const(v) => SecByte::Public(v),
        AbsByte::Param(slot) => SecByte::Param(slot),
        AbsByte::CallerXmm(slot) => SecByte::CallerXmm(slot),
        AbsByte::PubExpr { node, byte_idx } =>
            SecByte::Public(spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int)),
    }
}

pub open spec fn spec_instantiate_word(nodes: Seq<SymNode>, w: AbsWord, env: PubEnv) -> SecWord {
    SecWord {
        bytes: [
            spec_instantiate_byte(nodes, w.bytes[0], env),
            spec_instantiate_byte(nodes, w.bytes[1], env),
            spec_instantiate_byte(nodes, w.bytes[2], env),
            spec_instantiate_byte(nodes, w.bytes[3], env),
            spec_instantiate_byte(nodes, w.bytes[4], env),
            spec_instantiate_byte(nodes, w.bytes[5], env),
            spec_instantiate_byte(nodes, w.bytes[6], env),
            spec_instantiate_byte(nodes, w.bytes[7], env),
        ],
    }
}

/// Prefix invariance of `spec_eval_node`: if `prefix` is a prefix of `full`,
/// every node in `0..prefix.len()` evaluates identically in `prefix` and `full`.
pub proof fn lemma_eval_node_prefix(
    prefix: Seq<SymNode>,
    full: Seq<SymNode>,
    id: nat,
    env: PubEnv,
)
    requires
        prefix.len() <= full.len(),
        forall|i: int| 0 <= i < prefix.len() ==> #[trigger] full[i] == prefix[i],
        id < prefix.len(),
    ensures
        spec_eval_node(full, id, env) == spec_eval_node(prefix, id, env),
    decreases id,
{
    reveal(spec_eval_node);
    assert(full[id as int] == prefix[id as int]);
    match prefix[id as int] {
        SymNode::Const(_) | SymNode::Var(_) => {}
        SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
            if (a as nat) < id { lemma_eval_node_prefix(prefix, full, a as nat, env); }
            if (b as nat) < id { lemma_eval_node_prefix(prefix, full, b as nat, env); }
            if let AbsFlagPub::Sym(n) = cf_in {
                if (n as nat) < id { lemma_eval_node_prefix(prefix, full, n as nat, env); }
            }
        }
        SymNode::UnaryVal { a, .. }
        | SymNode::UnaryFlag { a, .. }
        | SymNode::SignExt { a, .. }
        | SymNode::CqoVal { a, .. }
        | SymNode::LoadPub { addr: a, .. } => {
            if (a as nat) < id { lemma_eval_node_prefix(prefix, full, a as nat, env); }
        }
        SymNode::ShiftVal { a, cnt, .. }
        | SymNode::ShiftFlag { a, cnt, .. }
        | SymNode::MulLo { a, b: cnt, .. }
        | SymNode::MulHi { a, b: cnt, .. }
        | SymNode::MulOvf { a, b: cnt, .. }
        | SymNode::BitSetVal { a, bit_off: cnt, .. }
        | SymNode::BtCf { a, bit_off: cnt, .. } => {
            if (a as nat) < id { lemma_eval_node_prefix(prefix, full, a as nat, env); }
            if (cnt as nat) < id { lemma_eval_node_prefix(prefix, full, cnt as nat, env); }
        }
        SymNode::DoubleShiftVal { dst, src, cnt, .. }
        | SymNode::DoubleShiftFlag { dst, src, cnt, .. }
        | SymNode::DivQuot { lo: dst, hi: src, div: cnt, .. }
        | SymNode::DivRem { lo: dst, hi: src, div: cnt, .. } => {
            if (dst as nat) < id { lemma_eval_node_prefix(prefix, full, dst as nat, env); }
            if (src as nat) < id { lemma_eval_node_prefix(prefix, full, src as nat, env); }
            if (cnt as nat) < id { lemma_eval_node_prefix(prefix, full, cnt as nat, env); }
        }
        SymNode::AddrVal { base, index, .. } => {
            if let Some(b) = base {
                if (b as nat) < id { lemma_eval_node_prefix(prefix, full, b as nat, env); }
            }
            if let Some(ix) = index {
                if (ix as nat) < id { lemma_eval_node_prefix(prefix, full, ix as nat, env); }
            }
        }
        SymNode::Ite { cond, t_val, f_val } => {
            if let AbsFlagPub::Sym(n) = cond {
                if (n as nat) < id { lemma_eval_node_prefix(prefix, full, n as nat, env); }
            }
            if (t_val as nat) < id { lemma_eval_node_prefix(prefix, full, t_val as nat, env); }
            if (f_val as nat) < id { lemma_eval_node_prefix(prefix, full, f_val as nat, env); }
        }
        SymNode::SetccVal { cond } => {
            if let AbsFlagPub::Sym(n) = cond {
                if (n as nat) < id { lemma_eval_node_prefix(prefix, full, n as nat, env); }
            }
        }
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
            if let AbsBytePub::SymByte { node, .. } = b0 { if (node as nat) < id { lemma_eval_node_prefix(prefix, full, node as nat, env); } }
            if let AbsBytePub::SymByte { node, .. } = b1 { if (node as nat) < id { lemma_eval_node_prefix(prefix, full, node as nat, env); } }
            if let AbsBytePub::SymByte { node, .. } = b2 { if (node as nat) < id { lemma_eval_node_prefix(prefix, full, node as nat, env); } }
            if let AbsBytePub::SymByte { node, .. } = b3 { if (node as nat) < id { lemma_eval_node_prefix(prefix, full, node as nat, env); } }
            if let AbsBytePub::SymByte { node, .. } = b4 { if (node as nat) < id { lemma_eval_node_prefix(prefix, full, node as nat, env); } }
            if let AbsBytePub::SymByte { node, .. } = b5 { if (node as nat) < id { lemma_eval_node_prefix(prefix, full, node as nat, env); } }
            if let AbsBytePub::SymByte { node, .. } = b6 { if (node as nat) < id { lemma_eval_node_prefix(prefix, full, node as nat, env); } }
            if let AbsBytePub::SymByte { node, .. } = b7 { if (node as nat) < id { lemma_eval_node_prefix(prefix, full, node as nat, env); } }
        }
        SymNode::CondCode { cf, pf, zf, sf, of, .. } => {
            if let AbsFlag::Sym(n) = cf { if (n as nat) < id { lemma_eval_node_prefix(prefix, full, n as nat, env); } }
            if let AbsFlag::Sym(n) = pf { if (n as nat) < id { lemma_eval_node_prefix(prefix, full, n as nat, env); } }
            if let AbsFlag::Sym(n) = zf { if (n as nat) < id { lemma_eval_node_prefix(prefix, full, n as nat, env); } }
            if let AbsFlag::Sym(n) = sf { if (n as nat) < id { lemma_eval_node_prefix(prefix, full, n as nat, env); } }
            if let AbsFlag::Sym(n) = of { if (n as nat) < id { lemma_eval_node_prefix(prefix, full, n as nat, env); } }
        }
    }
}

/// Environment variable prefix invariance: if `nodes` is well-formed over `num_vars`,
/// `spec_eval_node` depends ONLY on `env.vars[0..num_vars]` and `env.pub_mem`.
pub proof fn lemma_eval_node_env_prefix(
    nodes: Seq<SymNode>,
    num_vars: nat,
    id: nat,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars as int),
        env1.vars.len() >= num_vars,
        env2.vars.len() >= num_vars,
        forall|v: int| 0 <= v < num_vars ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
        id < nodes.len(),
    ensures
        spec_eval_node(nodes, id, env1) == spec_eval_node(nodes, id, env2),
    decreases id,
{
    reveal(spec_eval_node);
    assert(spec_node_wf(nodes[id as int], id as int, num_vars as int));
    match nodes[id as int] {
        SymNode::Const(_) => {}
        SymNode::Var(v) => {
            assert(env1.vars[v as int] == env2.vars[v as int]);
        }
        SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
            lemma_eval_node_env_prefix(nodes, num_vars, a as nat, env1, env2);
            lemma_eval_node_env_prefix(nodes, num_vars, b as nat, env1, env2);
            if let AbsFlagPub::Sym(n) = cf_in {
                lemma_eval_node_env_prefix(nodes, num_vars, n as nat, env1, env2);
            }
        }
        SymNode::UnaryVal { a, .. }
        | SymNode::UnaryFlag { a, .. }
        | SymNode::SignExt { a, .. }
        | SymNode::CqoVal { a, .. }
        | SymNode::LoadPub { addr: a, .. } => {
            lemma_eval_node_env_prefix(nodes, num_vars, a as nat, env1, env2);
        }
        SymNode::ShiftVal { a, cnt, .. }
        | SymNode::ShiftFlag { a, cnt, .. }
        | SymNode::MulLo { a, b: cnt, .. }
        | SymNode::MulHi { a, b: cnt, .. }
        | SymNode::MulOvf { a, b: cnt, .. }
        | SymNode::BitSetVal { a, bit_off: cnt, .. }
        | SymNode::BtCf { a, bit_off: cnt, .. } => {
            lemma_eval_node_env_prefix(nodes, num_vars, a as nat, env1, env2);
            lemma_eval_node_env_prefix(nodes, num_vars, cnt as nat, env1, env2);
        }
        SymNode::DoubleShiftVal { dst, src, cnt, .. }
        | SymNode::DoubleShiftFlag { dst, src, cnt, .. }
        | SymNode::DivQuot { lo: dst, hi: src, div: cnt, .. }
        | SymNode::DivRem { lo: dst, hi: src, div: cnt, .. } => {
            lemma_eval_node_env_prefix(nodes, num_vars, dst as nat, env1, env2);
            lemma_eval_node_env_prefix(nodes, num_vars, src as nat, env1, env2);
            lemma_eval_node_env_prefix(nodes, num_vars, cnt as nat, env1, env2);
        }
        SymNode::AddrVal { base, index, .. } => {
            if let Some(b) = base { lemma_eval_node_env_prefix(nodes, num_vars, b as nat, env1, env2); }
            if let Some(ix) = index { lemma_eval_node_env_prefix(nodes, num_vars, ix as nat, env1, env2); }
        }
        SymNode::Ite { cond, t_val, f_val } => {
            if let AbsFlagPub::Sym(n) = cond { lemma_eval_node_env_prefix(nodes, num_vars, n as nat, env1, env2); }
            lemma_eval_node_env_prefix(nodes, num_vars, t_val as nat, env1, env2);
            lemma_eval_node_env_prefix(nodes, num_vars, f_val as nat, env1, env2);
        }
        SymNode::SetccVal { cond } => {
            if let AbsFlagPub::Sym(n) = cond { lemma_eval_node_env_prefix(nodes, num_vars, n as nat, env1, env2); }
        }
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
            if let AbsBytePub::SymByte { node, .. } = b0 { lemma_eval_node_env_prefix(nodes, num_vars, node as nat, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b1 { lemma_eval_node_env_prefix(nodes, num_vars, node as nat, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b2 { lemma_eval_node_env_prefix(nodes, num_vars, node as nat, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b3 { lemma_eval_node_env_prefix(nodes, num_vars, node as nat, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b4 { lemma_eval_node_env_prefix(nodes, num_vars, node as nat, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b5 { lemma_eval_node_env_prefix(nodes, num_vars, node as nat, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b6 { lemma_eval_node_env_prefix(nodes, num_vars, node as nat, env1, env2); }
            if let AbsBytePub::SymByte { node, .. } = b7 { lemma_eval_node_env_prefix(nodes, num_vars, node as nat, env1, env2); }
        }
        SymNode::CondCode { cf, pf, zf, sf, of, .. } => {
            if let AbsFlag::Sym(n) = cf { lemma_eval_node_env_prefix(nodes, num_vars, n as nat, env1, env2); }
            if let AbsFlag::Sym(n) = pf { lemma_eval_node_env_prefix(nodes, num_vars, n as nat, env1, env2); }
            if let AbsFlag::Sym(n) = zf { lemma_eval_node_env_prefix(nodes, num_vars, n as nat, env1, env2); }
            if let AbsFlag::Sym(n) = sf { lemma_eval_node_env_prefix(nodes, num_vars, n as nat, env1, env2); }
            if let AbsFlag::Sym(n) = of { lemma_eval_node_env_prefix(nodes, num_vars, n as nat, env1, env2); }
        }
    }
}

// ============================================================================
// Homomorphic Node DAG Embedding Across Edges & Calls
// ============================================================================

/// Unconditional invariance of `spec_eval_node` when `vars` and `pub_mem` match
/// (so updating `rw_pub_mem` leaves every `SymNode` evaluation identical!).
pub proof fn lemma_eval_node_same_sym(
    nodes: Seq<SymNode>,
    id: nat,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_eval_node(nodes, id, env1) == spec_eval_node(nodes, id, env2),
    decreases id,
{
    reveal(spec_eval_node);
    if id < nodes.len() {
        match nodes[id as int] {
            SymNode::Const(_) | SymNode::Var(_) => {}
            SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
                if (a as nat) < id { lemma_eval_node_same_sym(nodes, a as nat, env1, env2); }
                if (b as nat) < id { lemma_eval_node_same_sym(nodes, b as nat, env1, env2); }
                if let AbsFlagPub::Sym(n) = cf_in {
                    if (n as nat) < id { lemma_eval_node_same_sym(nodes, n as nat, env1, env2); }
                }
            }
            SymNode::UnaryVal { a, .. }
            | SymNode::UnaryFlag { a, .. }
            | SymNode::SignExt { a, .. }
            | SymNode::CqoVal { a, .. }
            | SymNode::LoadPub { addr: a, .. } => {
                if (a as nat) < id { lemma_eval_node_same_sym(nodes, a as nat, env1, env2); }
            }
            SymNode::ShiftVal { a, cnt, .. }
            | SymNode::ShiftFlag { a, cnt, .. }
            | SymNode::MulLo { a, b: cnt, .. }
            | SymNode::MulHi { a, b: cnt, .. }
            | SymNode::MulOvf { a, b: cnt, .. }
            | SymNode::BitSetVal { a, bit_off: cnt, .. }
            | SymNode::BtCf { a, bit_off: cnt, .. } => {
                if (a as nat) < id { lemma_eval_node_same_sym(nodes, a as nat, env1, env2); }
                if (cnt as nat) < id { lemma_eval_node_same_sym(nodes, cnt as nat, env1, env2); }
            }
            SymNode::DoubleShiftVal { dst, src, cnt, .. }
            | SymNode::DoubleShiftFlag { dst, src, cnt, .. }
            | SymNode::DivQuot { lo: dst, hi: src, div: cnt, .. }
            | SymNode::DivRem { lo: dst, hi: src, div: cnt, .. } => {
                if (dst as nat) < id { lemma_eval_node_same_sym(nodes, dst as nat, env1, env2); }
                if (src as nat) < id { lemma_eval_node_same_sym(nodes, src as nat, env1, env2); }
                if (cnt as nat) < id { lemma_eval_node_same_sym(nodes, cnt as nat, env1, env2); }
            }
            SymNode::AddrVal { base, index, .. } => {
                if let Some(b) = base {
                    if (b as nat) < id { lemma_eval_node_same_sym(nodes, b as nat, env1, env2); }
                }
                if let Some(ix) = index {
                    if (ix as nat) < id { lemma_eval_node_same_sym(nodes, ix as nat, env1, env2); }
                }
            }
            SymNode::Ite { cond, t_val, f_val } => {
                if let AbsFlagPub::Sym(n) = cond {
                    if (n as nat) < id { lemma_eval_node_same_sym(nodes, n as nat, env1, env2); }
                }
                if (t_val as nat) < id { lemma_eval_node_same_sym(nodes, t_val as nat, env1, env2); }
                if (f_val as nat) < id { lemma_eval_node_same_sym(nodes, f_val as nat, env1, env2); }
            }
            SymNode::SetccVal { cond } => {
                if let AbsFlagPub::Sym(n) = cond {
                    if (n as nat) < id { lemma_eval_node_same_sym(nodes, n as nat, env1, env2); }
                }
            }
            SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
                if let AbsBytePub::SymByte { node, .. } = b0 { if (node as nat) < id { lemma_eval_node_same_sym(nodes, node as nat, env1, env2); } }
                if let AbsBytePub::SymByte { node, .. } = b1 { if (node as nat) < id { lemma_eval_node_same_sym(nodes, node as nat, env1, env2); } }
                if let AbsBytePub::SymByte { node, .. } = b2 { if (node as nat) < id { lemma_eval_node_same_sym(nodes, node as nat, env1, env2); } }
                if let AbsBytePub::SymByte { node, .. } = b3 { if (node as nat) < id { lemma_eval_node_same_sym(nodes, node as nat, env1, env2); } }
                if let AbsBytePub::SymByte { node, .. } = b4 { if (node as nat) < id { lemma_eval_node_same_sym(nodes, node as nat, env1, env2); } }
                if let AbsBytePub::SymByte { node, .. } = b5 { if (node as nat) < id { lemma_eval_node_same_sym(nodes, node as nat, env1, env2); } }
                if let AbsBytePub::SymByte { node, .. } = b6 { if (node as nat) < id { lemma_eval_node_same_sym(nodes, node as nat, env1, env2); } }
                if let AbsBytePub::SymByte { node, .. } = b7 { if (node as nat) < id { lemma_eval_node_same_sym(nodes, node as nat, env1, env2); } }
            }
            SymNode::CondCode { cf, pf, zf, sf, of, .. } => {
                if let AbsFlag::Sym(n) = cf { if (n as nat) < id { lemma_eval_node_same_sym(nodes, n as nat, env1, env2); } }
                if let AbsFlag::Sym(n) = pf { if (n as nat) < id { lemma_eval_node_same_sym(nodes, n as nat, env1, env2); } }
                if let AbsFlag::Sym(n) = zf { if (n as nat) < id { lemma_eval_node_same_sym(nodes, n as nat, env1, env2); } }
                if let AbsFlag::Sym(n) = sf { if (n as nat) < id { lemma_eval_node_same_sym(nodes, n as nat, env1, env2); } }
                if let AbsFlag::Sym(n) = of { if (n as nat) < id { lemma_eval_node_same_sym(nodes, n as nat, env1, env2); } }
            }
        }
    }
}

pub open spec fn spec_subst_env(
    src_nodes: Seq<SymNode>,
    var_subst: Seq<u16>,
    env_src: PubEnv,
) -> PubEnv {
    PubEnv {
        vars: Seq::new(var_subst.len(), |v: int| spec_eval_node(src_nodes, var_subst[v] as nat, env_src)),
        pub_mem: env_src.pub_mem,
        rw_pub_mem: env_src.rw_pub_mem,
    }
}

pub open spec fn spec_map_flag_pub(f: AbsFlagPub, node_map: Seq<u16>) -> AbsFlagPub {
    match f {
        AbsFlagPub::Const(b) => AbsFlagPub::Const(b),
        AbsFlagPub::Sym(n) => AbsFlagPub::Sym(node_map[n as int]),
    }
}

pub fn map_flag_pub_exec(f: AbsFlagPub, node_map: &[u16]) -> (out: AbsFlagPub)
    requires
        match f { AbsFlagPub::Const(_) => true, AbsFlagPub::Sym(n) => (n as int) < node_map@.len() },
    ensures
        out == spec_map_flag_pub(f, node_map@),
{
    match f {
        AbsFlagPub::Const(b) => AbsFlagPub::Const(b),
        AbsFlagPub::Sym(n) => AbsFlagPub::Sym(node_map[n as usize]),
    }
}

pub open spec fn spec_map_flag(f: AbsFlag, node_map: Seq<u16>) -> AbsFlag {
    match f {
        AbsFlag::Secret => AbsFlag::Secret,
        AbsFlag::Const(b) => AbsFlag::Const(b),
        AbsFlag::Sym(n) => AbsFlag::Sym(node_map[n as int]),
    }
}

pub fn map_flag_exec(f: AbsFlag, node_map: &[u16]) -> (out: AbsFlag)
    requires
        match f { AbsFlag::Secret | AbsFlag::Const(_) => true, AbsFlag::Sym(n) => (n as int) < node_map@.len() },
    ensures
        out == spec_map_flag(f, node_map@),
{
    match f {
        AbsFlag::Secret => AbsFlag::Secret,
        AbsFlag::Const(b) => AbsFlag::Const(b),
        AbsFlag::Sym(n) => AbsFlag::Sym(node_map[n as usize]),
    }
}

pub open spec fn spec_map_byte_pub(b: AbsBytePub, node_map: Seq<u16>) -> AbsBytePub {
    match b {
        AbsBytePub::Const(c) => AbsBytePub::Const(c),
        AbsBytePub::SymByte { node, byte_idx } => AbsBytePub::SymByte {
            node: node_map[node as int],
            byte_idx,
        },
    }
}

pub fn map_byte_pub_exec(b: AbsBytePub, node_map: &[u16]) -> (out: AbsBytePub)
    requires
        match b { AbsBytePub::Const(_) => true, AbsBytePub::SymByte { node, .. } => (node as int) < node_map@.len() },
    ensures
        out == spec_map_byte_pub(b, node_map@),
{
    match b {
        AbsBytePub::Const(c) => AbsBytePub::Const(c),
        AbsBytePub::SymByte { node, byte_idx } => AbsBytePub::SymByte {
            node: node_map[node as usize],
            byte_idx,
        },
    }
}

#[verifier::opaque]
pub open spec fn spec_node_embed_match_ok(
    dst_node: SymNode,
    m_u16: u16,
    src_nodes: Seq<SymNode>,
    var_subst: Seq<u16>,
    node_map: Seq<u16>,
) -> bool {
    let m = m_u16 as int;
    match dst_node {
        SymNode::Const(c) => src_nodes[m] == SymNode::Const(c),
        SymNode::Var(v) => (v as int) < var_subst.len() && m_u16 == var_subst[v as int],
        SymNode::AluVal { bin_op, w, a, b, cf_in } =>
            src_nodes[m] == SymNode::AluVal {
                bin_op, w, a: node_map[a as int], b: node_map[b as int],
                cf_in: spec_map_flag_pub(cf_in, node_map),
            },
        SymNode::UnaryVal { un_op, w, a } =>
            src_nodes[m] == SymNode::UnaryVal { un_op, w, a: node_map[a as int] },
        SymNode::ShiftVal { sh_op, w, a, cnt } =>
            src_nodes[m] == SymNode::ShiftVal { sh_op, w, a: node_map[a as int], cnt: node_map[cnt as int] },
        SymNode::DoubleShiftVal { left, w, dst, src, cnt } =>
            src_nodes[m] == SymNode::DoubleShiftVal {
                left, w, dst: node_map[dst as int], src: node_map[src as int], cnt: node_map[cnt as int],
            },
        SymNode::SignExt { src_w, dst_w, a } =>
            src_nodes[m] == SymNode::SignExt { src_w, dst_w, a: node_map[a as int] },
        SymNode::CqoVal { w, a } =>
            src_nodes[m] == SymNode::CqoVal { w, a: node_map[a as int] },
        SymNode::AddrVal { base, index, scale, disp, mask } =>
            src_nodes[m] == SymNode::AddrVal {
                base: match base { None => None, Some(b) => Some(node_map[b as int]) },
                index: match index { None => None, Some(ix) => Some(node_map[ix as int]) },
                scale, disp, mask,
            },
        SymNode::MulLo { signed, w, a, b } =>
            src_nodes[m] == SymNode::MulLo { signed, w, a: node_map[a as int], b: node_map[b as int] },
        SymNode::MulHi { signed, w, a, b } =>
            src_nodes[m] == SymNode::MulHi { signed, w, a: node_map[a as int], b: node_map[b as int] },
        SymNode::DivQuot { signed, w, lo, hi, div } =>
            src_nodes[m] == SymNode::DivQuot {
                signed, w, lo: node_map[lo as int], hi: node_map[hi as int], div: node_map[div as int],
            },
        SymNode::DivRem { signed, w, lo, hi, div } =>
            src_nodes[m] == SymNode::DivRem {
                signed, w, lo: node_map[lo as int], hi: node_map[hi as int], div: node_map[div as int],
            },
        SymNode::BitSetVal { w, a, bit_off } =>
            src_nodes[m] == SymNode::BitSetVal { w, a: node_map[a as int], bit_off: node_map[bit_off as int] },
        SymNode::Ite { cond, t_val, f_val } =>
            src_nodes[m] == SymNode::Ite {
                cond: spec_map_flag_pub(cond, node_map),
                t_val: node_map[t_val as int],
                f_val: node_map[f_val as int],
            },
        SymNode::SetccVal { cond } =>
            src_nodes[m] == SymNode::SetccVal { cond: spec_map_flag_pub(cond, node_map) },
        SymNode::LoadPub { addr, w } =>
            src_nodes[m] == SymNode::LoadPub { addr: node_map[addr as int], w },
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } =>
            src_nodes[m] == SymNode::PackBytes {
                b0: spec_map_byte_pub(b0, node_map),
                b1: spec_map_byte_pub(b1, node_map),
                b2: spec_map_byte_pub(b2, node_map),
                b3: spec_map_byte_pub(b3, node_map),
                b4: spec_map_byte_pub(b4, node_map),
                b5: spec_map_byte_pub(b5, node_map),
                b6: spec_map_byte_pub(b6, node_map),
                b7: spec_map_byte_pub(b7, node_map),
            },
        SymNode::AluFlag { bin_op, w, a, b, cf_in, which } =>
            src_nodes[m] == SymNode::AluFlag {
                bin_op, w, a: node_map[a as int], b: node_map[b as int],
                cf_in: spec_map_flag_pub(cf_in, node_map), which,
            },
        SymNode::UnaryFlag { un_op, w, a, which } =>
            src_nodes[m] == SymNode::UnaryFlag { un_op, w, a: node_map[a as int], which },
        SymNode::ShiftFlag { sh_op, w, a, cnt, which } =>
            src_nodes[m] == SymNode::ShiftFlag { sh_op, w, a: node_map[a as int], cnt: node_map[cnt as int], which },
        SymNode::DoubleShiftFlag { left, w, dst, src, cnt, which } =>
            src_nodes[m] == SymNode::DoubleShiftFlag {
                left, w, dst: node_map[dst as int], src: node_map[src as int], cnt: node_map[cnt as int], which,
            },
        SymNode::MulOvf { signed, w, a, b } =>
            src_nodes[m] == SymNode::MulOvf { signed, w, a: node_map[a as int], b: node_map[b as int] },
        SymNode::BtCf { w, a, bit_off } =>
            src_nodes[m] == SymNode::BtCf { w, a: node_map[a as int], bit_off: node_map[bit_off as int] },
        SymNode::CondCode { cc, cf, pf, zf, sf, of } =>
            src_nodes[m] == SymNode::CondCode {
                cc,
                cf: spec_map_flag(cf, node_map),
                pf: spec_map_flag(pf, node_map),
                zf: spec_map_flag(zf, node_map),
                sf: spec_map_flag(sf, node_map),
                of: spec_map_flag(of, node_map),
            },
    }
}

pub open spec fn spec_node_embed_step_ok(
    dst_node: SymNode,
    idx: int,
    src_nodes: Seq<SymNode>,
    var_subst: Seq<u16>,
    node_map: Seq<u16>,
) -> bool {
    let m = node_map[idx] as int;
    0 <= m < src_nodes.len()
        && spec_node_embed_match_ok(dst_node, node_map[idx], src_nodes, var_subst, node_map)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn check_node_embed_step_exec(
    dst_nodes: &[SymNode],
    i: usize,
    dst_num_vars: u16,
    src_nodes: &[SymNode],
    var_subst: &[u16],
    node_map: &[u16],
) -> (ok: bool)
    requires
        i < dst_nodes@.len(),
        i < node_map@.len(),
        (dst_num_vars as nat) <= var_subst@.len(),
        spec_node_wf(dst_nodes@[i as int], i as int, dst_num_vars as int),
        forall|k: int| 0 <= k < (dst_num_vars as int) ==> (#[trigger] var_subst@[k] as nat) < src_nodes@.len(),
    ensures
        ok ==> (
            (node_map@[i as int] as nat) < src_nodes@.len()
            && spec_node_embed_step_ok(dst_nodes@[i as int], i as int, src_nodes@, var_subst@, node_map@)
        ),
{
    let m = node_map[i] as usize;
    proof { reveal(spec_node_embed_match_ok); }
    if m >= src_nodes.len() {
        return false;
    }
    let d = dst_nodes[i];
    match d {
        SymNode::Const(c) => sym_node_eq(src_nodes[m], SymNode::Const(c)),
        SymNode::Var(vr) => node_map[i] == var_subst[vr as usize],
        SymNode::AluVal { bin_op, w, a, b, cf_in } => sym_node_eq(
            src_nodes[m],
            SymNode::AluVal {
                bin_op, w, a: node_map[a as usize], b: node_map[b as usize],
                cf_in: map_flag_pub_exec(cf_in, node_map),
            },
        ),
        SymNode::UnaryVal { un_op, w, a } =>
            sym_node_eq(src_nodes[m], SymNode::UnaryVal { un_op, w, a: node_map[a as usize] }),
        SymNode::ShiftVal { sh_op, w, a, cnt } =>
            sym_node_eq(src_nodes[m], SymNode::ShiftVal { sh_op, w, a: node_map[a as usize], cnt: node_map[cnt as usize] }),
        SymNode::DoubleShiftVal { left, w, dst, src, cnt } => sym_node_eq(
            src_nodes[m],
            SymNode::DoubleShiftVal {
                left, w, dst: node_map[dst as usize], src: node_map[src as usize], cnt: node_map[cnt as usize],
            },
        ),
        SymNode::SignExt { src_w, dst_w, a } =>
            sym_node_eq(src_nodes[m], SymNode::SignExt { src_w, dst_w, a: node_map[a as usize] }),
        SymNode::CqoVal { w, a } =>
            sym_node_eq(src_nodes[m], SymNode::CqoVal { w, a: node_map[a as usize] }),
        SymNode::AddrVal { base, index, scale, disp, mask } => sym_node_eq(
            src_nodes[m],
            SymNode::AddrVal {
                base: match base { None => None, Some(b) => Some(node_map[b as usize]) },
                index: match index { None => None, Some(ix) => Some(node_map[ix as usize]) },
                scale, disp, mask,
            },
        ),
        SymNode::MulLo { signed, w, a, b } =>
            sym_node_eq(src_nodes[m], SymNode::MulLo { signed, w, a: node_map[a as usize], b: node_map[b as usize] }),
        SymNode::MulHi { signed, w, a, b } =>
            sym_node_eq(src_nodes[m], SymNode::MulHi { signed, w, a: node_map[a as usize], b: node_map[b as usize] }),
        SymNode::DivQuot { signed, w, lo, hi, div } => sym_node_eq(
            src_nodes[m],
            SymNode::DivQuot {
                signed, w, lo: node_map[lo as usize], hi: node_map[hi as usize], div: node_map[div as usize],
            },
        ),
        SymNode::DivRem { signed, w, lo, hi, div } => sym_node_eq(
            src_nodes[m],
            SymNode::DivRem {
                signed, w, lo: node_map[lo as usize], hi: node_map[hi as usize], div: node_map[div as usize],
            },
        ),
        SymNode::BitSetVal { w, a, bit_off } =>
            sym_node_eq(src_nodes[m], SymNode::BitSetVal { w, a: node_map[a as usize], bit_off: node_map[bit_off as usize] }),
        SymNode::Ite { cond, t_val, f_val } => sym_node_eq(
            src_nodes[m],
            SymNode::Ite {
                cond: map_flag_pub_exec(cond, node_map),
                t_val: node_map[t_val as usize],
                f_val: node_map[f_val as usize],
            },
        ),
        SymNode::SetccVal { cond } =>
            sym_node_eq(src_nodes[m], SymNode::SetccVal { cond: map_flag_pub_exec(cond, node_map) }),
        SymNode::LoadPub { addr, w } =>
            sym_node_eq(src_nodes[m], SymNode::LoadPub { addr: node_map[addr as usize], w }),
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => sym_node_eq(
            src_nodes[m],
            SymNode::PackBytes {
                b0: map_byte_pub_exec(b0, node_map),
                b1: map_byte_pub_exec(b1, node_map),
                b2: map_byte_pub_exec(b2, node_map),
                b3: map_byte_pub_exec(b3, node_map),
                b4: map_byte_pub_exec(b4, node_map),
                b5: map_byte_pub_exec(b5, node_map),
                b6: map_byte_pub_exec(b6, node_map),
                b7: map_byte_pub_exec(b7, node_map),
            },
        ),
        SymNode::AluFlag { bin_op, w, a, b, cf_in, which } => sym_node_eq(
            src_nodes[m],
            SymNode::AluFlag {
                bin_op, w, a: node_map[a as usize], b: node_map[b as usize],
                cf_in: map_flag_pub_exec(cf_in, node_map), which,
            },
        ),
        SymNode::UnaryFlag { un_op, w, a, which } =>
            sym_node_eq(src_nodes[m], SymNode::UnaryFlag { un_op, w, a: node_map[a as usize], which }),
        SymNode::ShiftFlag { sh_op, w, a, cnt, which } =>
            sym_node_eq(src_nodes[m], SymNode::ShiftFlag { sh_op, w, a: node_map[a as usize], cnt: node_map[cnt as usize], which }),
        SymNode::DoubleShiftFlag { left, w, dst, src, cnt, which } => sym_node_eq(
            src_nodes[m],
            SymNode::DoubleShiftFlag {
                left, w, dst: node_map[dst as usize], src: node_map[src as usize], cnt: node_map[cnt as usize], which,
            },
        ),
        SymNode::MulOvf { signed, w, a, b } =>
            sym_node_eq(src_nodes[m], SymNode::MulOvf { signed, w, a: node_map[a as usize], b: node_map[b as usize] }),
        SymNode::BtCf { w, a, bit_off } =>
            sym_node_eq(src_nodes[m], SymNode::BtCf { w, a: node_map[a as usize], bit_off: node_map[bit_off as usize] }),
        SymNode::CondCode { cc, cf, pf, zf, sf, of } => sym_node_eq(
            src_nodes[m],
            SymNode::CondCode {
                cc,
                cf: map_flag_exec(cf, node_map),
                pf: map_flag_exec(pf, node_map),
                zf: map_flag_exec(zf, node_map),
                sf: map_flag_exec(sf, node_map),
                of: map_flag_exec(of, node_map),
            },
        ),
    }
}

pub fn check_node_embedding(
    dst_nodes: &[SymNode],
    dst_len: usize,
    dst_num_vars: u16,
    src_nodes: &[SymNode],
    src_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
) -> (ok: bool)
    requires
        spec_nodes_wf(dst_nodes@, dst_num_vars as int),
        spec_nodes_wf(src_nodes@, src_num_vars as int),
    ensures
        ok ==> (
            dst_len <= dst_nodes@.len()
            && node_map@.len() == dst_len
            && var_subst@.len() == (dst_num_vars as nat)
            && (forall|v: int| 0 <= v < var_subst@.len() ==> (#[trigger] var_subst@[v] as nat) < src_nodes@.len())
            && (forall|i: int| 0 <= i < dst_len ==>
                (#[trigger] node_map@[i] as nat) < src_nodes@.len()
                && spec_node_embed_step_ok(dst_nodes@[i], i, src_nodes@, var_subst@, node_map@))
        ),
{
    if dst_len > dst_nodes.len()
        || node_map.len() != dst_len
        || var_subst.len() != (dst_num_vars as usize)
    {
        return false;
    }
    let mut v: usize = 0;
    while v < var_subst.len()
        invariant
            0 <= v <= var_subst@.len(),
            forall|k: int| 0 <= k < v ==> (#[trigger] var_subst@[k] as nat) < src_nodes@.len(),
        decreases var_subst@.len() - v,
    {
        if (var_subst[v] as usize) >= src_nodes.len() {
            return false;
        }
        v += 1;
    }
    let mut i: usize = 0;
    while i < dst_len
        invariant
            0 <= i <= dst_len,
            dst_len <= dst_nodes@.len(),
            node_map@.len() == dst_len,
            var_subst@.len() == (dst_num_vars as nat),
            spec_nodes_wf(dst_nodes@, dst_num_vars as int),
            forall|k: int| 0 <= k < var_subst@.len() ==> (#[trigger] var_subst@[k] as nat) < src_nodes@.len(),
            forall|j: int| 0 <= j < i ==>
                (#[trigger] node_map@[j] as nat) < src_nodes@.len()
                && spec_node_embed_step_ok(dst_nodes@[j], j, src_nodes@, var_subst@, node_map@),
        decreases dst_len - i,
    {
        proof {
            assert(spec_node_wf(dst_nodes@[i as int], i as int, dst_num_vars as int));
        }
        if !check_node_embed_step_exec(dst_nodes, i, dst_num_vars, src_nodes, var_subst, node_map) {
            return false;
        }
        i += 1;
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(140)]
pub proof fn lemma_node_embed_step_subrange(
    d: SymNode,
    i: int,
    dst_len: int,
    dst_num_vars: int,
    src_nodes: Seq<SymNode>,
    var_subst: Seq<u16>,
    node_map: Seq<u16>,
)
    requires
        0 <= i < dst_len,
        dst_len <= node_map.len(),
        0 <= dst_num_vars <= var_subst.len(),
        spec_node_wf(d, i, dst_num_vars),
    ensures
        spec_node_embed_step_ok(
            d,
            i,
            src_nodes,
            var_subst.subrange(0, dst_num_vars),
            node_map.subrange(0, dst_len),
        ) == spec_node_embed_step_ok(d, i, src_nodes, var_subst, node_map),
{
    reveal(spec_node_embed_match_ok);
}

pub fn check_node_prefix_embedding(
    dst_nodes: &[SymNode],
    dst_len: usize,
    dst_num_vars: u16,
    src_nodes: &[SymNode],
    src_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
) -> (ok: bool)
    requires
        dst_len <= dst_nodes@.len(),
        spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
        spec_nodes_wf(src_nodes@, src_num_vars as int),
    ensures
        ok ==> (
            (dst_num_vars as nat) <= var_subst@.len()
            && dst_len <= node_map@.len()
            && (forall|v: int| 0 <= v < (dst_num_vars as int) ==>
                (#[trigger] var_subst@[v] as nat) < src_nodes@.len())
            && (forall|i: int| 0 <= i < dst_len ==>
                (#[trigger] node_map@[i] as nat) < src_nodes@.len()
                && spec_node_embed_step_ok(
                    dst_nodes@[i],
                    i,
                    src_nodes@,
                    var_subst@.subrange(0, dst_num_vars as int),
                    node_map@.subrange(0, dst_len as int),
                ))
        ),
{
    if dst_len > node_map.len() || (dst_num_vars as usize) > var_subst.len() {
        return false;
    }
    let mut v: usize = 0;
    while v < (dst_num_vars as usize)
        invariant
            0 <= v <= (dst_num_vars as usize),
            (dst_num_vars as usize) <= var_subst@.len(),
            forall|k: int| 0 <= k < v ==> (#[trigger] var_subst@[k] as nat) < src_nodes@.len(),
        decreases (dst_num_vars as usize) - v,
    {
        if (var_subst[v] as usize) >= src_nodes.len() {
            return false;
        }
        v += 1;
    }
    let mut i: usize = 0;
    while i < dst_len
        invariant
            0 <= i <= dst_len,
            dst_len <= dst_nodes@.len(),
            dst_len <= node_map@.len(),
            (dst_num_vars as nat) <= var_subst@.len(),
            spec_nodes_wf(dst_nodes@.subrange(0, dst_len as int), dst_num_vars as int),
            forall|k: int| 0 <= k < (dst_num_vars as int) ==> (#[trigger] var_subst@[k] as nat) < src_nodes@.len(),
            forall|j: int| 0 <= j < i ==>
                (#[trigger] node_map@[j] as nat) < src_nodes@.len()
                && spec_node_embed_step_ok(
                    dst_nodes@[j],
                    j,
                    src_nodes@,
                    var_subst@.subrange(0, dst_num_vars as int),
                    node_map@.subrange(0, dst_len as int),
                ),
        decreases dst_len - i,
    {
        proof {
            assert(dst_nodes@.subrange(0, dst_len as int)[i as int] == dst_nodes@[i as int]);
            assert(spec_node_wf(dst_nodes@[i as int], i as int, dst_num_vars as int));
        }
        if !check_node_embed_step_exec(dst_nodes, i, dst_num_vars, src_nodes, var_subst, node_map) {
            return false;
        }
        proof {
            lemma_node_embed_step_subrange(
                dst_nodes@[i as int],
                i as int,
                dst_len as int,
                dst_num_vars as int,
                src_nodes@,
                var_subst@,
                node_map@,
            );
        }
        i += 1;
    }
    true
}

spec fn spec_is_embed_group1(n: SymNode) -> bool {
    match n {
        SymNode::Const(_)
        | SymNode::Var(_)
        | SymNode::AluVal { .. }
        | SymNode::UnaryVal { .. }
        | SymNode::ShiftVal { .. }
        | SymNode::DoubleShiftVal { .. }
        | SymNode::SignExt { .. }
        | SymNode::CqoVal { .. } => true,
        _ => false,
    }
}

spec fn spec_is_embed_group2(n: SymNode) -> bool {
    match n {
        SymNode::AddrVal { .. }
        | SymNode::MulLo { .. }
        | SymNode::MulHi { .. }
        | SymNode::DivQuot { .. }
        | SymNode::DivRem { .. }
        | SymNode::BitSetVal { .. }
        | SymNode::Ite { .. }
        | SymNode::SetccVal { .. }
        | SymNode::LoadPub { .. } => true,
        _ => false,
    }
}

proof fn lemma_embed_step_group1(
    dst_nodes: Seq<SymNode>,
    dst_num_vars: nat,
    src_nodes: Seq<SymNode>,
    src_num_vars: nat,
    var_subst: Seq<u16>,
    node_map: Seq<u16>,
    env_src: PubEnv,
    id: nat,
)
    requires
        id < dst_nodes.len(),
        id < node_map.len(),
        var_subst.len() == dst_num_vars,
        spec_node_wf(dst_nodes[id as int], id as int, dst_num_vars as int),
        (node_map[id as int] as nat) < src_nodes.len(),
        spec_node_wf(src_nodes[node_map[id as int] as int], node_map[id as int] as int, src_num_vars as int),
        spec_node_embed_step_ok(dst_nodes[id as int], id as int, src_nodes, var_subst, node_map),
        forall|k: nat| k < id ==>
            #[trigger] spec_eval_node(dst_nodes, k, spec_subst_env(src_nodes, var_subst, env_src))
                == spec_eval_node(src_nodes, node_map[k as int] as nat, env_src),
        spec_is_embed_group1(dst_nodes[id as int]),
    ensures
        spec_eval_node(dst_nodes, id, spec_subst_env(src_nodes, var_subst, env_src))
            == spec_eval_node(src_nodes, node_map[id as int] as nat, env_src),
{
    reveal(spec_eval_node);
    reveal(spec_node_embed_match_ok);
    let env_dst = spec_subst_env(src_nodes, var_subst, env_src);
    match dst_nodes[id as int] {
        SymNode::Var(v) => {
            assert(env_dst.vars[v as int] == spec_eval_node(src_nodes, var_subst[v as int] as nat, env_src));
        }
        SymNode::AluVal { a, b, cf_in, .. } => {
            assert(spec_eval_node(dst_nodes, a as nat, env_dst) == spec_eval_node(src_nodes, node_map[a as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, b as nat, env_dst) == spec_eval_node(src_nodes, node_map[b as int] as nat, env_src));
            if let AbsFlagPub::Sym(n) = cf_in {
                assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src));
            }
        }
        SymNode::UnaryVal { a, .. } | SymNode::SignExt { a, .. } | SymNode::CqoVal { a, .. } => {
            assert(spec_eval_node(dst_nodes, a as nat, env_dst) == spec_eval_node(src_nodes, node_map[a as int] as nat, env_src));
        }
        SymNode::ShiftVal { a, cnt, .. } => {
            assert(spec_eval_node(dst_nodes, a as nat, env_dst) == spec_eval_node(src_nodes, node_map[a as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, cnt as nat, env_dst) == spec_eval_node(src_nodes, node_map[cnt as int] as nat, env_src));
        }
        SymNode::DoubleShiftVal { dst, src, cnt, .. } => {
            assert(spec_eval_node(dst_nodes, dst as nat, env_dst) == spec_eval_node(src_nodes, node_map[dst as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, src as nat, env_dst) == spec_eval_node(src_nodes, node_map[src as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, cnt as nat, env_dst) == spec_eval_node(src_nodes, node_map[cnt as int] as nat, env_src));
        }
        _ => {}
    }
}

proof fn lemma_embed_step_group2(
    dst_nodes: Seq<SymNode>,
    dst_num_vars: nat,
    src_nodes: Seq<SymNode>,
    src_num_vars: nat,
    var_subst: Seq<u16>,
    node_map: Seq<u16>,
    env_src: PubEnv,
    id: nat,
)
    requires
        id < dst_nodes.len(),
        id < node_map.len(),
        var_subst.len() == dst_num_vars,
        spec_node_wf(dst_nodes[id as int], id as int, dst_num_vars as int),
        (node_map[id as int] as nat) < src_nodes.len(),
        spec_node_wf(src_nodes[node_map[id as int] as int], node_map[id as int] as int, src_num_vars as int),
        spec_node_embed_step_ok(dst_nodes[id as int], id as int, src_nodes, var_subst, node_map),
        forall|k: nat| k < id ==>
            #[trigger] spec_eval_node(dst_nodes, k, spec_subst_env(src_nodes, var_subst, env_src))
                == spec_eval_node(src_nodes, node_map[k as int] as nat, env_src),
        spec_is_embed_group2(dst_nodes[id as int]),
    ensures
        spec_eval_node(dst_nodes, id, spec_subst_env(src_nodes, var_subst, env_src))
            == spec_eval_node(src_nodes, node_map[id as int] as nat, env_src),
{
    reveal(spec_eval_node);
    reveal(spec_node_embed_match_ok);
    let env_dst = spec_subst_env(src_nodes, var_subst, env_src);
    match dst_nodes[id as int] {
        SymNode::AddrVal { base, index, .. } => {
            if let Some(b) = base {
                assert(spec_eval_node(dst_nodes, b as nat, env_dst) == spec_eval_node(src_nodes, node_map[b as int] as nat, env_src));
            }
            if let Some(ix) = index {
                assert(spec_eval_node(dst_nodes, ix as nat, env_dst) == spec_eval_node(src_nodes, node_map[ix as int] as nat, env_src));
            }
        }
        SymNode::MulLo { a, b, .. } | SymNode::MulHi { a, b, .. } | SymNode::BitSetVal { a, bit_off: b, .. } => {
            assert(spec_eval_node(dst_nodes, a as nat, env_dst) == spec_eval_node(src_nodes, node_map[a as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, b as nat, env_dst) == spec_eval_node(src_nodes, node_map[b as int] as nat, env_src));
        }
        SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
            assert(spec_eval_node(dst_nodes, lo as nat, env_dst) == spec_eval_node(src_nodes, node_map[lo as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, hi as nat, env_dst) == spec_eval_node(src_nodes, node_map[hi as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, div as nat, env_dst) == spec_eval_node(src_nodes, node_map[div as int] as nat, env_src));
        }
        SymNode::Ite { cond, t_val, f_val } => {
            if let AbsFlagPub::Sym(n) = cond {
                assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src));
            }
            assert(spec_eval_node(dst_nodes, t_val as nat, env_dst) == spec_eval_node(src_nodes, node_map[t_val as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, f_val as nat, env_dst) == spec_eval_node(src_nodes, node_map[f_val as int] as nat, env_src));
        }
        SymNode::SetccVal { cond } => {
            if let AbsFlagPub::Sym(n) = cond {
                assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src));
            }
        }
        SymNode::LoadPub { addr, .. } => {
            assert(spec_eval_node(dst_nodes, addr as nat, env_dst) == spec_eval_node(src_nodes, node_map[addr as int] as nat, env_src));
        }
        _ => {}
    }
}

proof fn lemma_embed_step_group3(
    dst_nodes: Seq<SymNode>,
    dst_num_vars: nat,
    src_nodes: Seq<SymNode>,
    src_num_vars: nat,
    var_subst: Seq<u16>,
    node_map: Seq<u16>,
    env_src: PubEnv,
    id: nat,
)
    requires
        id < dst_nodes.len(),
        id < node_map.len(),
        var_subst.len() == dst_num_vars,
        spec_node_wf(dst_nodes[id as int], id as int, dst_num_vars as int),
        (node_map[id as int] as nat) < src_nodes.len(),
        spec_node_wf(src_nodes[node_map[id as int] as int], node_map[id as int] as int, src_num_vars as int),
        spec_node_embed_step_ok(dst_nodes[id as int], id as int, src_nodes, var_subst, node_map),
        forall|k: nat| k < id ==>
            #[trigger] spec_eval_node(dst_nodes, k, spec_subst_env(src_nodes, var_subst, env_src))
                == spec_eval_node(src_nodes, node_map[k as int] as nat, env_src),
        !spec_is_embed_group1(dst_nodes[id as int]),
        !spec_is_embed_group2(dst_nodes[id as int]),
    ensures
        spec_eval_node(dst_nodes, id, spec_subst_env(src_nodes, var_subst, env_src))
            == spec_eval_node(src_nodes, node_map[id as int] as nat, env_src),
{
    reveal(spec_eval_node);
    reveal(spec_node_embed_match_ok);
    let env_dst = spec_subst_env(src_nodes, var_subst, env_src);
    match dst_nodes[id as int] {
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
            if let AbsBytePub::SymByte { node, .. } = b0 { assert(spec_eval_node(dst_nodes, node as nat, env_dst) == spec_eval_node(src_nodes, node_map[node as int] as nat, env_src)); }
            if let AbsBytePub::SymByte { node, .. } = b1 { assert(spec_eval_node(dst_nodes, node as nat, env_dst) == spec_eval_node(src_nodes, node_map[node as int] as nat, env_src)); }
            if let AbsBytePub::SymByte { node, .. } = b2 { assert(spec_eval_node(dst_nodes, node as nat, env_dst) == spec_eval_node(src_nodes, node_map[node as int] as nat, env_src)); }
            if let AbsBytePub::SymByte { node, .. } = b3 { assert(spec_eval_node(dst_nodes, node as nat, env_dst) == spec_eval_node(src_nodes, node_map[node as int] as nat, env_src)); }
            if let AbsBytePub::SymByte { node, .. } = b4 { assert(spec_eval_node(dst_nodes, node as nat, env_dst) == spec_eval_node(src_nodes, node_map[node as int] as nat, env_src)); }
            if let AbsBytePub::SymByte { node, .. } = b5 { assert(spec_eval_node(dst_nodes, node as nat, env_dst) == spec_eval_node(src_nodes, node_map[node as int] as nat, env_src)); }
            if let AbsBytePub::SymByte { node, .. } = b6 { assert(spec_eval_node(dst_nodes, node as nat, env_dst) == spec_eval_node(src_nodes, node_map[node as int] as nat, env_src)); }
            if let AbsBytePub::SymByte { node, .. } = b7 { assert(spec_eval_node(dst_nodes, node as nat, env_dst) == spec_eval_node(src_nodes, node_map[node as int] as nat, env_src)); }
        }
        SymNode::AluFlag { a, b, cf_in, .. } => {
            assert(spec_eval_node(dst_nodes, a as nat, env_dst) == spec_eval_node(src_nodes, node_map[a as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, b as nat, env_dst) == spec_eval_node(src_nodes, node_map[b as int] as nat, env_src));
            if let AbsFlagPub::Sym(n) = cf_in {
                assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src));
            }
        }
        SymNode::UnaryFlag { a, .. } => {
            assert(spec_eval_node(dst_nodes, a as nat, env_dst) == spec_eval_node(src_nodes, node_map[a as int] as nat, env_src));
        }
        SymNode::ShiftFlag { a, cnt, .. } | SymNode::MulOvf { a, b: cnt, .. } | SymNode::BtCf { a, bit_off: cnt, .. } => {
            assert(spec_eval_node(dst_nodes, a as nat, env_dst) == spec_eval_node(src_nodes, node_map[a as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, cnt as nat, env_dst) == spec_eval_node(src_nodes, node_map[cnt as int] as nat, env_src));
        }
        SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
            assert(spec_eval_node(dst_nodes, dst as nat, env_dst) == spec_eval_node(src_nodes, node_map[dst as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, src as nat, env_dst) == spec_eval_node(src_nodes, node_map[src as int] as nat, env_src));
            assert(spec_eval_node(dst_nodes, cnt as nat, env_dst) == spec_eval_node(src_nodes, node_map[cnt as int] as nat, env_src));
        }
        SymNode::CondCode { cf, pf, zf, sf, of, .. } => {
            if let AbsFlag::Sym(n) = cf { assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src)); }
            if let AbsFlag::Sym(n) = pf { assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src)); }
            if let AbsFlag::Sym(n) = zf { assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src)); }
            if let AbsFlag::Sym(n) = sf { assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src)); }
            if let AbsFlag::Sym(n) = of { assert(spec_eval_node(dst_nodes, n as nat, env_dst) == spec_eval_node(src_nodes, node_map[n as int] as nat, env_src)); }
        }
        _ => {}
    }
}

/// Homomorphic DAG Evaluation Theorem:
/// Every embedded destination node `id < dst_len` evaluates under `spec_subst_env(...)`
/// to the exact same `u64` value as `node_map[id]` in `src_nodes` under `env_src`.
pub proof fn lemma_node_embedding_sound(
    dst_nodes: Seq<SymNode>,
    dst_len: nat,
    dst_num_vars: nat,
    src_nodes: Seq<SymNode>,
    src_num_vars: nat,
    var_subst: Seq<u16>,
    node_map: Seq<u16>,
    env_src: PubEnv,
    id: nat,
)
    requires
        spec_nodes_wf(dst_nodes, dst_num_vars as int),
        spec_nodes_wf(src_nodes, src_num_vars as int),
        dst_len <= dst_nodes.len(),
        node_map.len() == dst_len,
        var_subst.len() == dst_num_vars,
        forall|j: int| 0 <= j < dst_len ==>
            (#[trigger] node_map[j] as nat) < src_nodes.len()
            && spec_node_embed_step_ok(dst_nodes[j], j, src_nodes, var_subst, node_map),
        id < dst_len,
    ensures
        spec_eval_node(dst_nodes, id, spec_subst_env(src_nodes, var_subst, env_src))
            == spec_eval_node(src_nodes, node_map[id as int] as nat, env_src),
    decreases id,
{
    assert forall|k: nat| k < id implies
        #[trigger] spec_eval_node(dst_nodes, k, spec_subst_env(src_nodes, var_subst, env_src))
            == spec_eval_node(src_nodes, node_map[k as int] as nat, env_src)
    by {
        lemma_node_embedding_sound(dst_nodes, dst_len, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, k);
    };
    let m = node_map[id as int] as nat;
    assert(spec_node_wf(dst_nodes[id as int], id as int, dst_num_vars as int));
    assert(spec_node_embed_step_ok(dst_nodes[id as int], id as int, src_nodes, var_subst, node_map));
    assert(spec_node_wf(src_nodes[m as int], m as int, src_num_vars as int));

    match dst_nodes[id as int] {
        SymNode::Const(_)
        | SymNode::Var(_)
        | SymNode::AluVal { .. }
        | SymNode::UnaryVal { .. }
        | SymNode::ShiftVal { .. }
        | SymNode::DoubleShiftVal { .. }
        | SymNode::SignExt { .. }
        | SymNode::CqoVal { .. } => {
            lemma_embed_step_group1(dst_nodes, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, id);
        }
        SymNode::AddrVal { .. }
        | SymNode::MulLo { .. }
        | SymNode::MulHi { .. }
        | SymNode::DivQuot { .. }
        | SymNode::DivRem { .. }
        | SymNode::BitSetVal { .. }
        | SymNode::Ite { .. }
        | SymNode::SetccVal { .. }
        | SymNode::LoadPub { .. } => {
            lemma_embed_step_group2(dst_nodes, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, id);
        }
        _ => {
            lemma_embed_step_group3(dst_nodes, dst_num_vars, src_nodes, src_num_vars, var_subst, node_map, env_src, id);
        }
    }
}

// ============================================================================
// Relational State Subsumption Lattice (`rel_subsumes`)
// ============================================================================

pub open spec fn sec_bit_subsumes(g_val: SecBit, s_val: SecBit) -> bool {
    g_val == SecBit::Secret || g_val == s_val
}

pub open spec fn sec_byte_subsumes(g_val: SecByte, s_val: SecByte) -> bool {
    g_val == SecByte::Secret || g_val == s_val
}

pub open spec fn sec_word_subsumes(g_val: SecWord, s_val: SecWord, w: Width) -> bool {
    forall|k: int| 0 <= k < w.spec_bytes() ==> #[trigger] sec_byte_subsumes(g_val.bytes[k], s_val.bytes[k])
}

pub open spec fn rel_flags_subsumes(g_val: RelFlags, s_val: RelFlags) -> bool {
    sec_bit_subsumes(g_val.cf, s_val.cf)
        && sec_bit_subsumes(g_val.pf, s_val.pf)
        && sec_bit_subsumes(g_val.af, s_val.af)
        && sec_bit_subsumes(g_val.zf, s_val.zf)
        && sec_bit_subsumes(g_val.sf, s_val.sf)
        && sec_bit_subsumes(g_val.of, s_val.of)
        && sec_bit_subsumes(g_val.df, s_val.df)
}

/// `gen_rel` is at least as general (more `Secret`) than `spec_rel` while preserving
/// exact `rip`, `irq_handler_rip`, `mem_readable`, `mem_writable`, `mem_sink`, and `mem_dma`.
pub open spec fn rel_subsumes(gen_rel: SpecRelState, spec_rel: SpecRelState) -> bool {
    gen_rel.regs.len() == 128
        && spec_rel.regs.len() == 128
        && gen_rel.rip == spec_rel.rip
        && gen_rel.irq_handler_rip == spec_rel.irq_handler_rip
        && rel_flags_subsumes(gen_rel.flags, spec_rel.flags)
        && sec_bit_subsumes(gen_rel.if_flag, spec_rel.if_flag)
        && gen_rel.mem_readable == spec_rel.mem_readable
        && gen_rel.mem_writable == spec_rel.mem_writable
        && gen_rel.mem_sink == spec_rel.mem_sink
        && gen_rel.mem_dma == spec_rel.mem_dma
        && (forall|i: int| 0 <= i < 128 ==> sec_byte_subsumes(#[trigger] gen_rel.regs[i], spec_rel.regs[i]))
        && (forall|a: u64| #[trigger] spec_rel.mem_readable[a] ==> sec_byte_subsumes(gen_rel.mem[a], spec_rel.mem[a]))
        && match (gen_rel.ymm, spec_rel.ymm) {
            (None, _) => true,
            (Some(gy), Some(sy)) => gy.len() == 512 && sy.len() == 512
                && (forall|i: int| 0 <= i < 512 ==> sec_byte_subsumes(#[trigger] gy[i], sy[i])),
            (Some(_), None) => false,
        }
}

pub proof fn lemma_rel_subsumes_matches(
    gen_rel: SpecRelState,
    spec_rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_subsumes(gen_rel, spec_rel),
        rel_matches(spec_rel, env, s),
    ensures
        rel_matches(gen_rel, env, s),
{
    assert forall|i: int| 0 <= i < 128 implies sec_byte_matches(#[trigger] gen_rel.regs[i], env, s.regs[i]) by {
        assert(sec_byte_subsumes(gen_rel.regs[i], spec_rel.regs[i]));
        assert(sec_byte_matches(spec_rel.regs[i], env, s.regs[i]));
    };
    assert forall|a: u64| #[trigger] gen_rel.mem_readable[a] implies sec_byte_matches(gen_rel.mem[a], env, s.mem[a]) by {
        assert(spec_rel.mem_readable[a]);
        assert(sec_byte_subsumes(gen_rel.mem[a], spec_rel.mem[a]));
        assert(sec_byte_matches(spec_rel.mem[a], env, s.mem[a]));
    };
    if let Some(gy) = gen_rel.ymm {
        let sy = spec_rel.ymm.unwrap();
        assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] gy[i], env, s.ymm[i]) by {
            assert(sec_byte_subsumes(gy[i], sy[i]));
            assert(sec_byte_matches(sy[i], env, s.ymm[i]));
        };
    }
}

pub proof fn lemma_rel_subsumes_refl(rel: SpecRelState)
    requires
        rel.regs.len() == 128,
        match rel.ymm { None => true, Some(ry) => ry.len() == 512 },
    ensures
        rel_subsumes(rel, rel),
{
}

pub proof fn lemma_rel_subsumes_trans(r1: SpecRelState, r2: SpecRelState, r3: SpecRelState)
    requires
        rel_subsumes(r1, r2),
        rel_subsumes(r2, r3),
    ensures
        rel_subsumes(r1, r3),
{
    assert forall|i: int| 0 <= i < 128 implies sec_byte_subsumes(#[trigger] r1.regs[i], r3.regs[i]) by {
        assert(sec_byte_subsumes(r1.regs[i], r2.regs[i]));
        assert(sec_byte_subsumes(r2.regs[i], r3.regs[i]));
    };
    assert forall|a: u64| #[trigger] r3.mem_readable[a] implies sec_byte_subsumes(r1.mem[a], r3.mem[a]) by {
        assert(r2.mem_readable[a]);
        assert(sec_byte_subsumes(r1.mem[a], r2.mem[a]));
        assert(sec_byte_subsumes(r2.mem[a], r3.mem[a]));
    };
}

} // verus!
