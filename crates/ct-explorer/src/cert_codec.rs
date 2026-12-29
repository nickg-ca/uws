//! Deterministic pure-Rust binary codec for `CompositionalUnitCert`,
//! `DeclaredFnSpec`, and `OwnedSteadyStateLayout` (for content-addressed
//! certificate caching and canonical cache-key hashing).
//!
//! Zero external dependencies. Decoded certificates remain untrusted until
//! re-verified by the Verus-verified checker (`check_partial_module_bundle` /
//! `check_partial_secrecy_bundle` / `check_m2_bundle` / `check_m3_bundle`).

use std::collections::HashMap;

use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::cert::{CalleeMemTransfer, CalleeRegionBind, Ud2Cert};
use uws_x86_ct::symbolic::cert::{
    M3CallRangeBind, M3EdgeRangeMap, M3ExitRangeTransfer, M3RepStridedCopyCert, PubMemRange,
    PubRangeAccessCert, PubRangeOp, PubRangeSurviveCert, PubRangeWriteCert, ReleaseWitness,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, Constraint, FlagId, FreshVarDecl, MemRegionSpec,
    ProofRule, RegionDefault, RegionKind, RegionValInv, RegionValInvKind, SecRange, SecRangeTable,
    SymFlags, SymNode, TrackedMemByte, VerifiedStep,
};
use uws_x86_ct::symbolic::step::{
    InstCertHint, MemAccessCert, PubOpHint, SingleTracePromote, SymCoreState,
};

use super::explorer::{
    OwnedAltCallRet, OwnedAltExitSpec, OwnedBlockCert, OwnedBlockReleaseCert, OwnedCallCert,
    OwnedCallReleaseCert, OwnedEdgeCert, OwnedFuncCert, OwnedFuncReleaseCert, OwnedHltCert,
    OwnedHltIrqCert, OwnedInstReleaseCert, OwnedIretqCert, OwnedRepCert, OwnedRetCert,
    OwnedSteadyStateLayout, OwnedTermCert,
};
use crate::contracts::{BoundaryCallEdge, BoundaryModuleId, CompositionalUnitCert, DeclaredFnSpec};

const CODEC_MAGIC: &[u8; 4] = b"UCDC";
const CODEC_VERSION: u32 = 4;

pub struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    pub fn new() -> Self {
        Self {
            buf: Vec::with_capacity(16 * 1024),
        }
    }

    pub fn into_vec(self) -> Vec<u8> {
        self.buf
    }

    #[inline]
    pub fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    #[inline]
    pub fn bool(&mut self, v: bool) {
        self.buf.push(u8::from(v));
    }

    #[inline]
    pub fn u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    pub fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    pub fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    pub fn usize(&mut self, v: usize) {
        self.u64(v as u64);
    }

    pub fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len() as u32);
        self.buf.extend_from_slice(b);
    }

    pub fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }

    pub fn opt<T>(&mut self, o: &Option<T>, f: impl FnOnce(&mut Self, &T)) {
        match o {
            None => self.u8(0),
            Some(v) => {
                self.u8(1);
                f(self, v);
            }
        }
    }

    pub fn vec<T>(&mut self, xs: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.u32(xs.len() as u32);
        for x in xs {
            f(self, x);
        }
    }
}

pub struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    pub fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    pub fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if self.pos + n > self.buf.len() {
            return Err(format!(
                "cert_codec: unexpected EOF at {} (need {n}, len {})",
                self.pos,
                self.buf.len()
            ));
        }
        let s = &self.buf[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    pub fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }

    pub fn bool(&mut self) -> Result<bool, String> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            v => Err(format!("cert_codec: invalid bool {v}")),
        }
    }

    pub fn u16(&mut self) -> Result<u16, String> {
        let s = self.take(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    pub fn u32(&mut self) -> Result<u32, String> {
        let s = self.take(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    pub fn u64(&mut self) -> Result<u64, String> {
        let s = self.take(8)?;
        Ok(u64::from_le_bytes(s.try_into().unwrap()))
    }

    pub fn usize(&mut self) -> Result<usize, String> {
        Ok(self.u64()? as usize)
    }

    pub fn bytes(&mut self) -> Result<&'a [u8], String> {
        let len = self.u32()? as usize;
        self.take(len)
    }

    pub fn string(&mut self) -> Result<String, String> {
        let b = self.bytes()?;
        std::str::from_utf8(b)
            .map(str::to_string)
            .map_err(|e| format!("cert_codec: invalid utf8: {e}"))
    }

    pub fn opt<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(f(self)?)),
            v => Err(format!("cert_codec: invalid option tag {v}")),
        }
    }

    pub fn vec<T>(
        &mut self,
        mut f: impl FnMut(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        let len = self.u32()? as usize;
        let mut out = Vec::with_capacity(len.min(65536));
        for _ in 0..len {
            out.push(f(self)?);
        }
        Ok(out)
    }
}

// ============================================================================
// Primitive / ISA / Domain encodings
// ============================================================================

pub(crate) fn w_width(w: &mut Writer, v: Width) {
    w.u8(match v {
        Width::W8 => 0,
        Width::W16 => 1,
        Width::W32 => 2,
        Width::W64 => 3,
    });
}

pub(crate) fn r_width(r: &mut Reader<'_>) -> Result<Width, String> {
    match r.u8()? {
        0 => Ok(Width::W8),
        1 => Ok(Width::W16),
        2 => Ok(Width::W32),
        3 => Ok(Width::W64),
        v => Err(format!("cert_codec: invalid Width {v}")),
    }
}

fn w_alu_op(w: &mut Writer, v: AluOp) {
    w.u8(match v {
        AluOp::Add => 0,
        AluOp::Adc => 1,
        AluOp::Sub => 2,
        AluOp::Sbb => 3,
        AluOp::And => 4,
        AluOp::Or => 5,
        AluOp::Xor => 6,
        AluOp::Cmp => 7,
        AluOp::Test => 8,
    });
}

fn r_alu_op(r: &mut Reader<'_>) -> Result<AluOp, String> {
    match r.u8()? {
        0 => Ok(AluOp::Add),
        1 => Ok(AluOp::Adc),
        2 => Ok(AluOp::Sub),
        3 => Ok(AluOp::Sbb),
        4 => Ok(AluOp::And),
        5 => Ok(AluOp::Or),
        6 => Ok(AluOp::Xor),
        7 => Ok(AluOp::Cmp),
        8 => Ok(AluOp::Test),
        v => Err(format!("cert_codec: invalid AluOp {v}")),
    }
}

fn w_unary_op(w: &mut Writer, v: UnaryOp) {
    w.u8(match v {
        UnaryOp::Not => 0,
        UnaryOp::Neg => 1,
        UnaryOp::Inc => 2,
        UnaryOp::Dec => 3,
    });
}

fn r_unary_op(r: &mut Reader<'_>) -> Result<UnaryOp, String> {
    match r.u8()? {
        0 => Ok(UnaryOp::Not),
        1 => Ok(UnaryOp::Neg),
        2 => Ok(UnaryOp::Inc),
        3 => Ok(UnaryOp::Dec),
        v => Err(format!("cert_codec: invalid UnaryOp {v}")),
    }
}

fn w_shift_op(w: &mut Writer, v: ShiftOp) {
    w.u8(match v {
        ShiftOp::Rol => 0,
        ShiftOp::Ror => 1,
        ShiftOp::Shl => 2,
        ShiftOp::Shr => 3,
        ShiftOp::Sar => 4,
    });
}

fn r_shift_op(r: &mut Reader<'_>) -> Result<ShiftOp, String> {
    match r.u8()? {
        0 => Ok(ShiftOp::Rol),
        1 => Ok(ShiftOp::Ror),
        2 => Ok(ShiftOp::Shl),
        3 => Ok(ShiftOp::Shr),
        4 => Ok(ShiftOp::Sar),
        v => Err(format!("cert_codec: invalid ShiftOp {v}")),
    }
}

fn w_flag_id(w: &mut Writer, v: FlagId) {
    w.u8(match v {
        FlagId::Cf => 0,
        FlagId::Pf => 1,
        FlagId::Af => 2,
        FlagId::Zf => 3,
        FlagId::Sf => 4,
        FlagId::Of => 5,
    });
}

fn r_flag_id(r: &mut Reader<'_>) -> Result<FlagId, String> {
    match r.u8()? {
        0 => Ok(FlagId::Cf),
        1 => Ok(FlagId::Pf),
        2 => Ok(FlagId::Af),
        3 => Ok(FlagId::Zf),
        4 => Ok(FlagId::Sf),
        5 => Ok(FlagId::Of),
        v => Err(format!("cert_codec: invalid FlagId {v}")),
    }
}

fn w_abs_flag_pub(w: &mut Writer, v: AbsFlagPub) {
    match v {
        AbsFlagPub::Const(b) => {
            w.u8(0);
            w.bool(b);
        }
        AbsFlagPub::Sym(n) => {
            w.u8(1);
            w.u16(n);
        }
    }
}

fn r_abs_flag_pub(r: &mut Reader<'_>) -> Result<AbsFlagPub, String> {
    match r.u8()? {
        0 => Ok(AbsFlagPub::Const(r.bool()?)),
        1 => Ok(AbsFlagPub::Sym(r.u16()?)),
        v => Err(format!("cert_codec: invalid AbsFlagPub {v}")),
    }
}

fn w_abs_flag(w: &mut Writer, v: AbsFlag) {
    match v {
        AbsFlag::Secret => w.u8(0),
        AbsFlag::Const(b) => {
            w.u8(1);
            w.bool(b);
        }
        AbsFlag::Sym(n) => {
            w.u8(2);
            w.u16(n);
        }
    }
}

fn r_abs_flag(r: &mut Reader<'_>) -> Result<AbsFlag, String> {
    match r.u8()? {
        0 => Ok(AbsFlag::Secret),
        1 => Ok(AbsFlag::Const(r.bool()?)),
        2 => Ok(AbsFlag::Sym(r.u16()?)),
        v => Err(format!("cert_codec: invalid AbsFlag {v}")),
    }
}

fn w_abs_byte_pub(w: &mut Writer, v: AbsBytePub) {
    match v {
        AbsBytePub::Const(b) => {
            w.u8(0);
            w.u8(b);
        }
        AbsBytePub::SymByte { node, byte_idx } => {
            w.u8(1);
            w.u16(node);
            w.u8(byte_idx);
        }
    }
}

fn r_abs_byte_pub(r: &mut Reader<'_>) -> Result<AbsBytePub, String> {
    match r.u8()? {
        0 => Ok(AbsBytePub::Const(r.u8()?)),
        1 => Ok(AbsBytePub::SymByte {
            node: r.u16()?,
            byte_idx: r.u8()?,
        }),
        v => Err(format!("cert_codec: invalid AbsBytePub {v}")),
    }
}

pub(crate) fn w_abs_byte(w: &mut Writer, v: AbsByte) {
    match v {
        AbsByte::Secret => w.u8(0),
        AbsByte::Const(b) => {
            w.u8(1);
            w.u8(b);
        }
        AbsByte::Param(p) => {
            w.u8(2);
            w.u8(p);
        }
        AbsByte::PubExpr { node, byte_idx } => {
            w.u8(3);
            w.u16(node);
            w.u8(byte_idx);
        }
        AbsByte::CallerXmm(slot) => {
            w.u8(4);
            w.u8(slot);
        }
    }
}

fn r_abs_byte(r: &mut Reader<'_>) -> Result<AbsByte, String> {
    match r.u8()? {
        0 => Ok(AbsByte::Secret),
        1 => Ok(AbsByte::Const(r.u8()?)),
        2 => Ok(AbsByte::Param(r.u8()?)),
        3 => Ok(AbsByte::PubExpr {
            node: r.u16()?,
            byte_idx: r.u8()?,
        }),
        4 => Ok(AbsByte::CallerXmm(r.u8()?)),
        v => Err(format!("cert_codec: invalid AbsByte {v}")),
    }
}

pub(crate) fn w_sym_flags(w: &mut Writer, v: SymFlags) {
    w_abs_flag(w, v.cf);
    w_abs_flag(w, v.pf);
    w_abs_flag(w, v.af);
    w_abs_flag(w, v.zf);
    w_abs_flag(w, v.sf);
    w_abs_flag(w, v.of);
    w_abs_flag(w, v.df);
    w_abs_flag(w, v.if_flag);
}

fn r_sym_flags(r: &mut Reader<'_>) -> Result<SymFlags, String> {
    Ok(SymFlags {
        cf: r_abs_flag(r)?,
        pf: r_abs_flag(r)?,
        af: r_abs_flag(r)?,
        zf: r_abs_flag(r)?,
        sf: r_abs_flag(r)?,
        of: r_abs_flag(r)?,
        df: r_abs_flag(r)?,
        if_flag: r_abs_flag(r)?,
    })
}

pub(crate) fn w_sym_node(w: &mut Writer, n: &SymNode) {
    match *n {
        SymNode::Const(c) => {
            w.u8(0);
            w.u64(c);
        }
        SymNode::Var(v) => {
            w.u8(1);
            w.u16(v);
        }
        SymNode::UnaryVal { un_op, w: width, a } => {
            w.u8(2);
            w_unary_op(w, un_op);
            w_width(w, width);
            w.u16(a);
        }
        SymNode::SignExt { src_w, dst_w, a } => {
            w.u8(3);
            w_width(w, src_w);
            w_width(w, dst_w);
            w.u16(a);
        }
        SymNode::CqoVal { w: width, a } => {
            w.u8(4);
            w_width(w, width);
            w.u16(a);
        }
        SymNode::UnaryFlag {
            un_op,
            w: width,
            a,
            which,
        } => {
            w.u8(5);
            w_unary_op(w, un_op);
            w_width(w, width);
            w.u16(a);
            w_flag_id(w, which);
        }
        SymNode::DoubleShiftVal {
            left,
            w: width,
            dst,
            src,
            cnt,
        } => {
            w.u8(6);
            w.bool(left);
            w_width(w, width);
            w.u16(dst);
            w.u16(src);
            w.u16(cnt);
        }
        SymNode::DoubleShiftFlag {
            left,
            w: width,
            dst,
            src,
            cnt,
            which,
        } => {
            w.u8(7);
            w.bool(left);
            w_width(w, width);
            w.u16(dst);
            w.u16(src);
            w.u16(cnt);
            w_flag_id(w, which);
        }
        SymNode::AluVal {
            bin_op,
            w: width,
            a,
            b,
            cf_in,
        } => {
            w.u8(8);
            w_alu_op(w, bin_op);
            w_width(w, width);
            w.u16(a);
            w.u16(b);
            w_abs_flag_pub(w, cf_in);
        }
        SymNode::AluFlag {
            bin_op,
            w: width,
            a,
            b,
            cf_in,
            which,
        } => {
            w.u8(9);
            w_alu_op(w, bin_op);
            w_width(w, width);
            w.u16(a);
            w.u16(b);
            w_abs_flag_pub(w, cf_in);
            w_flag_id(w, which);
        }
        SymNode::MulLo {
            signed,
            w: width,
            a,
            b,
        } => {
            w.u8(10);
            w.bool(signed);
            w_width(w, width);
            w.u16(a);
            w.u16(b);
        }
        SymNode::MulHi {
            signed,
            w: width,
            a,
            b,
        } => {
            w.u8(11);
            w.bool(signed);
            w_width(w, width);
            w.u16(a);
            w.u16(b);
        }
        SymNode::MulOvf {
            signed,
            w: width,
            a,
            b,
        } => {
            w.u8(12);
            w.bool(signed);
            w_width(w, width);
            w.u16(a);
            w.u16(b);
        }
        SymNode::DivQuot {
            signed,
            w: width,
            lo,
            hi,
            div,
        } => {
            w.u8(13);
            w.bool(signed);
            w_width(w, width);
            w.u16(lo);
            w.u16(hi);
            w.u16(div);
        }
        SymNode::DivRem {
            signed,
            w: width,
            lo,
            hi,
            div,
        } => {
            w.u8(14);
            w.bool(signed);
            w_width(w, width);
            w.u16(lo);
            w.u16(hi);
            w.u16(div);
        }
        SymNode::BitSetVal {
            w: width,
            a,
            bit_off,
        } => {
            w.u8(15);
            w_width(w, width);
            w.u16(a);
            w.u16(bit_off);
        }
        SymNode::BtCf {
            w: width,
            a,
            bit_off,
        } => {
            w.u8(16);
            w_width(w, width);
            w.u16(a);
            w.u16(bit_off);
        }
        SymNode::SetccVal { cond } => {
            w.u8(17);
            w_abs_flag_pub(w, cond);
        }
        SymNode::ShiftVal {
            sh_op,
            w: width,
            a,
            cnt,
        } => {
            w.u8(18);
            w_shift_op(w, sh_op);
            w_width(w, width);
            w.u16(a);
            w.u16(cnt);
        }
        SymNode::ShiftFlag {
            sh_op,
            w: width,
            a,
            cnt,
            which,
        } => {
            w.u8(19);
            w_shift_op(w, sh_op);
            w_width(w, width);
            w.u16(a);
            w.u16(cnt);
            w_flag_id(w, which);
        }
        SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask,
        } => {
            w.u8(20);
            w.opt(&base, |w, &x| w.u16(x));
            w.opt(&index, |w, &x| w.u16(x));
            w.u8(scale);
            w.u64(disp);
            w.u64(mask);
        }
        SymNode::LoadPub { addr, w: width } => {
            w.u8(21);
            w.u16(addr);
            w_width(w, width);
        }
        SymNode::Ite { cond, t_val, f_val } => {
            w.u8(22);
            w_abs_flag_pub(w, cond);
            w.u16(t_val);
            w.u16(f_val);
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
            w.u8(23);
            for b in [b0, b1, b2, b3, b4, b5, b6, b7] {
                w_abs_byte_pub(w, b);
            }
        }
        SymNode::CondCode {
            cc,
            cf,
            pf,
            zf,
            sf,
            of,
        } => {
            w.u8(24);
            w.u8(cc);
            w_abs_flag(w, cf);
            w_abs_flag(w, pf);
            w_abs_flag(w, zf);
            w_abs_flag(w, sf);
            w_abs_flag(w, of);
        }
    }
}

fn r_sym_node(r: &mut Reader<'_>) -> Result<SymNode, String> {
    match r.u8()? {
        0 => Ok(SymNode::Const(r.u64()?)),
        1 => Ok(SymNode::Var(r.u16()?)),
        2 => Ok(SymNode::UnaryVal {
            un_op: r_unary_op(r)?,
            w: r_width(r)?,
            a: r.u16()?,
        }),
        3 => Ok(SymNode::SignExt {
            src_w: r_width(r)?,
            dst_w: r_width(r)?,
            a: r.u16()?,
        }),
        4 => Ok(SymNode::CqoVal {
            w: r_width(r)?,
            a: r.u16()?,
        }),
        5 => Ok(SymNode::UnaryFlag {
            un_op: r_unary_op(r)?,
            w: r_width(r)?,
            a: r.u16()?,
            which: r_flag_id(r)?,
        }),
        6 => Ok(SymNode::DoubleShiftVal {
            left: r.bool()?,
            w: r_width(r)?,
            dst: r.u16()?,
            src: r.u16()?,
            cnt: r.u16()?,
        }),
        7 => Ok(SymNode::DoubleShiftFlag {
            left: r.bool()?,
            w: r_width(r)?,
            dst: r.u16()?,
            src: r.u16()?,
            cnt: r.u16()?,
            which: r_flag_id(r)?,
        }),
        8 => Ok(SymNode::AluVal {
            bin_op: r_alu_op(r)?,
            w: r_width(r)?,
            a: r.u16()?,
            b: r.u16()?,
            cf_in: r_abs_flag_pub(r)?,
        }),
        9 => Ok(SymNode::AluFlag {
            bin_op: r_alu_op(r)?,
            w: r_width(r)?,
            a: r.u16()?,
            b: r.u16()?,
            cf_in: r_abs_flag_pub(r)?,
            which: r_flag_id(r)?,
        }),
        10 => Ok(SymNode::MulLo {
            signed: r.bool()?,
            w: r_width(r)?,
            a: r.u16()?,
            b: r.u16()?,
        }),
        11 => Ok(SymNode::MulHi {
            signed: r.bool()?,
            w: r_width(r)?,
            a: r.u16()?,
            b: r.u16()?,
        }),
        12 => Ok(SymNode::MulOvf {
            signed: r.bool()?,
            w: r_width(r)?,
            a: r.u16()?,
            b: r.u16()?,
        }),
        13 => Ok(SymNode::DivQuot {
            signed: r.bool()?,
            w: r_width(r)?,
            lo: r.u16()?,
            hi: r.u16()?,
            div: r.u16()?,
        }),
        14 => Ok(SymNode::DivRem {
            signed: r.bool()?,
            w: r_width(r)?,
            lo: r.u16()?,
            hi: r.u16()?,
            div: r.u16()?,
        }),
        15 => Ok(SymNode::BitSetVal {
            w: r_width(r)?,
            a: r.u16()?,
            bit_off: r.u16()?,
        }),
        16 => Ok(SymNode::BtCf {
            w: r_width(r)?,
            a: r.u16()?,
            bit_off: r.u16()?,
        }),
        17 => Ok(SymNode::SetccVal {
            cond: r_abs_flag_pub(r)?,
        }),
        18 => Ok(SymNode::ShiftVal {
            sh_op: r_shift_op(r)?,
            w: r_width(r)?,
            a: r.u16()?,
            cnt: r.u16()?,
        }),
        19 => Ok(SymNode::ShiftFlag {
            sh_op: r_shift_op(r)?,
            w: r_width(r)?,
            a: r.u16()?,
            cnt: r.u16()?,
            which: r_flag_id(r)?,
        }),
        20 => Ok(SymNode::AddrVal {
            base: r.opt(Reader::u16)?,
            index: r.opt(Reader::u16)?,
            scale: r.u8()?,
            disp: r.u64()?,
            mask: r.u64()?,
        }),
        21 => Ok(SymNode::LoadPub {
            addr: r.u16()?,
            w: r_width(r)?,
        }),
        22 => Ok(SymNode::Ite {
            cond: r_abs_flag_pub(r)?,
            t_val: r.u16()?,
            f_val: r.u16()?,
        }),
        23 => Ok(SymNode::PackBytes {
            b0: r_abs_byte_pub(r)?,
            b1: r_abs_byte_pub(r)?,
            b2: r_abs_byte_pub(r)?,
            b3: r_abs_byte_pub(r)?,
            b4: r_abs_byte_pub(r)?,
            b5: r_abs_byte_pub(r)?,
            b6: r_abs_byte_pub(r)?,
            b7: r_abs_byte_pub(r)?,
        }),
        24 => Ok(SymNode::CondCode {
            cc: r.u8()?,
            cf: r_abs_flag(r)?,
            pf: r_abs_flag(r)?,
            zf: r_abs_flag(r)?,
            sf: r_abs_flag(r)?,
            of: r_abs_flag(r)?,
        }),
        v => Err(format!("cert_codec: invalid SymNode {v}")),
    }
}

pub(crate) fn w_constraint(w: &mut Writer, c: &Constraint) {
    match *c {
        Constraint::Eq { a, b } => {
            w.u8(0);
            w.u16(a);
            w.u16(b);
        }
        Constraint::Ne { a, b } => {
            w.u8(1);
            w.u16(a);
            w.u16(b);
        }
        Constraint::Ule { a, b } => {
            w.u8(2);
            w.u16(a);
            w.u16(b);
        }
        Constraint::Ult { a, b } => {
            w.u8(3);
            w.u16(a);
            w.u16(b);
        }
        Constraint::NoOverflowAdd { a, b } => {
            w.u8(4);
            w.u16(a);
            w.u16(b);
        }
        Constraint::RegionValid { base, len } => {
            w.u8(5);
            w.u16(base);
            w.u16(len);
        }
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            w.u8(6);
            w.u16(b1);
            w.u16(l1);
            w.u16(b2);
            w.u16(l2);
        }
        Constraint::FlagEq { flag_node, val } => {
            w.u8(7);
            w.u16(flag_node);
            w.bool(val);
        }
        Constraint::DivValid {
            signed,
            w: width,
            lo,
            hi,
            div,
        } => {
            w.u8(8);
            w.bool(signed);
            w_width(w, width);
            w.u16(lo);
            w.u16(hi);
            w.u16(div);
        }
    }
}

fn r_constraint(r: &mut Reader<'_>) -> Result<Constraint, String> {
    match r.u8()? {
        0 => Ok(Constraint::Eq {
            a: r.u16()?,
            b: r.u16()?,
        }),
        1 => Ok(Constraint::Ne {
            a: r.u16()?,
            b: r.u16()?,
        }),
        2 => Ok(Constraint::Ule {
            a: r.u16()?,
            b: r.u16()?,
        }),
        3 => Ok(Constraint::Ult {
            a: r.u16()?,
            b: r.u16()?,
        }),
        4 => Ok(Constraint::NoOverflowAdd {
            a: r.u16()?,
            b: r.u16()?,
        }),
        5 => Ok(Constraint::RegionValid {
            base: r.u16()?,
            len: r.u16()?,
        }),
        6 => Ok(Constraint::Disjoint {
            b1: r.u16()?,
            l1: r.u16()?,
            b2: r.u16()?,
            l2: r.u16()?,
        }),
        7 => Ok(Constraint::FlagEq {
            flag_node: r.u16()?,
            val: r.bool()?,
        }),
        8 => Ok(Constraint::DivValid {
            signed: r.bool()?,
            w: r_width(r)?,
            lo: r.u16()?,
            hi: r.u16()?,
            div: r.u16()?,
        }),
        v => Err(format!("cert_codec: invalid Constraint {v}")),
    }
}

fn w_proof_rule(w: &mut Writer, p: &ProofRule) {
    match *p {
        ProofRule::Premise { idx } => {
            w.u8(0);
            w.u16(idx);
        }
        ProofRule::CopyStep { idx } => {
            w.u8(1);
            w.u16(idx);
        }
        ProofRule::EqRefl => w.u8(2),
        ProofRule::EqSym { idx } => {
            w.u8(3);
            w.u16(idx);
        }
        ProofRule::EqTrans { idx1, idx2 } => {
            w.u8(4);
            w.u16(idx1);
            w.u16(idx2);
        }
        ProofRule::NeSym { idx } => {
            w.u8(5);
            w.u16(idx);
        }
        ProofRule::SubstConstraint { c_idx, eq_idx } => {
            w.u8(6);
            w.u16(c_idx);
            w.u16(eq_idx);
        }
        ProofRule::Congruence { eq1, eq2, eq3, feq } => {
            w.u8(7);
            w.opt(&eq1, |w, &x| w.u16(x));
            w.opt(&eq2, |w, &x| w.u16(x));
            w.opt(&eq3, |w, &x| w.u16(x));
            w.opt(&feq, |w, &x| w.u16(x));
        }
        ProofRule::EvalConst { eq1, eq2, eq3 } => {
            w.u8(8);
            w.opt(&eq1, |w, &x| w.u16(x));
            w.opt(&eq2, |w, &x| w.u16(x));
            w.opt(&eq3, |w, &x| w.u16(x));
        }
        ProofRule::OrderBasic { p1, p2 } => {
            w.u8(9);
            w.opt(&p1, |w, &x| w.u16(x));
            w.opt(&p2, |w, &x| w.u16(x));
        }
        ProofRule::SuccPredOrder { p_idx, const_node } => {
            w.u8(10);
            w.u16(p_idx);
            w.u16(const_node);
        }
        ProofRule::OverflowAndRegion { p1, p2, p3, p4 } => {
            w.u8(11);
            w.u16(p1);
            w.opt(&p2, |w, &x| w.u16(x));
            w.opt(&p3, |w, &x| w.u16(x));
            w.opt(&p4, |w, &x| w.u16(x));
        }
        ProofRule::AddSubOrder { p1, p2, p3 } => {
            w.u8(12);
            w.u16(p1);
            w.opt(&p2, |w, &x| w.u16(x));
            w.opt(&p3, |w, &x| w.u16(x));
        }
        ProofRule::BitwiseShiftMul { p1, p2 } => {
            w.u8(13);
            w.opt(&p1, |w, &x| w.u16(x));
            w.opt(&p2, |w, &x| w.u16(x));
        }
        ProofRule::RingAddrId { aux_node } => {
            w.u8(14);
            w.opt(&aux_node, |w, &x| w.u16(x));
        }
        ProofRule::SubEqAddIff { p_idx } => {
            w.u8(15);
            w.u16(p_idx);
        }
        ProofRule::DisjointRule { p1, p2, p3, p4, p5 } => {
            w.u8(16);
            w.u16(p1);
            w.opt(&p2, |w, &x| w.u16(x));
            w.opt(&p3, |w, &x| w.u16(x));
            w.opt(&p4, |w, &x| w.u16(x));
            w.opt(&p5, |w, &x| w.u16(x));
        }
        ProofRule::FlagBridge {
            p_idx,
            ule_a,
            ule_b,
        } => {
            w.u8(17);
            w.opt(&p_idx, |w, &x| w.u16(x));
            w.opt(&ule_a, |w, &x| w.u16(x));
            w.opt(&ule_b, |w, &x| w.u16(x));
        }
        ProofRule::RdataFiniteCheck {
            var_node,
            limit_step,
        } => {
            w.u8(18);
            w.u16(var_node);
            w.u16(limit_step);
        }
    }
}

fn r_proof_rule(r: &mut Reader<'_>) -> Result<ProofRule, String> {
    match r.u8()? {
        0 => Ok(ProofRule::Premise { idx: r.u16()? }),
        1 => Ok(ProofRule::CopyStep { idx: r.u16()? }),
        2 => Ok(ProofRule::EqRefl),
        3 => Ok(ProofRule::EqSym { idx: r.u16()? }),
        4 => Ok(ProofRule::EqTrans {
            idx1: r.u16()?,
            idx2: r.u16()?,
        }),
        5 => Ok(ProofRule::NeSym { idx: r.u16()? }),
        6 => Ok(ProofRule::SubstConstraint {
            c_idx: r.u16()?,
            eq_idx: r.u16()?,
        }),
        7 => Ok(ProofRule::Congruence {
            eq1: r.opt(Reader::u16)?,
            eq2: r.opt(Reader::u16)?,
            eq3: r.opt(Reader::u16)?,
            feq: r.opt(Reader::u16)?,
        }),
        8 => Ok(ProofRule::EvalConst {
            eq1: r.opt(Reader::u16)?,
            eq2: r.opt(Reader::u16)?,
            eq3: r.opt(Reader::u16)?,
        }),
        9 => Ok(ProofRule::OrderBasic {
            p1: r.opt(Reader::u16)?,
            p2: r.opt(Reader::u16)?,
        }),
        10 => Ok(ProofRule::SuccPredOrder {
            p_idx: r.u16()?,
            const_node: r.u16()?,
        }),
        11 => Ok(ProofRule::OverflowAndRegion {
            p1: r.u16()?,
            p2: r.opt(Reader::u16)?,
            p3: r.opt(Reader::u16)?,
            p4: r.opt(Reader::u16)?,
        }),
        12 => Ok(ProofRule::AddSubOrder {
            p1: r.u16()?,
            p2: r.opt(Reader::u16)?,
            p3: r.opt(Reader::u16)?,
        }),
        13 => Ok(ProofRule::BitwiseShiftMul {
            p1: r.opt(Reader::u16)?,
            p2: r.opt(Reader::u16)?,
        }),
        14 => Ok(ProofRule::RingAddrId {
            aux_node: r.opt(Reader::u16)?,
        }),
        15 => Ok(ProofRule::SubEqAddIff { p_idx: r.u16()? }),
        16 => Ok(ProofRule::DisjointRule {
            p1: r.u16()?,
            p2: r.opt(Reader::u16)?,
            p3: r.opt(Reader::u16)?,
            p4: r.opt(Reader::u16)?,
            p5: r.opt(Reader::u16)?,
        }),
        17 => Ok(ProofRule::FlagBridge {
            p_idx: r.opt(Reader::u16)?,
            ule_a: r.opt(Reader::u16)?,
            ule_b: r.opt(Reader::u16)?,
        }),
        18 => Ok(ProofRule::RdataFiniteCheck {
            var_node: r.u16()?,
            limit_step: r.u16()?,
        }),
        v => Err(format!("cert_codec: invalid ProofRule {v}")),
    }
}

pub(crate) fn w_verified_step(w: &mut Writer, v: &VerifiedStep) {
    w_proof_rule(w, &v.rule);
    w_constraint(w, &v.out);
}

fn r_verified_step(r: &mut Reader<'_>) -> Result<VerifiedStep, String> {
    Ok(VerifiedStep {
        rule: r_proof_rule(r)?,
        out: r_constraint(r)?,
    })
}

fn w_region_kind(w: &mut Writer, k: RegionKind) {
    match k {
        RegionKind::StackFrame => w.u8(0),
        RegionKind::StackRetAddr { ret_node } => {
            w.u8(1);
            w.u16(ret_node);
        }
        RegionKind::StackArgRo => w.u8(2),
        RegionKind::ImageRdata => w.u8(3),
        RegionKind::PublicRo => w.u8(4),
        RegionKind::SecretRo => w.u8(5),
        RegionKind::BufferRw => w.u8(6),
    }
}

fn r_region_kind(r: &mut Reader<'_>) -> Result<RegionKind, String> {
    match r.u8()? {
        0 => Ok(RegionKind::StackFrame),
        1 => Ok(RegionKind::StackRetAddr { ret_node: r.u16()? }),
        2 => Ok(RegionKind::StackArgRo),
        3 => Ok(RegionKind::ImageRdata),
        4 => Ok(RegionKind::PublicRo),
        5 => Ok(RegionKind::SecretRo),
        6 => Ok(RegionKind::BufferRw),
        v => Err(format!("cert_codec: invalid RegionKind {v}")),
    }
}

fn w_sec_range(w: &mut Writer, r: SecRange) {
    w.u32(r.start);
    w.u32(r.end);
}

fn r_sec_range(r: &mut Reader<'_>) -> Result<SecRange, String> {
    Ok(SecRange {
        start: r.u32()?,
        end: r.u32()?,
    })
}

fn w_region_default(w: &mut Writer, d: RegionDefault) {
    match d {
        RegionDefault::Secret => w.u8(0),
        RegionDefault::PubUnknown => w.u8(1),
        RegionDefault::StridedPubPrefix {
            stride,
            pub_prefix_len,
        } => {
            w.u8(2);
            w.u32(stride);
            w.u32(pub_prefix_len);
        }
        RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        } => {
            w.u8(3);
            w.u32(stride);
            w.u8(num_ranges);
            w_sec_range(w, ranges.r0);
            w_sec_range(w, ranges.r1);
            w_sec_range(w, ranges.r2);
            w_sec_range(w, ranges.r3);
            w_sec_range(w, ranges.r4);
            w_sec_range(w, ranges.r5);
            w_sec_range(w, ranges.r6);
            w_sec_range(w, ranges.r7);
        }
    }
}

fn r_region_default(r: &mut Reader<'_>) -> Result<RegionDefault, String> {
    match r.u8()? {
        0 => Ok(RegionDefault::Secret),
        1 => Ok(RegionDefault::PubUnknown),
        2 => Ok(RegionDefault::StridedPubPrefix {
            stride: r.u32()?,
            pub_prefix_len: r.u32()?,
        }),
        3 => Ok(RegionDefault::StridedSecretRanges {
            stride: r.u32()?,
            num_ranges: r.u8()?,
            ranges: SecRangeTable {
                r0: r_sec_range(r)?,
                r1: r_sec_range(r)?,
                r2: r_sec_range(r)?,
                r3: r_sec_range(r)?,
                r4: r_sec_range(r)?,
                r5: r_sec_range(r)?,
                r6: r_sec_range(r)?,
                r7: r_sec_range(r)?,
            },
        }),
        v => Err(format!("cert_codec: invalid RegionDefault {v}")),
    }
}

pub(crate) fn w_mem_region_spec(w: &mut Writer, m: &MemRegionSpec) {
    w_region_kind(w, m.kind);
    w.u16(m.base_node);
    w.u16(m.len_node);
    w_region_default(w, m.default_class);
    w.bool(m.is_sink);
    w.bool(m.is_dma);
}

fn r_mem_region_spec(r: &mut Reader<'_>) -> Result<MemRegionSpec, String> {
    Ok(MemRegionSpec {
        kind: r_region_kind(r)?,
        base_node: r.u16()?,
        len_node: r.u16()?,
        default_class: r_region_default(r)?,
        is_sink: r.bool()?,
        is_dma: r.bool()?,
    })
}

fn w_region_val_inv_kind(w: &mut Writer, k: RegionValInvKind) {
    match k {
        RegionValInvKind::WordRange { width, lo, hi } => {
            w.u8(0);
            w_width(w, width);
            w.u64(lo);
            w.u64(hi);
        }
        RegionValInvKind::PtrInRegion {
            target_region,
            min_rem_len,
            min_rem_const_node,
            target_len_bound_step,
        } => {
            w.u8(1);
            w.u8(target_region);
            w.u64(min_rem_len);
            w.u16(min_rem_const_node);
            w.u16(target_len_bound_step);
        }
    }
}

fn r_region_val_inv_kind(r: &mut Reader<'_>) -> Result<RegionValInvKind, String> {
    match r.u8()? {
        0 => Ok(RegionValInvKind::WordRange {
            width: r_width(r)?,
            lo: r.u64()?,
            hi: r.u64()?,
        }),
        1 => Ok(RegionValInvKind::PtrInRegion {
            target_region: r.u8()?,
            min_rem_len: r.u64()?,
            min_rem_const_node: r.u16()?,
            target_len_bound_step: r.u16()?,
        }),
        v => Err(format!("cert_codec: invalid RegionValInvKind {v}")),
    }
}

pub(crate) fn w_region_val_inv(w: &mut Writer, v: &RegionValInv) {
    w.u8(v.region_idx);
    w.u32(v.start_off);
    w.u32(v.end_off);
    w.u32(v.stride);
    w.u32(v.field_off);
    w_region_val_inv_kind(w, v.kind);
}

fn r_region_val_inv(r: &mut Reader<'_>) -> Result<RegionValInv, String> {
    Ok(RegionValInv {
        region_idx: r.u8()?,
        start_off: r.u32()?,
        end_off: r.u32()?,
        stride: r.u32()?,
        field_off: r.u32()?,
        kind: r_region_val_inv_kind(r)?,
    })
}

pub(crate) fn w_tracked_mem_byte(w: &mut Writer, t: &TrackedMemByte) {
    w.u8(t.region_idx);
    w.u32(t.off);
    w_abs_byte(w, t.val);
}

fn r_tracked_mem_byte(r: &mut Reader<'_>) -> Result<TrackedMemByte, String> {
    Ok(TrackedMemByte {
        region_idx: r.u8()?,
        off: r.u32()?,
        val: r_abs_byte(r)?,
    })
}

fn w_sym_core_state(w: &mut Writer, s: &SymCoreState) {
    for &b in &s.regs {
        w_abs_byte(w, b);
    }
    w_sym_flags(w, s.flags);
    w.u64(s.rip);
}

fn r_sym_core_state(r: &mut Reader<'_>) -> Result<SymCoreState, String> {
    let mut regs = [AbsByte::Secret; 128];
    for slot in &mut regs {
        *slot = r_abs_byte(r)?;
    }
    let flags = r_sym_flags(r)?;
    let rip = r.u64()?;
    Ok(SymCoreState { regs, flags, rip })
}

fn w_pub_op_hint(w: &mut Writer, h: &PubOpHint) {
    w.u16(h.node);
    w.opt(&h.eq_step, |w, &x| w.u16(x));
}

fn r_pub_op_hint(r: &mut Reader<'_>) -> Result<PubOpHint, String> {
    Ok(PubOpHint {
        node: r.u16()?,
        eq_step: r.opt(Reader::u16)?,
    })
}

fn w_mem_sub_range_cert(w: &mut Writer, s: &uws_x86_ct::symbolic::step::MemSubRangeCert) {
    w.u32(s.lo);
    w.u32(s.hi);
    w.u16(s.lo_const_node);
    w.u16(s.hi_const_node);
    w.opt(&s.lo_step, |w, &x| w.u16(x));
    w.u16(s.hi_step);
}

fn r_mem_sub_range_cert(
    r: &mut Reader<'_>,
) -> Result<uws_x86_ct::symbolic::step::MemSubRangeCert, String> {
    Ok(uws_x86_ct::symbolic::step::MemSubRangeCert {
        lo: r.u32()?,
        hi: r.u32()?,
        lo_const_node: r.u16()?,
        hi_const_node: r.u16()?,
        lo_step: r.opt(Reader::u16)?,
        hi_step: r.u16()?,
    })
}

fn w_mem_stride_slot_cert(w: &mut Writer, s: &uws_x86_ct::symbolic::step::MemStrideSlotCert) {
    w.u32(s.start_off);
    w.u32(s.stride);
    w.u32(s.field_off);
    w.u32(s.max_count);
    w.u16(s.idx_node);
    w.u16(s.idx_bound_step);
    w.u16(s.mul_node);
    w.opt(&s.mul_eq_step, |w, &x| w.u16(x));
}

fn r_mem_stride_slot_cert(
    r: &mut Reader<'_>,
) -> Result<uws_x86_ct::symbolic::step::MemStrideSlotCert, String> {
    Ok(uws_x86_ct::symbolic::step::MemStrideSlotCert {
        start_off: r.u32()?,
        stride: r.u32()?,
        field_off: r.u32()?,
        max_count: r.u32()?,
        idx_node: r.u16()?,
        idx_bound_step: r.u16()?,
        mul_node: r.u16()?,
        mul_eq_step: r.opt(Reader::u16)?,
    })
}

fn w_store_inv_val_cert(w: &mut Writer, s: &uws_x86_ct::symbolic::step::StoreInvValCert) {
    w.u16(s.val_node);
    w.u16(s.lo_const_node);
    w.u16(s.hi_const_node);
    w.opt(&s.lo_step, |w, &x| w.u16(x));
    w.opt(&s.hi_step, |w, &x| w.u16(x));
    w.u16(s.ptr_off_node);
    w.u16(s.ptr_end_node);
    w.opt(&s.no_ovf_step, |w, &x| w.u16(x));
}

fn r_store_inv_val_cert(
    r: &mut Reader<'_>,
) -> Result<uws_x86_ct::symbolic::step::StoreInvValCert, String> {
    Ok(uws_x86_ct::symbolic::step::StoreInvValCert {
        val_node: r.u16()?,
        lo_const_node: r.u16()?,
        hi_const_node: r.u16()?,
        lo_step: r.opt(Reader::u16)?,
        hi_step: r.opt(Reader::u16)?,
        ptr_off_node: r.u16()?,
        ptr_end_node: r.u16()?,
        no_ovf_step: r.opt(Reader::u16)?,
    })
}

fn w_mem_access_cert(w: &mut Writer, m: &MemAccessCert) {
    w.opt(&m.base_node, |w, &x| w.u16(x));
    w.opt(&m.index_node, |w, &x| w.u16(x));
    w.u16(m.raw_addr_node);
    w.u16(m.addr_node);
    w.opt(&m.addr_eq_step, |w, &x| w.u16(x));
    w.u8(m.region_idx);
    w.opt(&m.const_off, |w, &x| w.u32(x));
    w.u16(m.off_node);
    w.u16(m.off_add_node);
    w.opt(&m.off_eq_step, |w, &x| w.u16(x));
    w.u16(m.wb_add_node);
    w.opt(&m.no_ovf_step, |w, &x| w.u16(x));
    w.opt(&m.bound_step, |w, &x| w.u16(x));
    w.opt(&m.load_pub_node, |w, &x| w.u16(x));
    w.opt(&m.sub_range, w_mem_sub_range_cert);
    w.opt(&m.stride_slot, w_mem_stride_slot_cert);
    w.opt(&m.inv_val_cert, w_store_inv_val_cert);
}

fn r_mem_access_cert(r: &mut Reader<'_>) -> Result<MemAccessCert, String> {
    Ok(MemAccessCert {
        base_node: r.opt(Reader::u16)?,
        index_node: r.opt(Reader::u16)?,
        raw_addr_node: r.u16()?,
        addr_node: r.u16()?,
        addr_eq_step: r.opt(Reader::u16)?,
        region_idx: r.u8()?,
        const_off: r.opt(Reader::u32)?,
        off_node: r.u16()?,
        off_add_node: r.u16()?,
        off_eq_step: r.opt(Reader::u16)?,
        wb_add_node: r.u16()?,
        no_ovf_step: r.opt(Reader::u16)?,
        bound_step: r.opt(Reader::u16)?,
        load_pub_node: r.opt(Reader::u16)?,
        sub_range: r.opt(r_mem_sub_range_cert)?,
        stride_slot: r.opt(r_mem_stride_slot_cert)?,
        inv_val_cert: r.opt(r_store_inv_val_cert)?,
    })
}

fn w_single_trace_promote(w: &mut Writer, p: &SingleTracePromote) {
    match *p {
        SingleTracePromote::Flag { which, var_node } => {
            w.u8(0);
            w_flag_id(w, which);
            w.u16(var_node);
        }
        SingleTracePromote::Reg {
            reg,
            width,
            var_node,
        } => {
            w.u8(1);
            w.u8(reg);
            w_width(w, width);
            w.u16(var_node);
        }
    }
}

fn r_single_trace_promote(r: &mut Reader<'_>) -> Result<SingleTracePromote, String> {
    match r.u8()? {
        0 => Ok(SingleTracePromote::Flag {
            which: r_flag_id(r)?,
            var_node: r.u16()?,
        }),
        1 => Ok(SingleTracePromote::Reg {
            reg: r.u8()?,
            width: r_width(r)?,
            var_node: r.u16()?,
        }),
        v => Err(format!("cert_codec: invalid SingleTracePromote {v}")),
    }
}

fn w_inst_cert_hint(w: &mut Writer, h: &InstCertHint) {
    w.opt(&h.mem_dst, w_mem_access_cert);
    w.opt(&h.mem_src, w_mem_access_cert);
    w.opt(&h.op1_pub, w_pub_op_hint);
    w.opt(&h.op2_pub, w_pub_op_hint);
    w.opt(&h.op3_pub, w_pub_op_hint);
    w.opt(&h.res_node, |w, &x| w.u16(x));
    w.opt(&h.res_hi_node, |w, &x| w.u16(x));
    w.opt(&h.aux_node, |w, &x| w.u16(x));
    w.opt(&h.aux_step, |w, &x| w.u16(x));
    for o in &h.flag_nodes {
        w.opt(o, |w, &x| w.u16(x));
    }
    w.opt(&h.st_promote, w_single_trace_promote);
}

fn r_inst_cert_hint(r: &mut Reader<'_>) -> Result<InstCertHint, String> {
    let mem_dst = r.opt(r_mem_access_cert)?;
    let mem_src = r.opt(r_mem_access_cert)?;
    let op1_pub = r.opt(r_pub_op_hint)?;
    let op2_pub = r.opt(r_pub_op_hint)?;
    let op3_pub = r.opt(r_pub_op_hint)?;
    let res_node = r.opt(Reader::u16)?;
    let res_hi_node = r.opt(Reader::u16)?;
    let aux_node = r.opt(Reader::u16)?;
    let aux_step = r.opt(Reader::u16)?;
    let mut flag_nodes = [None; 6];
    for slot in &mut flag_nodes {
        *slot = r.opt(Reader::u16)?;
    }
    let st_promote = r.opt(r_single_trace_promote)?;
    Ok(InstCertHint {
        mem_dst,
        mem_src,
        op1_pub,
        op2_pub,
        op3_pub,
        res_node,
        res_hi_node,
        aux_node,
        aux_step,
        flag_nodes,
        st_promote,
    })
}

fn w_fresh_var_decl(w: &mut Writer, d: &FreshVarDecl) {
    match *d {
        FreshVarDecl::Unconstrained => w.u8(0),
        FreshVarDecl::RegionInv {
            inv_idx,
            var_node,
            lo_const_node,
            hi_const_node,
            ptr_off_node,
            ptr_end_node,
        } => {
            w.u8(1);
            w.u8(inv_idx);
            w.u16(var_node);
            w.u16(lo_const_node);
            w.u16(hi_const_node);
            w.u16(ptr_off_node);
            w.u16(ptr_end_node);
        }
    }
}

fn r_fresh_var_decl(r: &mut Reader<'_>) -> Result<FreshVarDecl, String> {
    match r.u8()? {
        0 => Ok(FreshVarDecl::Unconstrained),
        1 => Ok(FreshVarDecl::RegionInv {
            inv_idx: r.u8()?,
            var_node: r.u16()?,
            lo_const_node: r.u16()?,
            hi_const_node: r.u16()?,
            ptr_off_node: r.u16()?,
            ptr_end_node: r.u16()?,
        }),
        v => Err(format!("cert_codec: invalid FreshVarDecl {v}")),
    }
}

fn w_callee_region_bind(w: &mut Writer, b: &CalleeRegionBind) {
    w.u8(b.caller_region_idx);
    w.opt(&b.const_sub_off, |w, &x| w.u32(x));
    w.opt(&b.sub_off_node, |w, &x| w.u16(x));
    w.u16(b.sub_base_add_node);
    w.opt(&b.base_eq_step, |w, &x| w.u16(x));
    w.u16(b.sub_end_add_node);
    w.opt(&b.end_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&b.end_bound_step, |w, &x| w.u16(x));
    w.opt(&b.sub_stride_slot, w_mem_stride_slot_cert);
}

fn r_callee_region_bind(r: &mut Reader<'_>) -> Result<CalleeRegionBind, String> {
    Ok(CalleeRegionBind {
        caller_region_idx: r.u8()?,
        const_sub_off: r.opt(Reader::u32)?,
        sub_off_node: r.opt(Reader::u16)?,
        sub_base_add_node: r.u16()?,
        base_eq_step: r.opt(Reader::u16)?,
        sub_end_add_node: r.u16()?,
        end_no_ovf_step: r.opt(Reader::u16)?,
        end_bound_step: r.opt(Reader::u16)?,
        sub_stride_slot: r.opt(r_mem_stride_slot_cert)?,
    })
}

fn w_callee_mem_transfer(w: &mut Writer, t: &CalleeMemTransfer) {
    w.u16(t.callee_exit_ov_idx);
    w.opt(&t.bound_step, |w, &x| w.u16(x));
}

fn r_callee_mem_transfer(r: &mut Reader<'_>) -> Result<CalleeMemTransfer, String> {
    Ok(CalleeMemTransfer {
        callee_exit_ov_idx: r.u16()?,
        bound_step: r.opt(Reader::u16)?,
    })
}

fn w_ud2_cert(w: &mut Writer, u: &Ud2Cert) {
    w.u16(u.false_step);
    w.opt(&u.alt_step, |w, &x| w.u16(x));
}

fn r_ud2_cert(r: &mut Reader<'_>) -> Result<Ud2Cert, String> {
    Ok(Ud2Cert {
        false_step: r.u16()?,
        alt_step: r.opt(Reader::u16)?,
    })
}

// ============================================================================
// Owned M2 Certificate Types
// ============================================================================

fn w_edge_cert(w: &mut Writer, e: &OwnedEdgeCert) {
    w.u16(e.target_block);
    w.vec(&e.var_subst, |w, &x| w.u16(x));
    w.vec(&e.node_map, |w, &x| w.u16(x));
    w.vec(&e.edge_hyps, w_constraint);
    w.vec(&e.edge_hyp_sources, |w, o| w.opt(o, |w, &x| w.u16(x)));
    w.vec(&e.edge_steps, w_verified_step);
    w.vec(&e.assumption_proofs, |w, &x| w.u16(x));
    for o in &e.reg_eq_steps {
        w.opt(o, |w, &x| w.u16(x));
    }
    for o in &e.flag_eq_steps {
        w.opt(o, |w, &x| w.u16(x));
    }
    w.vec(&e.ov_eq_steps, |w, o| w.opt(o, |w, &x| w.u16(x)));
}

fn r_edge_cert(r: &mut Reader<'_>) -> Result<OwnedEdgeCert, String> {
    let target_block = r.u16()?;
    let var_subst = r.vec(Reader::u16)?;
    let node_map = r.vec(Reader::u16)?;
    let edge_hyps = r.vec(r_constraint)?;
    let edge_hyp_sources = r.vec(|r| r.opt(Reader::u16))?;
    let edge_steps = r.vec(r_verified_step)?;
    let assumption_proofs = r.vec(Reader::u16)?;
    let mut reg_eq_steps = [None; 128];
    for slot in &mut reg_eq_steps {
        *slot = r.opt(Reader::u16)?;
    }
    let mut flag_eq_steps = [None; 8];
    for slot in &mut flag_eq_steps {
        *slot = r.opt(Reader::u16)?;
    }
    let ov_eq_steps = r.vec(|r| r.opt(Reader::u16))?;
    Ok(OwnedEdgeCert {
        target_block,
        var_subst,
        node_map,
        edge_hyps,
        edge_hyp_sources,
        edge_steps,
        assumption_proofs,
        reg_eq_steps,
        flag_eq_steps,
        ov_eq_steps,
    })
}

fn w_alt_call_ret(w: &mut Writer, a: &OwnedAltCallRet) {
    w.vec(&a.exit_mem_transfers, w_callee_mem_transfer);
    w.vec(&a.callee_exit_var_nodes, |w, &x| w.u16(x));
    w.vec(&a.callee_exit_node_map, |w, &x| w.u16(x));
    w_edge_cert(w, &a.ret_edge);
}

fn r_alt_call_ret(r: &mut Reader<'_>) -> Result<OwnedAltCallRet, String> {
    Ok(OwnedAltCallRet {
        exit_mem_transfers: r.vec(r_callee_mem_transfer)?,
        callee_exit_var_nodes: r.vec(Reader::u16)?,
        callee_exit_node_map: r.vec(Reader::u16)?,
        ret_edge: r_edge_cert(r)?,
    })
}

fn w_alt_exit_spec(w: &mut Writer, a: &OwnedAltExitSpec) {
    w.vec(&a.postconditions, w_constraint);
    w_sym_core_state(w, &a.exit_core);
    w.vec(&a.exit_overrides, w_tracked_mem_byte);
}

fn r_alt_exit_spec(r: &mut Reader<'_>) -> Result<OwnedAltExitSpec, String> {
    Ok(OwnedAltExitSpec {
        postconditions: r.vec(r_constraint)?,
        exit_core: r_sym_core_state(r)?,
        exit_overrides: r.vec(r_tracked_mem_byte)?,
    })
}

fn w_rep_cert(w: &mut Writer, rep: &OwnedRepCert) {
    w_pub_op_hint(w, &rep.rcx_hint);
    w.u16(rep.zero_node);
    w.opt(&rep.done_edge, w_edge_cert);
    w.vec(&rep.body_hyps, w_constraint);
    w.vec(&rep.body_hyp_sources, |w, o| w.opt(o, |w, &x| w.u16(x)));
    w.vec(&rep.body_steps, w_verified_step);
    w.opt(&rep.rsi_hint, w_pub_op_hint);
    w.opt(&rep.rdi_hint, w_pub_op_hint);
    w.opt(&rep.src_mem, w_mem_access_cert);
    w.opt(&rep.dst_mem, w_mem_access_cert);
    w.u16(rep.new_rsi_raw_node);
    w.u16(rep.new_rsi_node);
    w.opt(&rep.new_rsi_eq_step, |w, &x| w.u16(x));
    w.u16(rep.new_rdi_raw_node);
    w.u16(rep.new_rdi_node);
    w.opt(&rep.new_rdi_eq_step, |w, &x| w.u16(x));
    w.u16(rep.new_rcx_raw_node);
    w.u16(rep.new_rcx_node);
    w.opt(&rep.new_rcx_eq_step, |w, &x| w.u16(x));
    w.opt(&rep.loop_edge, w_edge_cert);
}

fn r_rep_cert(r: &mut Reader<'_>) -> Result<OwnedRepCert, String> {
    Ok(OwnedRepCert {
        rcx_hint: r_pub_op_hint(r)?,
        zero_node: r.u16()?,
        done_edge: r.opt(r_edge_cert)?,
        body_hyps: r.vec(r_constraint)?,
        body_hyp_sources: r.vec(|r| r.opt(Reader::u16))?,
        body_steps: r.vec(r_verified_step)?,
        rsi_hint: r.opt(r_pub_op_hint)?,
        rdi_hint: r.opt(r_pub_op_hint)?,
        src_mem: r.opt(r_mem_access_cert)?,
        dst_mem: r.opt(r_mem_access_cert)?,
        new_rsi_raw_node: r.u16()?,
        new_rsi_node: r.u16()?,
        new_rsi_eq_step: r.opt(Reader::u16)?,
        new_rdi_raw_node: r.u16()?,
        new_rdi_node: r.u16()?,
        new_rdi_eq_step: r.opt(Reader::u16)?,
        new_rcx_raw_node: r.u16()?,
        new_rcx_node: r.u16()?,
        new_rcx_eq_step: r.opt(Reader::u16)?,
        loop_edge: r.opt(r_edge_cert)?,
    })
}

fn w_call_cert(w: &mut Writer, c: &OwnedCallCert) {
    w.u16(c.callee_idx);
    w_pub_op_hint(w, &c.rsp_hint);
    w.u16(c.new_rsp_raw_node);
    w.u16(c.new_rsp_node);
    w.opt(&c.new_rsp_eq_step, |w, &x| w.u16(x));
    w_mem_access_cert(w, &c.push_mem);
    w.u16(c.ret_addr_const_node);
    w.opt(&c.ret_addr_eq_step, |w, &x| w.u16(x));
    w.vec(&c.callee_var_subst, |w, &x| w.u16(x));
    w.vec(&c.callee_node_map, |w, &x| w.u16(x));
    w.vec(&c.callee_precond_proofs, |w, &x| w.u16(x));
    for o in &c.entry_reg_eq_steps {
        w.opt(o, |w, &x| w.u16(x));
    }
    for o in &c.entry_flag_eq_steps {
        w.opt(o, |w, &x| w.u16(x));
    }
    w.vec(&c.entry_ov_eq_steps, |w, o| w.opt(o, |w, &x| w.u16(x)));
    w.vec(&c.region_binds, w_callee_region_bind);
    w.vec(&c.exit_mem_transfers, w_callee_mem_transfer);
    w.vec(&c.callee_exit_var_nodes, |w, &x| w.u16(x));
    w.vec(&c.callee_exit_node_map, |w, &x| w.u16(x));
    w_edge_cert(w, &c.ret_edge);
    w.opt(&c.alt_ret, w_alt_call_ret);
}

fn r_call_cert(r: &mut Reader<'_>) -> Result<OwnedCallCert, String> {
    let callee_idx = r.u16()?;
    let rsp_hint = r_pub_op_hint(r)?;
    let new_rsp_raw_node = r.u16()?;
    let new_rsp_node = r.u16()?;
    let new_rsp_eq_step = r.opt(Reader::u16)?;
    let push_mem = r_mem_access_cert(r)?;
    let ret_addr_const_node = r.u16()?;
    let ret_addr_eq_step = r.opt(Reader::u16)?;
    let callee_var_subst = r.vec(Reader::u16)?;
    let callee_node_map = r.vec(Reader::u16)?;
    let callee_precond_proofs = r.vec(Reader::u16)?;
    let mut entry_reg_eq_steps = [None; 128];
    for slot in &mut entry_reg_eq_steps {
        *slot = r.opt(Reader::u16)?;
    }
    let mut entry_flag_eq_steps = [None; 8];
    for slot in &mut entry_flag_eq_steps {
        *slot = r.opt(Reader::u16)?;
    }
    let entry_ov_eq_steps = r.vec(|r| r.opt(Reader::u16))?;
    let region_binds = r.vec(r_callee_region_bind)?;
    let exit_mem_transfers = r.vec(r_callee_mem_transfer)?;
    let callee_exit_var_nodes = r.vec(Reader::u16)?;
    let callee_exit_node_map = r.vec(Reader::u16)?;
    let ret_edge = r_edge_cert(r)?;
    let alt_ret = r.opt(r_alt_call_ret)?;
    Ok(OwnedCallCert {
        callee_idx,
        rsp_hint,
        new_rsp_raw_node,
        new_rsp_node,
        new_rsp_eq_step,
        push_mem,
        ret_addr_const_node,
        ret_addr_eq_step,
        callee_var_subst,
        callee_node_map,
        callee_precond_proofs,
        entry_reg_eq_steps,
        entry_flag_eq_steps,
        entry_ov_eq_steps,
        region_binds,
        exit_mem_transfers,
        callee_exit_var_nodes,
        callee_exit_node_map,
        ret_edge,
        alt_ret,
    })
}

fn w_ret_cert(w: &mut Writer, rc: &OwnedRetCert) {
    w.bool(rc.use_alt_exit);
    w_pub_op_hint(w, &rc.rsp_hint);
    w_mem_access_cert(w, &rc.ret_mem);
    w.opt(&rc.ret_val_eq_step, |w, &x| w.u16(x));
    w.u16(rc.new_rsp_raw_node);
    w.u16(rc.new_rsp_node);
    w.opt(&rc.new_rsp_eq_step, |w, &x| w.u16(x));
    w.vec(&rc.exit_extra_var_subst, |w, &x| w.u16(x));
    w.vec(&rc.exit_extra_node_map, |w, &x| w.u16(x));
    w.vec(&rc.exit_postcond_proofs, |w, &x| w.u16(x));
    for o in &rc.exit_reg_eq_steps {
        w.opt(o, |w, &x| w.u16(x));
    }
    for o in &rc.exit_flag_eq_steps {
        w.opt(o, |w, &x| w.u16(x));
    }
    w.vec(&rc.exit_ov_eq_steps, |w, o| w.opt(o, |w, &x| w.u16(x)));
}

fn r_ret_cert(r: &mut Reader<'_>) -> Result<OwnedRetCert, String> {
    let use_alt_exit = r.bool()?;
    let rsp_hint = r_pub_op_hint(r)?;
    let ret_mem = r_mem_access_cert(r)?;
    let ret_val_eq_step = r.opt(Reader::u16)?;
    let new_rsp_raw_node = r.u16()?;
    let new_rsp_node = r.u16()?;
    let new_rsp_eq_step = r.opt(Reader::u16)?;
    let exit_extra_var_subst = r.vec(Reader::u16)?;
    let exit_extra_node_map = r.vec(Reader::u16)?;
    let exit_postcond_proofs = r.vec(Reader::u16)?;
    let mut exit_reg_eq_steps = [None; 128];
    for slot in &mut exit_reg_eq_steps {
        *slot = r.opt(Reader::u16)?;
    }
    let mut exit_flag_eq_steps = [None; 8];
    for slot in &mut exit_flag_eq_steps {
        *slot = r.opt(Reader::u16)?;
    }
    let exit_ov_eq_steps = r.vec(|r| r.opt(Reader::u16))?;
    Ok(OwnedRetCert {
        use_alt_exit,
        rsp_hint,
        ret_mem,
        ret_val_eq_step,
        new_rsp_raw_node,
        new_rsp_node,
        new_rsp_eq_step,
        exit_extra_var_subst,
        exit_extra_node_map,
        exit_postcond_proofs,
        exit_reg_eq_steps,
        exit_flag_eq_steps,
        exit_ov_eq_steps,
    })
}

fn w_iretq_cert(w: &mut Writer, ic: &OwnedIretqCert) {
    w_pub_op_hint(w, &ic.rsp_hint);
    w.u16(ic.cs_const_node);
    w.u16(ic.ss_const_node);
    w_mem_access_cert(w, &ic.frame_rip_mem);
    w.opt(&ic.rip_val_eq_step, |w, &x| w.u16(x));
    w_mem_access_cert(w, &ic.frame_cs_mem);
    w.opt(&ic.cs_val_eq_step, |w, &x| w.u16(x));
    w_mem_access_cert(w, &ic.frame_rflags_mem);
    w_mem_access_cert(w, &ic.frame_rsp_mem);
    w_pub_op_hint(w, &ic.new_rsp_hint);
    w_mem_access_cert(w, &ic.frame_ss_mem);
    w.opt(&ic.ss_val_eq_step, |w, &x| w.u16(x));
    w.vec(&ic.exit_postcond_proofs, |w, &x| w.u16(x));
    for o in &ic.exit_reg_eq_steps {
        w.opt(o, |w, &x| w.u16(x));
    }
    for o in &ic.exit_flag_eq_steps {
        w.opt(o, |w, &x| w.u16(x));
    }
    w.vec(&ic.exit_ov_eq_steps, |w, o| w.opt(o, |w, &x| w.u16(x)));
}

fn r_iretq_cert(r: &mut Reader<'_>) -> Result<OwnedIretqCert, String> {
    let rsp_hint = r_pub_op_hint(r)?;
    let cs_const_node = r.u16()?;
    let ss_const_node = r.u16()?;
    let frame_rip_mem = r_mem_access_cert(r)?;
    let rip_val_eq_step = r.opt(Reader::u16)?;
    let frame_cs_mem = r_mem_access_cert(r)?;
    let cs_val_eq_step = r.opt(Reader::u16)?;
    let frame_rflags_mem = r_mem_access_cert(r)?;
    let frame_rsp_mem = r_mem_access_cert(r)?;
    let new_rsp_hint = r_pub_op_hint(r)?;
    let frame_ss_mem = r_mem_access_cert(r)?;
    let ss_val_eq_step = r.opt(Reader::u16)?;
    let exit_postcond_proofs = r.vec(Reader::u16)?;
    let mut exit_reg_eq_steps = [None; 128];
    for slot in &mut exit_reg_eq_steps {
        *slot = r.opt(Reader::u16)?;
    }
    let mut exit_flag_eq_steps = [None; 8];
    for slot in &mut exit_flag_eq_steps {
        *slot = r.opt(Reader::u16)?;
    }
    let exit_ov_eq_steps = r.vec(|r| r.opt(Reader::u16))?;
    Ok(OwnedIretqCert {
        rsp_hint,
        cs_const_node,
        ss_const_node,
        frame_rip_mem,
        rip_val_eq_step,
        frame_cs_mem,
        cs_val_eq_step,
        frame_rflags_mem,
        frame_rsp_mem,
        new_rsp_hint,
        frame_ss_mem,
        ss_val_eq_step,
        exit_postcond_proofs,
        exit_reg_eq_steps,
        exit_flag_eq_steps,
        exit_ov_eq_steps,
    })
}

fn w_hlt_irq_cert(w: &mut Writer, h: &OwnedHltIrqCert) {
    w.u16(h.isr_idx);
    w.u32(h.isr_scratch_bytes);
    w.u8(h.stack_region_idx);
    w.u32(h.sp_off);
    w_pub_op_hint(w, &h.rsp_hint);
    w.u16(h.sp_off_raw_node);
    w.opt(&h.sp_off_eq_step, |w, &x| w.u16(x));
    w.u16(h.sp_bound_const_node);
    w.opt(&h.sp_bound_ule_step, |w, &x| w.u16(x));
    w.opt(&h.no_wrap_step, |w, &x| w.u16(x));
    w_edge_cert(w, &h.resume_edge);
}

fn r_hlt_irq_cert(r: &mut Reader<'_>) -> Result<OwnedHltIrqCert, String> {
    Ok(OwnedHltIrqCert {
        isr_idx: r.u16()?,
        isr_scratch_bytes: r.u32()?,
        stack_region_idx: r.u8()?,
        sp_off: r.u32()?,
        rsp_hint: r_pub_op_hint(r)?,
        sp_off_raw_node: r.u16()?,
        sp_off_eq_step: r.opt(Reader::u16)?,
        sp_bound_const_node: r.u16()?,
        sp_bound_ule_step: r.opt(Reader::u16)?,
        no_wrap_step: r.opt(Reader::u16)?,
        resume_edge: r_edge_cert(r)?,
    })
}

fn w_hlt_cert(w: &mut Writer, h: &OwnedHltCert) {
    w_edge_cert(w, &h.stay_edge);
    w.opt(&h.irq, w_hlt_irq_cert);
}

fn r_hlt_cert(r: &mut Reader<'_>) -> Result<OwnedHltCert, String> {
    Ok(OwnedHltCert {
        stay_edge: r_edge_cert(r)?,
        irq: r.opt(r_hlt_irq_cert)?,
    })
}

fn w_term_cert(w: &mut Writer, t: &OwnedTermCert) {
    match t {
        OwnedTermCert::Jmp(e) => {
            w.u8(0);
            w_edge_cert(w, e);
        }
        OwnedTermCert::Jcc {
            cond_node,
            flag_eq_step,
            taken_edge,
            not_taken_edge,
        } => {
            w.u8(1);
            w.opt(cond_node, |w, &x| w.u16(x));
            w.opt(flag_eq_step, |w, &x| w.u16(x));
            w.opt(taken_edge, w_edge_cert);
            w.opt(not_taken_edge, w_edge_cert);
        }
        OwnedTermCert::Ret(rc) => {
            w.u8(2);
            w_ret_cert(w, rc);
        }
        OwnedTermCert::Iretq(ic) => {
            w.u8(3);
            w_iretq_cert(w, ic);
        }
        OwnedTermCert::Hlt(hc) => {
            w.u8(4);
            w_hlt_cert(w, hc);
        }
        OwnedTermCert::Rep(rep) => {
            w.u8(5);
            w_rep_cert(w, rep);
        }
        OwnedTermCert::Call(call) => {
            w.u8(6);
            w_call_cert(w, call);
        }
        OwnedTermCert::Ud2Unreachable(uc) => {
            w.u8(7);
            w_ud2_cert(w, uc);
        }
        OwnedTermCert::Fallthrough { last_hint, edge } => {
            w.u8(8);
            w_inst_cert_hint(w, last_hint);
            w_edge_cert(w, edge);
        }
    }
}

fn r_term_cert(r: &mut Reader<'_>) -> Result<OwnedTermCert, String> {
    match r.u8()? {
        0 => Ok(OwnedTermCert::Jmp(r_edge_cert(r)?)),
        1 => Ok(OwnedTermCert::Jcc {
            cond_node: r.opt(Reader::u16)?,
            flag_eq_step: r.opt(Reader::u16)?,
            taken_edge: r.opt(r_edge_cert)?,
            not_taken_edge: r.opt(r_edge_cert)?,
        }),
        2 => Ok(OwnedTermCert::Ret(Box::new(r_ret_cert(r)?))),
        3 => Ok(OwnedTermCert::Iretq(Box::new(r_iretq_cert(r)?))),
        4 => Ok(OwnedTermCert::Hlt(Box::new(r_hlt_cert(r)?))),
        5 => Ok(OwnedTermCert::Rep(Box::new(r_rep_cert(r)?))),
        6 => Ok(OwnedTermCert::Call(Box::new(r_call_cert(r)?))),
        7 => Ok(OwnedTermCert::Ud2Unreachable(r_ud2_cert(r)?)),
        8 => Ok(OwnedTermCert::Fallthrough {
            last_hint: r_inst_cert_hint(r)?,
            edge: r_edge_cert(r)?,
        }),
        v => Err(format!("cert_codec: invalid OwnedTermCert {v}")),
    }
}

fn w_block_cert(w: &mut Writer, b: &OwnedBlockCert) {
    w.u16(b.num_vars);
    w.u16(b.num_entry_vars);
    w.u16(b.num_entry_assumptions);
    w.vec(&b.fresh_vars, w_fresh_var_decl);
    w.u16(b.entry_node_len);
    w.vec(&b.nodes, w_sym_node);
    w.vec(&b.assumptions, w_constraint);
    w_sym_core_state(w, &b.entry_core);
    w.vec(&b.entry_overrides, w_tracked_mem_byte);
    w.vec(&b.steps, w_verified_step);
    w.vec(&b.inst_hints, w_inst_cert_hint);
    w_term_cert(w, &b.term);
}

fn r_block_cert(r: &mut Reader<'_>) -> Result<OwnedBlockCert, String> {
    Ok(OwnedBlockCert {
        num_vars: r.u16()?,
        num_entry_vars: r.u16()?,
        num_entry_assumptions: r.u16()?,
        fresh_vars: r.vec(r_fresh_var_decl)?,
        entry_node_len: r.u16()?,
        nodes: r.vec(r_sym_node)?,
        assumptions: r.vec(r_constraint)?,
        entry_core: r_sym_core_state(r)?,
        entry_overrides: r.vec(r_tracked_mem_byte)?,
        steps: r.vec(r_verified_step)?,
        inst_hints: r.vec(r_inst_cert_hint)?,
        term: r_term_cert(r)?,
    })
}

fn w_sym_ymm_state(w: &mut Writer, y: &uws_x86_ct::symbolic::simd::SymYmmState) {
    for &b in &y.bytes {
        w_abs_byte(w, b);
    }
}

fn r_sym_ymm_state(r: &mut Reader<'_>) -> Result<uws_x86_ct::symbolic::simd::SymYmmState, String> {
    let mut bytes = [AbsByte::Secret; 512];
    for b in &mut bytes {
        *b = r_abs_byte(r)?;
    }
    Ok(uws_x86_ct::symbolic::simd::SymYmmState { bytes })
}

fn w_func_cert(w: &mut Writer, f: &OwnedFuncCert) {
    w.str(&f.name);
    w.u64(f.entry_rip);
    w.opt(&f.expected_irq_rip, |w, &x| w.u64(x));
    w.opt(&f.isr_frame_region, |w, &x| w.u8(x));
    w.u16(f.num_func_vars);
    w.u16(f.num_exit_vars);
    w.u16(f.entry_func_node_len);
    w.u16(f.ret_addr_node);
    w.vec(&f.func_nodes, w_sym_node);
    w.vec(&f.preconditions, w_constraint);
    w.vec(&f.precond_steps, w_verified_step);
    w.vec(&f.postconditions, w_constraint);
    w.vec(&f.regions, w_mem_region_spec);
    w.vec(&f.region_invs, w_region_val_inv);
    w_sym_core_state(w, &f.entry_core);
    w.vec(&f.entry_overrides, w_tracked_mem_byte);
    w_sym_core_state(w, &f.exit_core);
    w.vec(&f.exit_overrides, w_tracked_mem_byte);
    w.opt(&f.alt_exit, w_alt_exit_spec);
    w.vec(&f.blocks, w_block_cert);
    w.bool(f.uses_simd);
    w.vec(&f.block_entry_ymms, w_sym_ymm_state);
    w.opt(&f.exit_ymm, w_sym_ymm_state);
}

fn r_func_cert(r: &mut Reader<'_>) -> Result<OwnedFuncCert, String> {
    Ok(OwnedFuncCert {
        name: r.string()?,
        entry_rip: r.u64()?,
        expected_irq_rip: r.opt(Reader::u64)?,
        isr_frame_region: r.opt(Reader::u8)?,
        num_func_vars: r.u16()?,
        num_exit_vars: r.u16()?,
        entry_func_node_len: r.u16()?,
        ret_addr_node: r.u16()?,
        func_nodes: r.vec(r_sym_node)?,
        preconditions: r.vec(r_constraint)?,
        precond_steps: r.vec(r_verified_step)?,
        postconditions: r.vec(r_constraint)?,
        regions: r.vec(r_mem_region_spec)?,
        region_invs: r.vec(r_region_val_inv)?,
        entry_core: r_sym_core_state(r)?,
        entry_overrides: r.vec(r_tracked_mem_byte)?,
        exit_core: r_sym_core_state(r)?,
        exit_overrides: r.vec(r_tracked_mem_byte)?,
        alt_exit: r.opt(r_alt_exit_spec)?,
        blocks: r.vec(r_block_cert)?,
        uses_simd: r.bool()?,
        block_entry_ymms: r.vec(r_sym_ymm_state)?,
        exit_ymm: r.opt(r_sym_ymm_state)?,
    })
}

// ============================================================================
// Owned M3 Certificate Types
// ============================================================================

pub(crate) fn w_pub_mem_range(w: &mut Writer, p: &PubMemRange) {
    w.u8(p.region_idx);
    w.u16(p.off_node);
    w.u16(p.len_node);
}

fn r_pub_mem_range(r: &mut Reader<'_>) -> Result<PubMemRange, String> {
    Ok(PubMemRange {
        region_idx: r.u8()?,
        off_node: r.u16()?,
        len_node: r.u16()?,
    })
}

fn w_release_witness(w: &mut Writer, rw: &ReleaseWitness) {
    match *rw {
        ReleaseWitness::Reg { rp_idx, var_node } => {
            w.u8(0);
            w.u16(rp_idx);
            w.u16(var_node);
        }
        ReleaseWitness::MemSlice {
            rp_idx,
            region_idx,
            rsp_hint,
            ptr_node,
            ptr_eq_step,
            ptr_slot_mem,
            off_node,
            off_add_node,
            off_eq_step,
            len_node,
            len_eq_step,
            len_slot_mem,
            len_bound_step,
            end_add_node,
            end_no_ovf_step,
            end_bound_step,
        } => {
            w.u8(1);
            w.u16(rp_idx);
            w.u8(region_idx);
            w.opt(&rsp_hint, w_pub_op_hint);
            w.u16(ptr_node);
            w.opt(&ptr_eq_step, |w, &x| w.u16(x));
            w.opt(&ptr_slot_mem, w_mem_access_cert);
            w.u16(off_node);
            w.u16(off_add_node);
            w.opt(&off_eq_step, |w, &x| w.u16(x));
            w.u16(len_node);
            w.opt(&len_eq_step, |w, &x| w.u16(x));
            w.opt(&len_slot_mem, w_mem_access_cert);
            w.opt(&len_bound_step, |w, &x| w.u16(x));
            w.u16(end_add_node);
            w.opt(&end_no_ovf_step, |w, &x| w.u16(x));
            w.opt(&end_bound_step, |w, &x| w.u16(x));
        }
    }
}

fn r_release_witness(r: &mut Reader<'_>) -> Result<ReleaseWitness, String> {
    match r.u8()? {
        0 => Ok(ReleaseWitness::Reg {
            rp_idx: r.u16()?,
            var_node: r.u16()?,
        }),
        1 => Ok(ReleaseWitness::MemSlice {
            rp_idx: r.u16()?,
            region_idx: r.u8()?,
            rsp_hint: r.opt(r_pub_op_hint)?,
            ptr_node: r.u16()?,
            ptr_eq_step: r.opt(Reader::u16)?,
            ptr_slot_mem: r.opt(r_mem_access_cert)?,
            off_node: r.u16()?,
            off_add_node: r.u16()?,
            off_eq_step: r.opt(Reader::u16)?,
            len_node: r.u16()?,
            len_eq_step: r.opt(Reader::u16)?,
            len_slot_mem: r.opt(r_mem_access_cert)?,
            len_bound_step: r.opt(Reader::u16)?,
            end_add_node: r.u16()?,
            end_no_ovf_step: r.opt(Reader::u16)?,
            end_bound_step: r.opt(Reader::u16)?,
        }),
        v => Err(format!("cert_codec: invalid ReleaseWitness {v}")),
    }
}

fn w_pub_range_access_cert(w: &mut Writer, c: &PubRangeAccessCert) {
    w.u8(c.pub_range_idx);
    w.opt(&c.lo_ule_step, |w, &x| w.u16(x));
    w.u16(c.access_end_node);
    w.opt(&c.access_end_no_ovf_step, |w, &x| w.u16(x));
    w.u16(c.range_end_node);
    w.opt(&c.range_end_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&c.hi_ule_step, |w, &x| w.u16(x));
}

fn r_pub_range_access_cert(r: &mut Reader<'_>) -> Result<PubRangeAccessCert, String> {
    Ok(PubRangeAccessCert {
        pub_range_idx: r.u8()?,
        lo_ule_step: r.opt(Reader::u16)?,
        access_end_node: r.u16()?,
        access_end_no_ovf_step: r.opt(Reader::u16)?,
        range_end_node: r.u16()?,
        range_end_no_ovf_step: r.opt(Reader::u16)?,
        hi_ule_step: r.opt(Reader::u16)?,
    })
}

fn w_pub_range_write_mode(w: &mut Writer, m: uws_x86_ct::symbolic::cert::PubRangeWriteMode) {
    w.u8(match m {
        uws_x86_ct::symbolic::cert::PubRangeWriteMode::Create => 0,
        uws_x86_ct::symbolic::cert::PubRangeWriteMode::Extend => 1,
        uws_x86_ct::symbolic::cert::PubRangeWriteMode::Prepend => 2,
    });
}

fn r_pub_range_write_mode(
    r: &mut Reader<'_>,
) -> Result<uws_x86_ct::symbolic::cert::PubRangeWriteMode, String> {
    match r.u8()? {
        0 => Ok(uws_x86_ct::symbolic::cert::PubRangeWriteMode::Create),
        1 => Ok(uws_x86_ct::symbolic::cert::PubRangeWriteMode::Extend),
        2 => Ok(uws_x86_ct::symbolic::cert::PubRangeWriteMode::Prepend),
        v => Err(format!("cert_codec: invalid PubRangeWriteMode {v}")),
    }
}

fn w_pub_range_write_cert(w: &mut Writer, c: &PubRangeWriteCert) {
    w_pub_range_write_mode(w, c.mode);
    w.u8(c.target_range_idx);
    w.u16(c.new_off_node);
    w.u16(c.new_len_node);
    w.u16(c.write_off_node);
    w.u16(c.write_len_node);
    w.u16(c.write_end_node);
    w.opt(&c.write_end_no_ovf_step, |w, &x| w.u16(x));
    w.u16(c.old_end_node);
    w.opt(&c.old_end_no_ovf_step, |w, &x| w.u16(x));
    w.u16(c.new_end_node);
    w.opt(&c.new_end_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&c.lo_ule_step, |w, &x| w.u16(x));
    w.opt(&c.mid_ule_step, |w, &x| w.u16(x));
    w.opt(&c.hi_ule_step, |w, &x| w.u16(x));
}

fn r_pub_range_write_cert(r: &mut Reader<'_>) -> Result<PubRangeWriteCert, String> {
    Ok(PubRangeWriteCert {
        mode: r_pub_range_write_mode(r)?,
        target_range_idx: r.u8()?,
        new_off_node: r.u16()?,
        new_len_node: r.u16()?,
        write_off_node: r.u16()?,
        write_len_node: r.u16()?,
        write_end_node: r.u16()?,
        write_end_no_ovf_step: r.opt(Reader::u16)?,
        old_end_node: r.u16()?,
        old_end_no_ovf_step: r.opt(Reader::u16)?,
        new_end_node: r.u16()?,
        new_end_no_ovf_step: r.opt(Reader::u16)?,
        lo_ule_step: r.opt(Reader::u16)?,
        mid_ule_step: r.opt(Reader::u16)?,
        hi_ule_step: r.opt(Reader::u16)?,
    })
}

fn w_pub_range_survive_cert(w: &mut Writer, c: &PubRangeSurviveCert) {
    w.u8(c.pub_range_idx);
    w.bool(c.write_before_range);
    w.u16(c.w_end_node);
    w.opt(&c.w_end_no_ovf_step, |w, &x| w.u16(x));
    w.u16(c.pr_end_node);
    w.opt(&c.pr_end_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&c.disj_ule_step, |w, &x| w.u16(x));
}

fn r_pub_range_survive_cert(r: &mut Reader<'_>) -> Result<PubRangeSurviveCert, String> {
    Ok(PubRangeSurviveCert {
        pub_range_idx: r.u8()?,
        write_before_range: r.bool()?,
        w_end_node: r.u16()?,
        w_end_no_ovf_step: r.opt(Reader::u16)?,
        pr_end_node: r.u16()?,
        pr_end_no_ovf_step: r.opt(Reader::u16)?,
        disj_ule_step: r.opt(Reader::u16)?,
    })
}

fn w_pub_range_op(w: &mut Writer, op: &PubRangeOp) {
    match *op {
        PubRangeOp::Merge {
            idx_a,
            idx_b,
            new_off_node,
            new_len_node,
            end_a_node,
            end_a_no_ovf_step,
            end_b_node,
            end_b_no_ovf_step,
            new_end_node,
            new_end_no_ovf_step,
            ba_lo_ule_step,
            ab_overlap_ule_step,
            new_hi_ule_step,
        } => {
            w.u8(0);
            w.u8(idx_a);
            w.u8(idx_b);
            w.u16(new_off_node);
            w.u16(new_len_node);
            w.u16(end_a_node);
            w.opt(&end_a_no_ovf_step, |w, &x| w.u16(x));
            w.u16(end_b_node);
            w.opt(&end_b_no_ovf_step, |w, &x| w.u16(x));
            w.u16(new_end_node);
            w.opt(&new_end_no_ovf_step, |w, &x| w.u16(x));
            w.opt(&ba_lo_ule_step, |w, &x| w.u16(x));
            w.opt(&ab_overlap_ule_step, |w, &x| w.u16(x));
            w.opt(&new_hi_ule_step, |w, &x| w.u16(x));
        }
        PubRangeOp::PromoteOvs {
            region_idx,
            const_off,
            const_len,
            new_off_node,
            new_len_node,
            const_end_node,
            region_end_bound_step,
        } => {
            w.u8(1);
            w.u8(region_idx);
            w.u64(const_off);
            w.u64(const_len);
            w.u16(new_off_node);
            w.u16(new_len_node);
            w.u16(const_end_node);
            w.opt(&region_end_bound_step, |w, &x| w.u16(x));
        }
    }
}

fn r_pub_range_op(r: &mut Reader<'_>) -> Result<PubRangeOp, String> {
    match r.u8()? {
        0 => Ok(PubRangeOp::Merge {
            idx_a: r.u8()?,
            idx_b: r.u8()?,
            new_off_node: r.u16()?,
            new_len_node: r.u16()?,
            end_a_node: r.u16()?,
            end_a_no_ovf_step: r.opt(Reader::u16)?,
            end_b_node: r.u16()?,
            end_b_no_ovf_step: r.opt(Reader::u16)?,
            new_end_node: r.u16()?,
            new_end_no_ovf_step: r.opt(Reader::u16)?,
            ba_lo_ule_step: r.opt(Reader::u16)?,
            ab_overlap_ule_step: r.opt(Reader::u16)?,
            new_hi_ule_step: r.opt(Reader::u16)?,
        }),
        1 => Ok(PubRangeOp::PromoteOvs {
            region_idx: r.u8()?,
            const_off: r.u64()?,
            const_len: r.u64()?,
            new_off_node: r.u16()?,
            new_len_node: r.u16()?,
            const_end_node: r.u16()?,
            region_end_bound_step: r.opt(Reader::u16)?,
        }),
        v => Err(format!("cert_codec: invalid PubRangeOp {v}")),
    }
}

fn w_m3_rep_strided_copy_cert(w: &mut Writer, c: &M3RepStridedCopyCert) {
    w.u32(c.start_off);
    w.opt(&c.slot_cert, w_mem_stride_slot_cert);
    w.u16(c.slot_base_node);
    w.u32(c.win_lo);
    w.u32(c.win_hi);
    w.u16(c.rel_off_node);
    w.u16(c.win_lo_const_node);
    w.opt(&c.rel_lo_ule_step, |w, &x| w.u16(x));
    w.u16(c.rel_end_node);
    w.opt(&c.rel_end_no_ovf_step, |w, &x| w.u16(x));
    w.u16(c.win_hi_const_node);
    w.opt(&c.rel_hi_ule_step, |w, &x| w.u16(x));
    w.u16(c.dst_off_add_node);
    w.opt(&c.dst_off_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&c.dst_off_eq_step, |w, &x| w.u16(x));
    w.u64(c.src_win_lo);
    w.u16(c.src_delta_const_node);
    w.u16(c.src_align_add_node);
    w.opt(&c.src_align_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&c.src_align_eq_step, |w, &x| w.u16(x));
}

fn r_m3_rep_strided_copy_cert(r: &mut Reader<'_>) -> Result<M3RepStridedCopyCert, String> {
    Ok(M3RepStridedCopyCert {
        start_off: r.u32()?,
        slot_cert: r.opt(r_mem_stride_slot_cert)?,
        slot_base_node: r.u16()?,
        win_lo: r.u32()?,
        win_hi: r.u32()?,
        rel_off_node: r.u16()?,
        win_lo_const_node: r.u16()?,
        rel_lo_ule_step: r.opt(Reader::u16)?,
        rel_end_node: r.u16()?,
        rel_end_no_ovf_step: r.opt(Reader::u16)?,
        win_hi_const_node: r.u16()?,
        rel_hi_ule_step: r.opt(Reader::u16)?,
        dst_off_add_node: r.u16()?,
        dst_off_no_ovf_step: r.opt(Reader::u16)?,
        dst_off_eq_step: r.opt(Reader::u16)?,
        src_win_lo: r.u64()?,
        src_delta_const_node: r.u16()?,
        src_align_add_node: r.u16()?,
        src_align_no_ovf_step: r.opt(Reader::u16)?,
        src_align_eq_step: r.opt(Reader::u16)?,
    })
}

fn w_m3_edge_range_map(w: &mut Writer, m: &M3EdgeRangeMap) {
    w.u8(m.src_idx);
    w.opt(&m.lo_ule_step, |w, &x| w.u16(x));
    w.u16(m.dst_end_node);
    w.opt(&m.dst_end_no_ovf_step, |w, &x| w.u16(x));
    w.u16(m.src_end_node);
    w.opt(&m.src_end_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&m.hi_ule_step, |w, &x| w.u16(x));
}

fn r_m3_edge_range_map(r: &mut Reader<'_>) -> Result<M3EdgeRangeMap, String> {
    Ok(M3EdgeRangeMap {
        src_idx: r.u8()?,
        lo_ule_step: r.opt(Reader::u16)?,
        dst_end_node: r.u16()?,
        dst_end_no_ovf_step: r.opt(Reader::u16)?,
        src_end_node: r.u16()?,
        src_end_no_ovf_step: r.opt(Reader::u16)?,
        hi_ule_step: r.opt(Reader::u16)?,
    })
}

fn w_m3_call_range_bind(w: &mut Writer, b: &M3CallRangeBind) {
    w.u8(b.caller_pr_idx);
    w.opt(&b.shifted_off_node, |w, &x| w.u16(x));
    w.opt(&b.shifted_off_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&b.lo_ule_step, |w, &x| w.u16(x));
    w.u16(b.callee_end_node);
    w.opt(&b.callee_end_no_ovf_step, |w, &x| w.u16(x));
    w.u16(b.caller_end_node);
    w.opt(&b.caller_end_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&b.hi_ule_step, |w, &x| w.u16(x));
}

fn r_m3_call_range_bind(r: &mut Reader<'_>) -> Result<M3CallRangeBind, String> {
    Ok(M3CallRangeBind {
        caller_pr_idx: r.u8()?,
        shifted_off_node: r.opt(Reader::u16)?,
        shifted_off_no_ovf_step: r.opt(Reader::u16)?,
        lo_ule_step: r.opt(Reader::u16)?,
        callee_end_node: r.u16()?,
        callee_end_no_ovf_step: r.opt(Reader::u16)?,
        caller_end_node: r.u16()?,
        caller_end_no_ovf_step: r.opt(Reader::u16)?,
        hi_ule_step: r.opt(Reader::u16)?,
    })
}

fn w_m3_exit_range_transfer(w: &mut Writer, t: &M3ExitRangeTransfer) {
    w.u8(t.callee_pr_idx);
    w.u8(t.caller_region_idx);
    w.u16(t.caller_off_node);
    w.opt(&t.caller_off_eq_step, |w, &x| w.u16(x));
    w.u16(t.caller_len_node);
    w.opt(&t.caller_len_eq_step, |w, &x| w.u16(x));
    w.opt(&t.callee_end_node, |w, &x| w.u16(x));
    w.opt(&t.callee_end_no_ovf_step, |w, &x| w.u16(x));
    w.opt(&t.callee_end_bound_step, |w, &x| w.u16(x));
}

fn r_m3_exit_range_transfer(r: &mut Reader<'_>) -> Result<M3ExitRangeTransfer, String> {
    Ok(M3ExitRangeTransfer {
        callee_pr_idx: r.u8()?,
        caller_region_idx: r.u8()?,
        caller_off_node: r.u16()?,
        caller_off_eq_step: r.opt(Reader::u16)?,
        caller_len_node: r.u16()?,
        caller_len_eq_step: r.opt(Reader::u16)?,
        callee_end_node: r.opt(Reader::u16)?,
        callee_end_no_ovf_step: r.opt(Reader::u16)?,
        callee_end_bound_step: r.opt(Reader::u16)?,
    })
}

fn w_release_inst_cert(w: &mut Writer, c: &OwnedInstReleaseCert) {
    w.vec(&c.releases, w_release_witness);
    w.opt(&c.pub_range_load, w_pub_range_access_cert);
    w.opt(&c.pub_range_write, w_pub_range_write_cert);
    w.vec(&c.secret_store_survive, w_pub_range_survive_cert);
}

fn r_release_inst_cert(r: &mut Reader<'_>) -> Result<OwnedInstReleaseCert, String> {
    Ok(OwnedInstReleaseCert {
        releases: r.vec(r_release_witness)?,
        pub_range_load: r.opt(r_pub_range_access_cert)?,
        pub_range_write: r.opt(r_pub_range_write_cert)?,
        secret_store_survive: r.vec(r_pub_range_survive_cert)?,
    })
}

fn w_release_call_cert(w: &mut Writer, c: &OwnedCallReleaseCert) {
    w.vec(&c.pre_releases, w_release_witness);
    w.vec(&c.region_pub_binds, |w, o| w.opt(o, w_m3_call_range_bind));
    w.vec(&c.entry_range_binds, |w, o| w.opt(o, w_m3_call_range_bind));
    w.vec(&c.exit_range_transfers, w_m3_exit_range_transfer);
    w.vec(&c.ret_edge_ranges, w_m3_edge_range_map);
    w.vec(&c.post_call_pub_range_ops, w_pub_range_op);
    w.vec(&c.alt_exit_range_transfers, w_m3_exit_range_transfer);
    w.vec(&c.alt_ret_edge_ranges, w_m3_edge_range_map);
    w.vec(&c.alt_post_call_pub_range_ops, w_pub_range_op);
}

fn r_release_call_cert(r: &mut Reader<'_>) -> Result<OwnedCallReleaseCert, String> {
    Ok(OwnedCallReleaseCert {
        pre_releases: r.vec(r_release_witness)?,
        region_pub_binds: r.vec(|r| r.opt(r_m3_call_range_bind))?,
        entry_range_binds: r.vec(|r| r.opt(r_m3_call_range_bind))?,
        exit_range_transfers: r.vec(r_m3_exit_range_transfer)?,
        ret_edge_ranges: r.vec(r_m3_edge_range_map)?,
        post_call_pub_range_ops: r.vec(r_pub_range_op)?,
        alt_exit_range_transfers: r.vec(r_m3_exit_range_transfer)?,
        alt_ret_edge_ranges: r.vec(r_m3_edge_range_map)?,
        alt_post_call_pub_range_ops: r.vec(r_pub_range_op)?,
    })
}

fn w_release_block_cert(w: &mut Writer, b: &OwnedBlockReleaseCert) {
    w.vec(&b.entry_pub_ranges, w_pub_mem_range);
    w.u64(b.entry_untouched_regions);
    w.vec(&b.inst_certs, w_release_inst_cert);
    w.vec(&b.term_releases, w_release_witness);
    w.opt(&b.term_pub_range_load, w_pub_range_access_cert);
    w.opt(&b.term_pub_range_write, w_pub_range_write_cert);
    w.opt(&b.term_rep_strided_copy, w_m3_rep_strided_copy_cert);
    w.vec(&b.term_pub_range_ops, w_pub_range_op);
    w.vec(&b.edge_ranges, w_m3_edge_range_map);
    w.vec(&b.edge2_ranges, w_m3_edge_range_map);
    w.opt(&b.call_cert, w_release_call_cert);
    w.vec(&b.exit_ranges, w_m3_edge_range_map);
}

fn r_release_block_cert(r: &mut Reader<'_>) -> Result<OwnedBlockReleaseCert, String> {
    Ok(OwnedBlockReleaseCert {
        entry_pub_ranges: r.vec(r_pub_mem_range)?,
        entry_untouched_regions: r.u64()?,
        inst_certs: r.vec(r_release_inst_cert)?,
        term_releases: r.vec(r_release_witness)?,
        term_pub_range_load: r.opt(r_pub_range_access_cert)?,
        term_pub_range_write: r.opt(r_pub_range_write_cert)?,
        term_rep_strided_copy: r.opt(r_m3_rep_strided_copy_cert)?,
        term_pub_range_ops: r.vec(r_pub_range_op)?,
        edge_ranges: r.vec(r_m3_edge_range_map)?,
        edge2_ranges: r.vec(r_m3_edge_range_map)?,
        call_cert: r.opt(r_release_call_cert)?,
        exit_ranges: r.vec(r_m3_edge_range_map)?,
    })
}

fn w_release_func_cert(w: &mut Writer, f: &OwnedFuncReleaseCert) {
    w.vec(&f.entry_pub_ranges, w_pub_mem_range);
    w.vec(&f.exit_pub_ranges, w_pub_mem_range);
    w.vec(&f.alt_exit_pub_ranges, w_pub_mem_range);
    w.u64(f.alt_exit_untouched_regions);
    w.vec(&f.blocks, w_release_block_cert);
}

fn r_release_func_cert(r: &mut Reader<'_>) -> Result<OwnedFuncReleaseCert, String> {
    Ok(OwnedFuncReleaseCert {
        entry_pub_ranges: r.vec(r_pub_mem_range)?,
        exit_pub_ranges: r.vec(r_pub_mem_range)?,
        alt_exit_pub_ranges: r.vec(r_pub_mem_range)?,
        alt_exit_untouched_regions: r.u64()?,
        blocks: r.vec(r_release_block_cert)?,
    })
}

// ============================================================================
// High-level Contract / Unit / Layout Codecs
// ============================================================================

pub fn write_declared_fn_spec(w: &mut Writer, s: &DeclaredFnSpec) {
    w.str(&s.name);
    w.u64(s.entry_rip);
    w.opt(&s.expected_irq_rip, |w, &x| w.u64(x));
    w.opt(&s.isr_frame_region, |w, &x| w.u8(x));
    w.u32(s.max_stack_bytes);
    w.u16(s.num_func_vars);
    w.u16(s.num_exit_vars);
    w.u16(s.entry_func_node_len);
    w.u16(s.ret_addr_node);
    w.vec(&s.func_nodes, w_sym_node);
    w.vec(&s.preconditions, w_constraint);
    w.vec(&s.precond_steps, w_verified_step);
    w.vec(&s.postconditions, w_constraint);
    w.vec(&s.regions, w_mem_region_spec);
    w.vec(&s.region_invs, w_region_val_inv);
    w_sym_core_state(w, &s.entry_core);
    w.vec(&s.entry_overrides, w_tracked_mem_byte);
    w_sym_core_state(w, &s.exit_core);
    w.vec(&s.exit_overrides, w_tracked_mem_byte);
    w.opt(&s.alt_exit, w_alt_exit_spec);
    w.vec(&s.entry_pub_ranges, w_pub_mem_range);
    w.vec(&s.exit_pub_ranges, w_pub_mem_range);
    w.vec(&s.alt_exit_pub_ranges, w_pub_mem_range);
    w.u64(s.alt_exit_untouched_regions);
}

fn r_declared_fn_spec(r: &mut Reader<'_>) -> Result<DeclaredFnSpec, String> {
    Ok(DeclaredFnSpec {
        name: r.string()?,
        entry_rip: r.u64()?,
        expected_irq_rip: r.opt(Reader::u64)?,
        isr_frame_region: r.opt(Reader::u8)?,
        max_stack_bytes: r.u32()?,
        num_func_vars: r.u16()?,
        num_exit_vars: r.u16()?,
        entry_func_node_len: r.u16()?,
        ret_addr_node: r.u16()?,
        func_nodes: r.vec(r_sym_node)?,
        preconditions: r.vec(r_constraint)?,
        precond_steps: r.vec(r_verified_step)?,
        postconditions: r.vec(r_constraint)?,
        regions: r.vec(r_mem_region_spec)?,
        region_invs: r.vec(r_region_val_inv)?,
        entry_core: r_sym_core_state(r)?,
        entry_overrides: r.vec(r_tracked_mem_byte)?,
        exit_core: r_sym_core_state(r)?,
        exit_overrides: r.vec(r_tracked_mem_byte)?,
        alt_exit: r.opt(r_alt_exit_spec)?,
        entry_pub_ranges: r.vec(r_pub_mem_range)?,
        exit_pub_ranges: r.vec(r_pub_mem_range)?,
        alt_exit_pub_ranges: r.vec(r_pub_mem_range)?,
        alt_exit_untouched_regions: r.u64()?,
    })
}

pub fn encode_declared_fn_spec(s: &DeclaredFnSpec) -> Vec<u8> {
    let mut w = Writer::new();
    write_declared_fn_spec(&mut w, s);
    w.into_vec()
}

pub fn decode_declared_fn_spec(bytes: &[u8]) -> Result<DeclaredFnSpec, String> {
    let mut r = Reader::new(bytes);
    let spec = r_declared_fn_spec(&mut r)?;
    if r.remaining() != 0 {
        return Err(format!(
            "cert_codec: trailing {} bytes after declared_fn_spec",
            r.remaining()
        ));
    }
    Ok(spec)
}

pub fn encode_steady_state_layout(l: &OwnedSteadyStateLayout) -> Vec<u8> {
    let mut w = Writer::new();
    w.u64(l.run_network_rip);
    w.u64(l.stack_top);
    w.u16(l.num_func_vars);
    w.vec(&l.func_nodes, w_sym_node);
    w.vec(&l.preconditions, w_constraint);
    w.vec(&l.regions, w_mem_region_spec);
    w.vec(&l.region_invs, w_region_val_inv);
    w_sym_core_state(&mut w, &l.entry_core);
    w.vec(&l.entry_overrides, w_tracked_mem_byte);
    w.into_vec()
}

pub(crate) fn w_module_id(w: &mut Writer, id: BoundaryModuleId) {
    match id {
        BoundaryModuleId::Source(_) => {
            w.u8(1);
            w.str(id.name());
        }
        _ => {
            w.u8(0);
            let idx = BoundaryModuleId::ALL
                .iter()
                .position(|&x| x == id)
                .expect("BoundaryModuleId in ALL");
            w.u16(idx as u16);
        }
    }
}

pub(crate) fn r_module_id(r: &mut Reader<'_>) -> Result<BoundaryModuleId, String> {
    let tag = r.u8()?;
    match tag {
        0 => {
            let idx = r.u16()? as usize;
            BoundaryModuleId::ALL
                .get(idx)
                .copied()
                .ok_or_else(|| format!("cert_codec: invalid BoundaryModuleId index {idx}"))
        }
        1 => {
            let name = r.string()?;
            BoundaryModuleId::from_name(&name)
                .ok_or_else(|| format!("cert_codec: unknown source BoundaryModuleId `{name}`"))
        }
        _ => Err(format!("cert_codec: invalid BoundaryModuleId tag {tag}")),
    }
}

fn w_boundary_call_edge(w: &mut Writer, e: &BoundaryCallEdge) {
    w.str(&e.caller_name);
    w_module_id(w, e.callee_id);
    w.u64(e.callee_rip);
    w.usize(e.spec_variant);
    w.u16(e.nonvol_mask);
    w.u32(e.caller_stack_len);
    w.u32(e.call_stack_headroom);
    w.u32(e.callee_max_stack_bytes);
}

fn r_boundary_call_edge(r: &mut Reader<'_>) -> Result<BoundaryCallEdge, String> {
    Ok(BoundaryCallEdge {
        caller_name: r.string()?,
        callee_id: r_module_id(r)?,
        callee_rip: r.u64()?,
        spec_variant: r.usize()?,
        nonvol_mask: r.u16()?,
        caller_stack_len: r.u32()?,
        call_stack_headroom: r.u32()?,
        callee_max_stack_bytes: r.u32()?,
    })
}

pub fn encode_unit_cert(u: &CompositionalUnitCert) -> Vec<u8> {
    let mut w = Writer::new();
    w.buf.extend_from_slice(CODEC_MAGIC);
    w.u32(CODEC_VERSION);
    w.u64(u.key.0);
    w.usize(u.key.1);
    w.u16(u.key.2);
    w.str(&u.name);
    w_func_cert(&mut w, &u.root_cert);

    let mut internals: Vec<(u16, &OwnedFuncCert)> =
        u.internal_callees.iter().map(|(&k, v)| (k, v)).collect();
    internals.sort_by_key(|&(k, _)| k);
    w.u32(internals.len() as u32);
    for (k, v) in internals {
        w.u16(k);
        w_func_cert(&mut w, v);
    }

    let mut stubs: Vec<(u16, (u64, usize, u16))> =
        u.stub_targets.iter().map(|(&k, &v)| (k, v)).collect();
    stubs.sort_by_key(|&(k, _)| k);
    w.u32(stubs.len() as u32);
    for (k, (rip, var, nv)) in stubs {
        w.u16(k);
        w.u64(rip);
        w.usize(var);
        w.u16(nv);
    }

    w.opt(&u.local_isr_idx, |w, &x| w.u16(x));
    w.vec(&u.boundary_calls, w_boundary_call_edge);
    w.opt(&u.declared_spec, write_declared_fn_spec);
    w.opt(&u.m3_root_cert, w_release_func_cert);

    let mut m3_internals: Vec<(u16, &OwnedFuncReleaseCert)> =
        u.m3_internal_callees.iter().map(|(&k, v)| (k, v)).collect();
    m3_internals.sort_by_key(|&(k, _)| k);
    w.u32(m3_internals.len() as u32);
    for (k, v) in m3_internals {
        w.u16(k);
        w_release_func_cert(&mut w, v);
    }

    w.into_vec()
}

pub fn decode_unit_cert(bytes: &[u8]) -> Result<CompositionalUnitCert, String> {
    let mut r = Reader::new(bytes);
    let magic = r.take(4)?;
    if magic != CODEC_MAGIC {
        return Err("cert_codec: bad magic".to_string());
    }
    let ver = r.u32()?;
    if ver != CODEC_VERSION {
        return Err(format!("cert_codec: unsupported version {ver}"));
    }
    let key = (r.u64()?, r.usize()?, r.u16()?);
    let name = r.string()?;
    let root_cert = r_func_cert(&mut r)?;

    let int_len = r.u32()? as usize;
    let mut internal_callees = HashMap::with_capacity(int_len.min(4096));
    for _ in 0..int_len {
        let k = r.u16()?;
        let v = r_func_cert(&mut r)?;
        internal_callees.insert(k, v);
    }

    let stub_len = r.u32()? as usize;
    let mut stub_targets = HashMap::with_capacity(stub_len.min(4096));
    for _ in 0..stub_len {
        let k = r.u16()?;
        let rip = r.u64()?;
        let var = r.usize()?;
        let nv = r.u16()?;
        stub_targets.insert(k, (rip, var, nv));
    }

    let local_isr_idx = r.opt(Reader::u16)?;
    let boundary_calls = r.vec(r_boundary_call_edge)?;
    let declared_spec = r.opt(r_declared_fn_spec)?;
    let m3_root_cert = r.opt(r_release_func_cert)?;

    let m3_int_len = r.u32()? as usize;
    let mut m3_internal_callees = HashMap::with_capacity(m3_int_len.min(4096));
    for _ in 0..m3_int_len {
        let k = r.u16()?;
        let v = r_release_func_cert(&mut r)?;
        m3_internal_callees.insert(k, v);
    }

    if r.remaining() != 0 {
        return Err(format!(
            "cert_codec: trailing {} bytes after unit cert",
            r.remaining()
        ));
    }

    Ok(CompositionalUnitCert {
        key,
        name,
        root_cert,
        internal_callees,
        stub_targets,
        local_isr_idx,
        boundary_calls,
        declared_spec,
        m3_root_cert,
        m3_internal_callees,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cert_codec_roundtrip_and_truncation() {
        let unit = CompositionalUnitCert {
            key: (0x140001000, 1, 0x2f),
            name: "test_fn".to_string(),
            root_cert: OwnedFuncCert {
                name: "test_fn".to_string(),
                entry_rip: 0x140001000,
                expected_irq_rip: Some(0x140000100),
                isr_frame_region: Some(0),
                num_func_vars: 2,
                num_exit_vars: 3,
                entry_func_node_len: 4,
                ret_addr_node: 1,
                func_nodes: vec![SymNode::Const(0), SymNode::Var(0)],
                preconditions: vec![Constraint::Ule { a: 0, b: 1 }],
                precond_steps: vec![VerifiedStep {
                    rule: ProofRule::EqRefl,
                    out: Constraint::Ule { a: 0, b: 0 },
                }],
                postconditions: vec![],
                regions: vec![MemRegionSpec {
                    kind: RegionKind::StackFrame,
                    base_node: 0,
                    len_node: 1,
                    default_class: RegionDefault::Secret,
                    is_sink: false,
                    is_dma: false,
                }],
                region_invs: vec![RegionValInv {
                    region_idx: 0,
                    start_off: 8,
                    end_off: 16,
                    stride: 8,
                    field_off: 0,
                    kind: RegionValInvKind::WordRange {
                        width: Width::W64,
                        lo: 0,
                        hi: 1024,
                    },
                }],
                entry_core: SymCoreState {
                    regs: [AbsByte::Secret; 128],
                    flags: SymFlags {
                        cf: AbsFlag::Secret,
                        pf: AbsFlag::Secret,
                        af: AbsFlag::Secret,
                        zf: AbsFlag::Const(false),
                        sf: AbsFlag::Secret,
                        of: AbsFlag::Secret,
                        df: AbsFlag::Const(false),
                        if_flag: AbsFlag::Const(true),
                    },
                    rip: 0x140001000,
                },
                entry_overrides: vec![TrackedMemByte {
                    region_idx: 0,
                    off: 0,
                    val: AbsByte::Const(0x42),
                }],
                exit_core: SymCoreState {
                    regs: [AbsByte::Secret; 128],
                    flags: SymFlags {
                        cf: AbsFlag::Secret,
                        pf: AbsFlag::Secret,
                        af: AbsFlag::Secret,
                        zf: AbsFlag::Secret,
                        sf: AbsFlag::Secret,
                        of: AbsFlag::Secret,
                        df: AbsFlag::Const(false),
                        if_flag: AbsFlag::Const(true),
                    },
                    rip: 0x140001020,
                },
                exit_overrides: vec![],
                alt_exit: None,
                blocks: vec![],
                uses_simd: false,
                block_entry_ymms: vec![],
                exit_ymm: None,
            },
            internal_callees: HashMap::new(),
            stub_targets: HashMap::from([(2, (0x140002000, 0, 0x1f))]),
            local_isr_idx: Some(1),
            boundary_calls: vec![BoundaryCallEdge {
                caller_name: "test_fn".to_string(),
                callee_id: BoundaryModuleId::ArchIdleWait,
                callee_rip: 0x140002000,
                spec_variant: 0,
                nonvol_mask: 0x1f,
                caller_stack_len: 1024,
                call_stack_headroom: 512,
                callee_max_stack_bytes: 256,
            }],
            declared_spec: None,
            m3_root_cert: Some(OwnedFuncReleaseCert {
                entry_pub_ranges: vec![PubMemRange {
                    region_idx: 0,
                    off_node: 0,
                    len_node: 1,
                }],
                exit_pub_ranges: vec![],
                alt_exit_pub_ranges: vec![],
                alt_exit_untouched_regions: 0x3,
                blocks: vec![],
            }),
            m3_internal_callees: HashMap::new(),
        };

        let bytes = encode_unit_cert(&unit);
        let decoded = decode_unit_cert(&bytes).expect("decode_unit_cert");
        assert_eq!(decoded.key, unit.key);
        assert_eq!(decoded.name, unit.name);
        assert_eq!(decoded.stub_targets, unit.stub_targets);
        assert_eq!(decoded.local_isr_idx, unit.local_isr_idx);
        assert_eq!(decoded.boundary_calls, unit.boundary_calls);
        assert!(decoded.m3_root_cert.is_some());

        // Truncated bytes must fail cleanly.
        assert!(decode_unit_cert(&bytes[..bytes.len() - 1]).is_err());
        assert!(decode_unit_cert(&bytes[..3]).is_err());
    }
}
