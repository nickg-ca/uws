//! Verus-verified `x86_64` byte-level machine instruction decoder (`decode_x86_64`).
//!
//! Decodes prefixes (`0x66`, `0xf2`, `0xf3`, REX `0x40..=0x4f`), 1-byte and `0x0f`
//! 2-byte opcodes, ModR/M, SIB, displacements, RIP-relative addressing, and
//! immediates. Fails closed (`None`) on any unknown opcode, trap instruction
//! (`ud2`, `int3`), or truncated instruction stream.

use crate::isa::model::*;
use crate::isa::simd::*;
use vstd::prelude::*;

verus! {

pub open spec fn spec_read_u8(code: Seq<u8>, pos: int) -> Option<(u8, usize)> {
    if pos < 0 || pos >= code.len() || pos >= usize::MAX as int {
        None
    } else {
        Some((code[pos], (pos + 1) as usize))
    }
}

fn read_u8(code: &[u8], pos: usize) -> (res: Option<(u8, usize)>)
    requires
        pos <= code@.len(),
    ensures
        res == spec_read_u8(code@, pos as int),
        res matches Some((b, npos)) ==> pos < code@.len() && npos == pos + 1 && b == code@[pos as int],
{
    if pos >= code.len() {
        None
    } else {
        Some((code[pos], pos + 1))
    }
}

pub open spec fn spec_read_u16_le(code: Seq<u8>, pos: int) -> Option<(u16, usize)> {
    if pos < 0 || code.len() - pos < 2 || pos + 2 > usize::MAX as int {
        None
    } else {
        let b0 = code[pos] as u16;
        let b1 = code[pos + 1] as u16;
        Some(((b0 | (b1 << 8)) as u16, (pos + 2) as usize))
    }
}

fn read_u16_le(code: &[u8], pos: usize) -> (res: Option<(u16, usize)>)
    requires
        pos <= code@.len(),
    ensures
        res == spec_read_u16_le(code@, pos as int),
        res matches Some((_, npos)) ==> pos + 2 <= code@.len() && npos == pos + 2,
{
    if code.len() - pos < 2 {
        None
    } else {
        let b0 = code[pos] as u16;
        let b1 = code[pos + 1] as u16;
        Some((b0 | (b1 << 8), pos + 2))
    }
}

pub open spec fn spec_read_u32_le(code: Seq<u8>, pos: int) -> Option<(u32, usize)> {
    if pos < 0 || code.len() - pos < 4 || pos + 4 > usize::MAX as int {
        None
    } else {
        let b0 = code[pos] as u32;
        let b1 = code[pos + 1] as u32;
        let b2 = code[pos + 2] as u32;
        let b3 = code[pos + 3] as u32;
        Some(((b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)) as u32, (pos + 4) as usize))
    }
}

fn read_u32_le(code: &[u8], pos: usize) -> (res: Option<(u32, usize)>)
    requires
        pos <= code@.len(),
    ensures
        res == spec_read_u32_le(code@, pos as int),
        res matches Some((_, npos)) ==> pos + 4 <= code@.len() && npos == pos + 4,
{
    if code.len() - pos < 4 {
        None
    } else {
        let b0 = code[pos] as u32;
        let b1 = code[pos + 1] as u32;
        let b2 = code[pos + 2] as u32;
        let b3 = code[pos + 3] as u32;
        Some((b0 | (b1 << 8) | (b2 << 16) | (b3 << 24), pos + 4))
    }
}

pub open spec fn spec_read_u64_le(code: Seq<u8>, pos: int) -> Option<(u64, usize)> {
    if pos < 0 || code.len() - pos < 8 || pos + 8 > usize::MAX as int {
        None
    } else {
        let lo = ((code[pos] as u64)
            | ((code[pos + 1] as u64) << 8)
            | ((code[pos + 2] as u64) << 16)
            | ((code[pos + 3] as u64) << 24)) as u64;
        let hi = ((code[pos + 4] as u64)
            | ((code[pos + 5] as u64) << 8)
            | ((code[pos + 6] as u64) << 16)
            | ((code[pos + 7] as u64) << 24)) as u64;
        Some(((lo | (hi << 32)) as u64, (pos + 8) as usize))
    }
}

fn read_u64_le(code: &[u8], pos: usize) -> (res: Option<(u64, usize)>)
    requires
        pos <= code@.len(),
    ensures
        res == spec_read_u64_le(code@, pos as int),
        res matches Some((_, npos)) ==> pos + 8 <= code@.len() && npos == pos + 8,
{
    if code.len() - pos < 8 {
        None
    } else {
        let lo = (code[pos] as u64)
            | ((code[pos + 1] as u64) << 8)
            | ((code[pos + 2] as u64) << 16)
            | ((code[pos + 3] as u64) << 24);
        let hi = (code[pos + 4] as u64)
            | ((code[pos + 5] as u64) << 8)
            | ((code[pos + 6] as u64) << 16)
            | ((code[pos + 7] as u64) << 24);
        Some((lo | (hi << 32), pos + 8))
    }
}

pub open spec fn spec_sext_u8_to_u64(b: u8) -> u64 {
    spec_sign_extend(b as u64, Width::W8, Width::W64)
}

#[verifier::when_used_as_spec(spec_sext_u8_to_u64)]
fn sext_u8_to_u64(b: u8) -> (r: u64)
    ensures r == spec_sext_u8_to_u64(b),
{
    sign_extend_val(b as u64, Width::W8, Width::W64)
}

pub open spec fn spec_sext_u32_to_u64(v: u32) -> u64 {
    spec_sign_extend(v as u64, Width::W32, Width::W64)
}

#[verifier::when_used_as_spec(spec_sext_u32_to_u64)]
fn sext_u32_to_u64(v: u32) -> (r: u64)
    ensures r == spec_sext_u32_to_u64(v),
{
    sign_extend_val(v as u64, Width::W32, Width::W64)
}

pub open spec fn spec_sext_u8_to_i64(b: u8) -> i64 {
    spec_sign_extend(b as u64, Width::W8, Width::W64) as i64
}

#[verifier::when_used_as_spec(spec_sext_u8_to_i64)]
fn sext_u8_to_i64(b: u8) -> (r: i64)
    ensures r == spec_sext_u8_to_i64(b),
{
    sign_extend_val(b as u64, Width::W8, Width::W64) as i64
}

pub open spec fn spec_sext_u32_to_i64(v: u32) -> i64 {
    spec_sign_extend(v as u64, Width::W32, Width::W64) as i64
}

#[verifier::when_used_as_spec(spec_sext_u32_to_i64)]
fn sext_u32_to_i64(v: u32) -> (r: i64)
    ensures r == spec_sext_u32_to_i64(v),
{
    sign_extend_val(v as u64, Width::W32, Width::W64) as i64
}

pub open spec fn spec_op_width(rex_w: bool, has_66: bool) -> Width {
    if rex_w {
        Width::W64
    } else if has_66 {
        Width::W16
    } else {
        Width::W32
    }
}

#[verifier::when_used_as_spec(spec_op_width)]
fn op_width(rex_w: bool, has_66: bool) -> (r: Width)
    ensures r == spec_op_width(rex_w, has_66),
{
    if rex_w {
        Width::W64
    } else if has_66 {
        Width::W16
    } else {
        Width::W32
    }
}

pub open spec fn spec_alu_op_from_code(idx: u8) -> AluOp {
    let k = idx & 7;
    if k == 0 {
        AluOp::Add
    } else if k == 1 {
        AluOp::Or
    } else if k == 2 {
        AluOp::Adc
    } else if k == 3 {
        AluOp::Sbb
    } else if k == 4 {
        AluOp::And
    } else if k == 5 {
        AluOp::Sub
    } else if k == 6 {
        AluOp::Xor
    } else {
        AluOp::Cmp
    }
}

#[verifier::when_used_as_spec(spec_alu_op_from_code)]
fn alu_op_from_code(idx: u8) -> (r: AluOp)
    ensures r == spec_alu_op_from_code(idx),
{
    let k = idx & 7;
    if k == 0 {
        AluOp::Add
    } else if k == 1 {
        AluOp::Or
    } else if k == 2 {
        AluOp::Adc
    } else if k == 3 {
        AluOp::Sbb
    } else if k == 4 {
        AluOp::And
    } else if k == 5 {
        AluOp::Sub
    } else if k == 6 {
        AluOp::Xor
    } else {
        AluOp::Cmp
    }
}

pub open spec fn spec_shift_op_from_ext(ext: u8) -> Option<ShiftOp> {
    let k = ext & 7;
    if k == 0 {
        Some(ShiftOp::Rol)
    } else if k == 1 {
        Some(ShiftOp::Ror)
    } else if k == 4 {
        Some(ShiftOp::Shl)
    } else if k == 5 {
        Some(ShiftOp::Shr)
    } else if k == 7 {
        Some(ShiftOp::Sar)
    } else {
        None
    }
}

#[verifier::when_used_as_spec(spec_shift_op_from_ext)]
fn shift_op_from_ext(ext: u8) -> (r: Option<ShiftOp>)
    ensures r == spec_shift_op_from_ext(ext),
{
    let k = ext & 7;
    if k == 0 {
        Some(ShiftOp::Rol)
    } else if k == 1 {
        Some(ShiftOp::Ror)
    } else if k == 4 {
        Some(ShiftOp::Shl)
    } else if k == 5 {
        Some(ShiftOp::Shr)
    } else if k == 7 {
        Some(ShiftOp::Sar)
    } else {
        None
    }
}

pub open spec fn spec_rm_to_operand(rm: RegOrMem) -> Operand {
    match rm {
        RegOrMem::Reg(r) => Operand::Reg(r),
        RegOrMem::Mem(a) => Operand::Mem(a),
    }
}

#[verifier::when_used_as_spec(spec_rm_to_operand)]
fn rm_to_operand(rm: RegOrMem) -> (r: Operand)
    ensures r == spec_rm_to_operand(rm),
{
    match rm {
        RegOrMem::Reg(r) => Operand::Reg(r),
        RegOrMem::Mem(a) => Operand::Mem(a),
    }
}

#[verifier::opaque]
pub open spec fn spec_decode_modrm(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> Option<(u8, u8, RegOrMem, usize)> {
    match spec_read_u8(code, pos) {
        None => None,
        Some((modrm, p1)) => {
            let mod_bits = (modrm >> 6) & 3;
            let ext_f = (modrm >> 3) & 7;
            let reg_f = ext_f | (if rex_r { 8 } else { 0 });
            let rm_low = modrm & 7;
            let rm_reg = rm_low | (if rex_b { 8 } else { 0 });
            if mod_bits == 3 {
                Some((reg_f, ext_f, RegOrMem::Reg(rm_reg), p1))
            } else if rm_low != 4 {
                if mod_bits == 0 && rm_low == 5 {
                    match spec_read_u32_le(code, p1 as int) {
                        None => None,
                        Some((d32, p2)) => Some((
                            reg_f,
                            ext_f,
                            RegOrMem::Mem(MemAddr {
                                base: None,
                                index: None,
                                disp: spec_sext_u32_to_i64(d32),
                                rip_rel: true,
                            }),
                            p2,
                        )),
                    }
                } else {
                    let dp = if mod_bits == 0 {
                        Some((0i64, p1))
                    } else if mod_bits == 1 {
                        match spec_read_u8(code, p1 as int) {
                            Some((d8, p)) => Some((spec_sext_u8_to_i64(d8), p)),
                            None => None,
                        }
                    } else {
                        match spec_read_u32_le(code, p1 as int) {
                            Some((d32, p)) => Some((spec_sext_u32_to_i64(d32), p)),
                            None => None,
                        }
                    };
                    match dp {
                        None => None,
                        Some((disp, p2)) => Some((
                            reg_f,
                            ext_f,
                            RegOrMem::Mem(MemAddr {
                                base: Some(rm_reg),
                                index: None,
                                disp,
                                rip_rel: false,
                            }),
                            p2,
                        )),
                    }
                }
            } else {
                match spec_read_u8(code, p1 as int) {
                    None => None,
                    Some((sib, p2)) => {
                        let sc_bits = (sib >> 6) & 3;
                        let scale: u8 = if sc_bits == 0 {
                            1
                        } else if sc_bits == 1 {
                            2
                        } else if sc_bits == 2 {
                            4
                        } else {
                            8
                        };
                        let idx_low = (sib >> 3) & 7;
                        let idx_reg = idx_low | (if rex_x { 8 } else { 0 });
                        let index = if idx_reg == 4 {
                            None
                        } else {
                            Some((idx_reg, scale))
                        };
                        let base_low = sib & 7;
                        let base_reg = base_low | (if rex_b { 8 } else { 0 });
                        if mod_bits == 0 && base_low == 5 {
                            match spec_read_u32_le(code, p2 as int) {
                                None => None,
                                Some((d32, p3)) => Some((
                                    reg_f,
                                    ext_f,
                                    RegOrMem::Mem(MemAddr {
                                        base: None,
                                        index,
                                        disp: spec_sext_u32_to_i64(d32),
                                        rip_rel: false,
                                    }),
                                    p3,
                                )),
                            }
                        } else {
                            let dp = if mod_bits == 0 {
                                Some((0i64, p2))
                            } else if mod_bits == 1 {
                                match spec_read_u8(code, p2 as int) {
                                    Some((d8, p)) => Some((spec_sext_u8_to_i64(d8), p)),
                                    None => None,
                                }
                            } else {
                                match spec_read_u32_le(code, p2 as int) {
                                    Some((d32, p)) => Some((spec_sext_u32_to_i64(d32), p)),
                                    None => None,
                                }
                            };
                            match dp {
                                None => None,
                                Some((disp, p3)) => Some((
                                    reg_f,
                                    ext_f,
                                    RegOrMem::Mem(MemAddr {
                                        base: Some(base_reg),
                                        index,
                                        disp,
                                        rip_rel: false,
                                    }),
                                    p3,
                                )),
                            }
                        }
                    }
                }
            }
        }
    }
}

fn decode_modrm(
    code: &[u8],
    pos: usize,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> (res: Option<(u8, u8, RegOrMem, usize)>)
    requires
        pos <= code@.len(),
    ensures
        res == spec_decode_modrm(code@, pos as int, rex_r, rex_x, rex_b),
        res matches Some((reg_f, ext_f, _rm, npos)) ==>
            reg_f < 16u8 && ext_f < 8u8 && pos < npos && npos <= code@.len() && npos - pos <= 6,
{
    reveal(spec_decode_modrm);
    let (modrm, p1) = match read_u8(code, pos) {
        Some(x) => x,
        None => return None,
    };
    let mod_bits = (modrm >> 6) & 3;
    let ext_f = (modrm >> 3) & 7;
    assert(ext_f < 8u8) by (bit_vector) requires ext_f == ((modrm >> 3u8) & 7u8);
    let reg_f = ext_f | (if rex_r { 8 } else { 0 });
    assert(reg_f < 16u8) by (bit_vector)
        requires ext_f < 8u8, reg_f == (ext_f | (if rex_r { 8u8 } else { 0u8 }));
    let rm_low = modrm & 7;
    let rm_reg = rm_low | (if rex_b { 8 } else { 0 });
    assert(rm_reg < 16u8) by (bit_vector)
        requires rm_low == (modrm & 7u8), rm_reg == (rm_low | (if rex_b { 8u8 } else { 0u8 }));

    if mod_bits == 3 {
        return Some((reg_f, ext_f, RegOrMem::Reg(rm_reg), p1));
    }

    if rm_low != 4 {
        if mod_bits == 0 && rm_low == 5 {
            let (d32, p2) = match read_u32_le(code, p1) {
                Some(x) => x,
                None => return None,
            };
            let addr = MemAddr {
                base: None,
                index: None,
                disp: sext_u32_to_i64(d32),
                rip_rel: true,
            };
            return Some((reg_f, ext_f, RegOrMem::Mem(addr), p2));
        }
        let (disp, p2) = if mod_bits == 0 {
            (0i64, p1)
        } else if mod_bits == 1 {
            match read_u8(code, p1) {
                Some((d8, p)) => (sext_u8_to_i64(d8), p),
                None => return None,
            }
        } else {
            match read_u32_le(code, p1) {
                Some((d32, p)) => (sext_u32_to_i64(d32), p),
                None => return None,
            }
        };
        let addr = MemAddr {
            base: Some(rm_reg),
            index: None,
            disp,
            rip_rel: false,
        };
        return Some((reg_f, ext_f, RegOrMem::Mem(addr), p2));
    }

    // SIB byte follows
    let (sib, p2) = match read_u8(code, p1) {
        Some(x) => x,
        None => return None,
    };
    let sc_bits = (sib >> 6) & 3;
    let scale: u8 = if sc_bits == 0 {
        1
    } else if sc_bits == 1 {
        2
    } else if sc_bits == 2 {
        4
    } else {
        8
    };
    let idx_low = (sib >> 3) & 7;
    let idx_reg = idx_low | (if rex_x { 8 } else { 0 });
    assert(idx_reg < 16u8) by (bit_vector)
        requires idx_low == ((sib >> 3u8) & 7u8), idx_reg == (idx_low | (if rex_x { 8u8 } else { 0u8 }));
    let index = if idx_reg == 4 {
        None
    } else {
        Some((idx_reg, scale))
    };

    let base_low = sib & 7;
    let base_reg = base_low | (if rex_b { 8 } else { 0 });
    assert(base_reg < 16u8) by (bit_vector)
        requires base_low == (sib & 7u8), base_reg == (base_low | (if rex_b { 8u8 } else { 0u8 }));

    if mod_bits == 0 && base_low == 5 {
        let (d32, p3) = match read_u32_le(code, p2) {
            Some(x) => x,
            None => return None,
        };
        let addr = MemAddr {
            base: None,
            index,
            disp: sext_u32_to_i64(d32),
            rip_rel: false,
        };
        return Some((reg_f, ext_f, RegOrMem::Mem(addr), p3));
    }

    let (disp, p3) = if mod_bits == 0 {
        (0i64, p2)
    } else if mod_bits == 1 {
        match read_u8(code, p2) {
            Some((d8, p)) => (sext_u8_to_i64(d8), p),
            None => return None,
        }
    } else {
        match read_u32_le(code, p2) {
            Some((d32, p)) => (sext_u32_to_i64(d32), p),
            None => return None,
        }
    };
    let addr = MemAddr {
        base: Some(base_reg),
        index,
        disp,
        rip_rel: false,
    };
    Some((reg_f, ext_f, RegOrMem::Mem(addr), p3))
}

pub open spec fn spec_read_imm_for_width(code: Seq<u8>, pos: int, w: Width) -> Option<(u64, usize)> {
    match w {
        Width::W8 => match spec_read_u8(code, pos) {
            Some((b, p)) => Some((b as u64, p)),
            None => None,
        },
        Width::W16 => match spec_read_u16_le(code, pos) {
            Some((v, p)) => Some((v as u64, p)),
            None => None,
        },
        Width::W32 => match spec_read_u32_le(code, pos) {
            Some((v, p)) => Some((v as u64, p)),
            None => None,
        },
        Width::W64 => match spec_read_u32_le(code, pos) {
            Some((v, p)) => Some((spec_sext_u32_to_u64(v), p)),
            None => None,
        },
    }
}

fn read_imm_for_width(code: &[u8], pos: usize, w: Width) -> (res: Option<(u64, usize)>)
    requires
        pos <= code@.len(),
    ensures
        res == spec_read_imm_for_width(code@, pos as int, w),
        res matches Some((_, npos)) ==> pos < npos && npos <= code@.len() && npos - pos <= 4,
{
    match w {
        Width::W8 => match read_u8(code, pos) {
            Some((b, p)) => Some((b as u64, p)),
            None => None,
        },
        Width::W16 => match read_u16_le(code, pos) {
            Some((v, p)) => Some((v as u64, p)),
            None => None,
        },
        Width::W32 => match read_u32_le(code, pos) {
            Some((v, p)) => Some((v as u64, p)),
            None => None,
        },
        Width::W64 => match read_u32_le(code, pos) {
            Some((v, p)) => Some((sext_u32_to_u64(v), p)),
            None => None,
        },
    }
}

pub open spec fn spec_finish_decode(
    inst: X86Inst,
    off: int,
    end_pos: usize,
    code_len: int,
) -> Option<(X86Inst, usize)> {
    if off < 0 || (end_pos as int) <= off || (end_pos as int) > code_len {
        None
    } else {
        let len = (end_pos as int) - off;
        if len > 15 {
            None
        } else {
            Some((inst, len as usize))
        }
    }
}

#[verifier::when_used_as_spec(spec_finish_decode_exec)]
fn finish_decode(
    inst: X86Inst,
    off: usize,
    end_pos: usize,
    code_len: usize,
) -> (r: Option<(X86Inst, usize)>)
    requires
        off < end_pos,
        end_pos <= code_len,
    ensures
        r == spec_finish_decode(inst, off as int, end_pos, code_len as int),
        r matches Some((_, len)) ==> 1 <= len && len <= 15 && off + len <= code_len,
{
    let len = end_pos - off;
    if len > 15 {
        None
    } else {
        Some((inst, len))
    }
}

pub open spec fn spec_finish_decode_exec(
    inst: X86Inst,
    off: usize,
    end_pos: usize,
    code_len: usize,
) -> Option<(X86Inst, usize)> {
    spec_finish_decode(inst, off as int, end_pos, code_len as int)
}

#[verifier::opaque]
pub open spec fn spec_decode_0f_b0_ff(
    code: Seq<u8>,
    off: int,
    op2: u8,
    p2: usize,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> Option<(X86Inst, usize)> {
    let clen = code.len() as int;
    if op2 == 0xb0 {
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p3)) =>
                spec_finish_decode(X86Inst::Cmpxchg { width: Width::W8, has_rex, dst: rm, src_reg: reg_f }, off, p3, clen),
            None => None,
        }
    } else if op2 == 0xb1 {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p3)) =>
                spec_finish_decode(X86Inst::Cmpxchg { width: w, has_rex: true, dst: rm, src_reg: reg_f }, off, p3, clen),
            None => None,
        }
    } else if op2 == 0xb6 {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p3)) =>
                spec_finish_decode(X86Inst::Movzx { dst_width: w, src_width: Width::W8, src_has_rex: has_rex, dst_reg: reg_f, src: rm }, off, p3, clen),
            None => None,
        }
    } else if op2 == 0xb7 && !(has_66 && !rex_w) {
        let w = if rex_w { Width::W64 } else { Width::W32 };
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p3)) =>
                spec_finish_decode(X86Inst::Movzx { dst_width: w, src_width: Width::W16, src_has_rex: true, dst_reg: reg_f, src: rm }, off, p3, clen),
            None => None,
        }
    } else if op2 == 0xba {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, rm, p3)) => match spec_read_u8(code, p3 as int) {
                Some((imm8, p4)) => {
                    if ext_f == 4 || ext_f == 5 {
                        spec_finish_decode(X86Inst::BitTest { set_bit: ext_f == 5, width: w, base: rm, bit_off: Operand::Imm(imm8 as u64) }, off, p4, clen)
                    } else {
                        None
                    }
                }
                None => None,
            },
            None => None,
        }
    } else if op2 == 0xbe {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p3)) =>
                spec_finish_decode(X86Inst::Movsx { dst_width: w, src_width: Width::W8, src_has_rex: has_rex, dst_reg: reg_f, src: rm }, off, p3, clen),
            None => None,
        }
    } else if op2 == 0xbf && !(has_66 && !rex_w) {
        let w = if rex_w { Width::W64 } else { Width::W32 };
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p3)) =>
                spec_finish_decode(X86Inst::Movsx { dst_width: w, src_width: Width::W16, src_has_rex: true, dst_reg: reg_f, src: rm }, off, p3, clen),
            None => None,
        }
    } else if op2 == 0xc0 {
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p3)) =>
                spec_finish_decode(X86Inst::Xadd { width: Width::W8, has_rex, dst: rm, src_reg: reg_f }, off, p3, clen),
            None => None,
        }
    } else if op2 == 0xc1 {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p3)) =>
                spec_finish_decode(X86Inst::Xadd { width: w, has_rex: true, dst: rm, src_reg: reg_f }, off, p3, clen),
            None => None,
        }
    } else if op2 == 0xc7 {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, RegOrMem::Reg(dst_reg), p3)) => {
                if ext_f == 6 {
                    spec_finish_decode(X86Inst::Rdrand { width: w, dst_reg }, off, p3, clen)
                } else if ext_f == 7 {
                    spec_finish_decode(X86Inst::Rdseed { width: w, dst_reg }, off, p3, clen)
                } else {
                    None
                }
            }
            _ => None,
        }
    } else if 0xc8 <= op2 && op2 <= 0xcf && !(has_66 && !rex_w) {
        let reg = (((op2 - 0xc8) as u8) | (if rex_b { 8u8 } else { 0u8 })) as u8;
        let w = if rex_w { Width::W64 } else { Width::W32 };
        spec_finish_decode(X86Inst::Bswap { width: w, reg }, off, p2, clen)
    } else {
        None
    }
}

#[verifier::rlimit(45)]
fn decode_0f_b0_ff(
    code: &[u8],
    off: usize,
    op2: u8,
    p2: usize,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> (res: Option<(X86Inst, usize)>)
    requires
        off < p2,
        p2 <= code@.len(),
    ensures
        res == spec_decode_0f_b0_ff(code@, off as int, op2, p2, has_66, has_rex, rex_w, rex_r, rex_x, rex_b),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    reveal(spec_decode_0f_b0_ff);
    if op2 == 0xb0 {
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Cmpxchg { width: Width::W8, has_rex, dst: rm, src_reg: reg_f }, off, p3, code.len())
    } else if op2 == 0xb1 {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Cmpxchg { width: w, has_rex: true, dst: rm, src_reg: reg_f }, off, p3, code.len())
    } else if op2 == 0xb6 {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Movzx { dst_width: w, src_width: Width::W8, src_has_rex: has_rex, dst_reg: reg_f, src: rm }, off, p3, code.len())
    } else if op2 == 0xb7 && !(has_66 && !rex_w) {
        let w = if rex_w { Width::W64 } else { Width::W32 };
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Movzx { dst_width: w, src_width: Width::W16, src_has_rex: true, dst_reg: reg_f, src: rm }, off, p3, code.len())
    } else if op2 == 0xba {
        let w = op_width(rex_w, has_66);
        let (_reg_f, ext_f, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        let (imm8, p4) = match read_u8(code, p3) {
            Some(x) => x,
            None => return None,
        };
        if ext_f == 4 || ext_f == 5 {
            return finish_decode(X86Inst::BitTest { set_bit: ext_f == 5, width: w, base: rm, bit_off: Operand::Imm(imm8 as u64) }, off, p4, code.len());
        }
        None
    } else if op2 == 0xbe {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Movsx { dst_width: w, src_width: Width::W8, src_has_rex: has_rex, dst_reg: reg_f, src: rm }, off, p3, code.len())
    } else if op2 == 0xbf && !(has_66 && !rex_w) {
        let w = if rex_w { Width::W64 } else { Width::W32 };
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Movsx { dst_width: w, src_width: Width::W16, src_has_rex: true, dst_reg: reg_f, src: rm }, off, p3, code.len())
    } else if op2 == 0xc0 {
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Xadd { width: Width::W8, has_rex, dst: rm, src_reg: reg_f }, off, p3, code.len())
    } else if op2 == 0xc1 {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Xadd { width: w, has_rex: true, dst: rm, src_reg: reg_f }, off, p3, code.len())
    } else if op2 == 0xc7 {
        let w = op_width(rex_w, has_66);
        let (_reg_f, ext_f, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        if let RegOrMem::Reg(dst_reg) = rm {
            if ext_f == 6 {
                return finish_decode(X86Inst::Rdrand { width: w, dst_reg }, off, p3, code.len());
            } else if ext_f == 7 {
                return finish_decode(X86Inst::Rdseed { width: w, dst_reg }, off, p3, code.len());
            }
        }
        None
    } else if 0xc8 <= op2 && op2 <= 0xcf && !(has_66 && !rex_w) {
        let reg = (op2 - 0xc8) | (if rex_b { 8 } else { 0 });
        let w = if rex_w { Width::W64 } else { Width::W32 };
        finish_decode(X86Inst::Bswap { width: w, reg }, off, p2, code.len())
    } else {
        None
    }
}

#[verifier::opaque]
pub open spec fn spec_decode_0f_escape(
    code: Seq<u8>,
    off: int,
    p1: usize,
    rip: u64,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> Option<(X86Inst, usize)> {
    let clen = code.len() as int;
    match spec_read_u8(code, p1 as int) {
        None => None,
        Some((op2, p2)) => {
            if op2 == 0x0b && !has_66 && !has_rex {
                spec_finish_decode(X86Inst::Ud2, off, p2, clen)
            } else if op2 == 0x1f {
                match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
                    Some((_reg_f, ext_f, _rm, p3)) => {
                        if ext_f == 0 {
                            spec_finish_decode(X86Inst::Nop, off, p3, clen)
                        } else {
                            None
                        }
                    }
                    None => None,
                }
            } else if op2 == 0x31 && !has_66 {
                spec_finish_decode(X86Inst::Rdtsc, off, p2, clen)
            } else if 0x40 <= op2 && op2 <= 0x4f {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p3)) =>
                        spec_finish_decode(X86Inst::Cmovcc { cc: op2 & 0xf, width: w, dst_reg: reg_f, src: rm }, off, p3, clen),
                    None => None,
                }
            } else if 0x80 <= op2 && op2 <= 0x8f && !has_66 {
                match spec_read_u32_le(code, p2 as int) {
                    Some((rel32, p3)) => {
                        if (p3 as int) - off > 15 {
                            None
                        } else {
                            let ft = rip.wrapping_add(((p3 as int) - off) as u64);
                            let target = ft.wrapping_add(spec_sext_u32_to_u64(rel32));
                            spec_finish_decode(X86Inst::Jcc { cc: op2 & 0xf, target }, off, p3, clen)
                        }
                    }
                    None => None,
                }
            } else if 0x90 <= op2 && op2 <= 0x9f {
                match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
                    Some((_reg_f, _, rm, p3)) =>
                        spec_finish_decode(X86Inst::Setcc { cc: op2 & 0xf, has_rex, dst: rm }, off, p3, clen),
                    None => None,
                }
            } else if op2 == 0xa2 && !has_66 {
                spec_finish_decode(X86Inst::Cpuid, off, p2, clen)
            } else if op2 == 0xa3 || op2 == 0xab {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p3)) =>
                        spec_finish_decode(X86Inst::BitTest { set_bit: op2 == 0xab, width: w, base: rm, bit_off: Operand::Reg(reg_f) }, off, p3, clen),
                    None => None,
                }
            } else if op2 == 0xa4 || op2 == 0xac {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p3)) => match spec_read_u8(code, p3 as int) {
                        Some((imm8, p4)) =>
                            spec_finish_decode(X86Inst::DoubleShift { left: op2 == 0xa4, width: w, dst: rm, src_reg: reg_f, count: ShiftCount::Imm(imm8) }, off, p4, clen),
                        None => None,
                    },
                    None => None,
                }
            } else if op2 == 0xa5 || op2 == 0xad {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p3)) =>
                        spec_finish_decode(X86Inst::DoubleShift { left: op2 == 0xa5, width: w, dst: rm, src_reg: reg_f, count: ShiftCount::Cl }, off, p3, clen),
                    None => None,
                }
            } else if op2 == 0xae && !has_66 {
                match spec_read_u8(code, p2 as int) {
                    Some((op3, p3)) => {
                        if 0xe8 <= op3 && op3 <= 0xef {
                            spec_finish_decode(X86Inst::Lfence, off, p3, clen)
                        } else {
                            None
                        }
                    }
                    None => None,
                }
            } else if op2 == 0xaf {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p3)) =>
                        spec_finish_decode(X86Inst::Mul { signed: true, width: w, form: MulForm::TwoOp { dst_reg: reg_f, src: rm } }, off, p3, clen),
                    None => None,
                }
            } else if op2 == 0x38 && has_66 {
                match spec_read_u8(code, p2 as int) {
                    Some((0xf6, p3)) => {
                        let w = if rex_w { Width::W64 } else { Width::W32 };
                        match spec_decode_modrm(code, p3 as int, rex_r, rex_x, rex_b) {
                            Some((reg_f, _, rm, p4)) =>
                                spec_finish_decode(X86Inst::Adcx { width: w, dst_reg: reg_f, src: rm }, off, p4, clen),
                            None => None,
                        }
                    }
                    _ => None,
                }
            } else if op2 == 0xef && has_66 {
                match spec_decode_modrm(code, p2 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, RegOrMem::Reg(rm_reg), p3)) =>
                        spec_finish_decode(X86Inst::Simd(SimdInst::PxorSse { dst: reg_f, src: rm_reg }), off, p3, clen),
                    _ => None,
                }
            } else if op2 >= 0xb0 {
                spec_decode_0f_b0_ff(code, off, op2, p2, has_66, has_rex, rex_w, rex_r, rex_x, rex_b)
            } else {
                None
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn decode_0f_escape(
    code: &[u8],
    off: usize,
    p1: usize,
    rip: u64,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> (res: Option<(X86Inst, usize)>)
    requires
        off < p1,
        p1 <= code@.len(),
    ensures
        res == spec_decode_0f_escape(code@, off as int, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    reveal(spec_decode_0f_escape);
    let (op2, p2) = match read_u8(code, p1) {
        Some(x) => x,
        None => return None,
    };
    if op2 == 0x0b && !has_66 && !has_rex {
        finish_decode(X86Inst::Ud2, off, p2, code.len())
    } else if op2 == 0x1f {
        let (_reg_f, ext_f, _rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        if ext_f == 0 {
            return finish_decode(X86Inst::Nop, off, p3, code.len());
        }
        None
    } else if op2 == 0x31 && !has_66 {
        finish_decode(X86Inst::Rdtsc, off, p2, code.len())
    } else if 0x40 <= op2 && op2 <= 0x4f {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Cmovcc { cc: op2 & 0xf, width: w, dst_reg: reg_f, src: rm }, off, p3, code.len())
    } else if 0x80 <= op2 && op2 <= 0x8f && !has_66 {
        let (rel32, p3) = match read_u32_le(code, p2) {
            Some(x) => x,
            None => return None,
        };
        if p3 - off > 15 {
            return None;
        }
        let ft = rip.wrapping_add((p3 - off) as u64);
        let target = ft.wrapping_add(sext_u32_to_u64(rel32));
        finish_decode(X86Inst::Jcc { cc: op2 & 0xf, target }, off, p3, code.len())
    } else if 0x90 <= op2 && op2 <= 0x9f {
        let (_reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Setcc { cc: op2 & 0xf, has_rex, dst: rm }, off, p3, code.len())
    } else if op2 == 0xa2 && !has_66 {
        finish_decode(X86Inst::Cpuid, off, p2, code.len())
    } else if op2 == 0xa3 || op2 == 0xab {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::BitTest { set_bit: op2 == 0xab, width: w, base: rm, bit_off: Operand::Reg(reg_f) }, off, p3, code.len())
    } else if op2 == 0xa4 || op2 == 0xac {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        let (imm8, p4) = match read_u8(code, p3) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::DoubleShift { left: op2 == 0xa4, width: w, dst: rm, src_reg: reg_f, count: ShiftCount::Imm(imm8) }, off, p4, code.len())
    } else if op2 == 0xa5 || op2 == 0xad {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::DoubleShift { left: op2 == 0xa5, width: w, dst: rm, src_reg: reg_f, count: ShiftCount::Cl }, off, p3, code.len())
    } else if op2 == 0xae && !has_66 {
        let (op3, p3) = match read_u8(code, p2) {
            Some(x) => x,
            None => return None,
        };
        if 0xe8 <= op3 && op3 <= 0xef {
            return finish_decode(X86Inst::Lfence, off, p3, code.len());
        }
        None
    } else if op2 == 0xaf {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        finish_decode(X86Inst::Mul { signed: true, width: w, form: MulForm::TwoOp { dst_reg: reg_f, src: rm } }, off, p3, code.len())
    } else if op2 == 0x38 && has_66 {
        let (op3, p3) = match read_u8(code, p2) {
            Some(x) => x,
            None => return None,
        };
        if op3 == 0xf6 {
            let w = if rex_w { Width::W64 } else { Width::W32 };
            let (reg_f, _, rm, p4) = match decode_modrm(code, p3, rex_r, rex_x, rex_b) {
                Some(x) => x,
                None => return None,
            };
            finish_decode(X86Inst::Adcx { width: w, dst_reg: reg_f, src: rm }, off, p4, code.len())
        } else {
            None
        }
    } else if op2 == 0xef && has_66 {
        let (reg_f, _, rm, p3) = match decode_modrm(code, p2, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        match rm {
            RegOrMem::Reg(rm_reg) =>
                finish_decode(X86Inst::Simd(SimdInst::PxorSse { dst: reg_f, src: rm_reg }), off, p3, code.len()),
            RegOrMem::Mem(_) => None,
        }
    } else if op2 >= 0xb0 {
        decode_0f_b0_ff(code, off, op2, p2, has_66, has_rex, rex_w, rex_r, rex_x, rex_b)
    } else {
        None
    }
}

#[verifier::opaque]
pub open spec fn spec_decode_primary_high(
    code: Seq<u8>,
    off: int,
    op1: u8,
    p1: usize,
    rip: u64,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> Option<(X86Inst, usize)> {
    let clen = code.len() as int;
    if op1 == 0x86 {
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p2)) =>
                spec_finish_decode(X86Inst::Xchg { width: Width::W8, has_rex, reg: reg_f, rm }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0x87 {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p2)) =>
                spec_finish_decode(X86Inst::Xchg { width: w, has_rex: true, reg: reg_f, rm }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0x88 {
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p2)) =>
                spec_finish_decode(X86Inst::Mov { width: Width::W8, has_rex, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0x89 {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p2)) =>
                spec_finish_decode(X86Inst::Mov { width: w, has_rex: true, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0x8a {
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p2)) =>
                spec_finish_decode(X86Inst::Mov { width: Width::W8, has_rex, dst: RegOrMem::Reg(reg_f), src_op: spec_rm_to_operand(rm) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0x8b {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((reg_f, _, rm, p2)) =>
                spec_finish_decode(X86Inst::Mov { width: w, has_rex: true, dst: RegOrMem::Reg(reg_f), src_op: spec_rm_to_operand(rm) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0x8d {
        let w = spec_op_width(rex_w, has_66);
        if w == Width::W16 {
            None
        } else {
            match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                Some((reg_f, _, RegOrMem::Mem(addr), p2)) =>
                    spec_finish_decode(X86Inst::Lea { width: w, dst_reg: reg_f, addr }, off, p2, clen),
                _ => None,
            }
        }
    } else if op1 == 0x90 && !rex_b {
        spec_finish_decode(X86Inst::Nop, off, p1, clen)
    } else if 0x90 <= op1 && op1 <= 0x97 {
        let reg2 = (((op1 - 0x90) as u8) | (if rex_b { 8u8 } else { 0u8 })) as u8;
        spec_finish_decode(X86Inst::Xchg { width: spec_op_width(rex_w, has_66), has_rex: true, reg: 0, rm: RegOrMem::Reg(reg2) }, off, p1, clen)
    } else if op1 == 0x98 {
        spec_finish_decode(X86Inst::Cdqe { width: spec_op_width(rex_w, has_66) }, off, p1, clen)
    } else if op1 == 0x99 {
        spec_finish_decode(X86Inst::Cqo { width: spec_op_width(rex_w, has_66) }, off, p1, clen)
    } else if op1 == 0xa8 {
        match spec_read_u8(code, p1 as int) {
            Some((imm8, p2)) =>
                spec_finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: Width::W8, has_rex: false, dst: RegOrMem::Reg(0), src_op: Operand::Imm(imm8 as u64) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0xa9 {
        let w = spec_op_width(rex_w, has_66);
        match spec_read_imm_for_width(code, p1 as int, w) {
            Some((imm, p2)) =>
                spec_finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: w, has_rex: true, dst: RegOrMem::Reg(0), src_op: Operand::Imm(imm) }, off, p2, clen),
            None => None,
        }
    } else if 0xb0 <= op1 && op1 <= 0xb7 {
        let reg = (((op1 - 0xb0) as u8) | (if rex_b { 8u8 } else { 0u8 })) as u8;
        match spec_read_u8(code, p1 as int) {
            Some((imm8, p2)) =>
                spec_finish_decode(X86Inst::Mov { width: Width::W8, has_rex, dst: RegOrMem::Reg(reg), src_op: Operand::Imm(imm8 as u64) }, off, p2, clen),
            None => None,
        }
    } else if 0xb8 <= op1 && op1 <= 0xbf {
        let reg = (((op1 - 0xb8) as u8) | (if rex_b { 8u8 } else { 0u8 })) as u8;
        if rex_w {
            match spec_read_u64_le(code, p1 as int) {
                Some((imm64, p2)) =>
                    spec_finish_decode(X86Inst::Mov { width: Width::W64, has_rex: true, dst: RegOrMem::Reg(reg), src_op: Operand::Imm(imm64) }, off, p2, clen),
                None => None,
            }
        } else if has_66 {
            match spec_read_u16_le(code, p1 as int) {
                Some((imm16, p2)) =>
                    spec_finish_decode(X86Inst::Mov { width: Width::W16, has_rex: true, dst: RegOrMem::Reg(reg), src_op: Operand::Imm(imm16 as u64) }, off, p2, clen),
                None => None,
            }
        } else {
            match spec_read_u32_le(code, p1 as int) {
                Some((imm32, p2)) =>
                    spec_finish_decode(X86Inst::Mov { width: Width::W32, has_rex: true, dst: RegOrMem::Reg(reg), src_op: Operand::Imm(imm32 as u64) }, off, p2, clen),
                None => None,
            }
        }
    } else {
        spec_decode_primary_c0_ff(code, off, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b)
    }
}

#[verifier::rlimit(80)]
fn decode_primary_high(
    code: &[u8],
    off: usize,
    op1: u8,
    p1: usize,
    rip: u64,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> (res: Option<(X86Inst, usize)>)
    requires
        off < p1,
        p1 <= code@.len(),
        op1 >= 0x86,
    ensures
        res == spec_decode_primary_high(code@, off as int, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    reveal(spec_decode_primary_high);
    let clen = code.len();
    if op1 == 0x86 {
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Xchg { width: Width::W8, has_rex, reg: reg_f, rm }, off, p2, clen);
    }
    if op1 == 0x87 {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Xchg { width: w, has_rex: true, reg: reg_f, rm }, off, p2, clen);
    }
    if op1 == 0x88 {
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Mov { width: Width::W8, has_rex, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen);
    }
    if op1 == 0x89 {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Mov { width: w, has_rex: true, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen);
    }
    if op1 == 0x8a {
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Mov { width: Width::W8, has_rex, dst: RegOrMem::Reg(reg_f), src_op: rm_to_operand(rm) }, off, p2, clen);
    }
    if op1 == 0x8b {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Mov { width: w, has_rex: true, dst: RegOrMem::Reg(reg_f), src_op: rm_to_operand(rm) }, off, p2, clen);
    }
    if op1 == 0x8d {
        let w = op_width(rex_w, has_66);
        if matches!(w, Width::W16) {
            return None;
        }
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return match rm {
            RegOrMem::Mem(addr) => finish_decode(X86Inst::Lea { width: w, dst_reg: reg_f, addr }, off, p2, clen),
            RegOrMem::Reg(_) => None,
        };
    }
    if op1 == 0x90 && !rex_b {
        return finish_decode(X86Inst::Nop, off, p1, clen);
    }
    if 0x90 <= op1 && op1 <= 0x97 {
        let reg2 = (op1 - 0x90) | (if rex_b { 8 } else { 0 });
        return finish_decode(X86Inst::Xchg { width: op_width(rex_w, has_66), has_rex: true, reg: 0, rm: RegOrMem::Reg(reg2) }, off, p1, clen);
    }
    if op1 == 0x98 {
        return finish_decode(X86Inst::Cdqe { width: op_width(rex_w, has_66) }, off, p1, clen);
    }
    if op1 == 0x99 {
        return finish_decode(X86Inst::Cqo { width: op_width(rex_w, has_66) }, off, p1, clen);
    }
    if op1 == 0xa8 {
        let (imm8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: Width::W8, has_rex: false, dst: RegOrMem::Reg(0), src_op: Operand::Imm(imm8 as u64) }, off, p2, clen);
    }
    if op1 == 0xa9 {
        let w = op_width(rex_w, has_66);
        let (imm, p2) = match read_imm_for_width(code, p1, w) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: w, has_rex: true, dst: RegOrMem::Reg(0), src_op: Operand::Imm(imm) }, off, p2, clen);
    }
    if 0xb0 <= op1 && op1 <= 0xb7 {
        let reg = (op1 - 0xb0) | (if rex_b { 8 } else { 0 });
        let (imm8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Mov { width: Width::W8, has_rex, dst: RegOrMem::Reg(reg), src_op: Operand::Imm(imm8 as u64) }, off, p2, clen);
    }
    if 0xb8 <= op1 && op1 <= 0xbf {
        let reg = (op1 - 0xb8) | (if rex_b { 8 } else { 0 });
        if rex_w {
            let (imm64, p2) = match read_u64_le(code, p1) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::Mov { width: Width::W64, has_rex: true, dst: RegOrMem::Reg(reg), src_op: Operand::Imm(imm64) }, off, p2, clen);
        } else if has_66 {
            let (imm16, p2) = match read_u16_le(code, p1) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::Mov { width: Width::W16, has_rex: true, dst: RegOrMem::Reg(reg), src_op: Operand::Imm(imm16 as u64) }, off, p2, clen);
        } else {
            let (imm32, p2) = match read_u32_le(code, p1) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::Mov { width: Width::W32, has_rex: true, dst: RegOrMem::Reg(reg), src_op: Operand::Imm(imm32 as u64) }, off, p2, clen);
        }
    }
    decode_primary_c0_ff(code, off, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b)
}

pub open spec fn spec_port_io_width(rex_w: bool, has_66: bool) -> Width {
    if has_66 && !rex_w {
        Width::W16
    } else {
        Width::W32
    }
}

fn port_io_width(rex_w: bool, has_66: bool) -> (w: Width)
    ensures
        w == spec_port_io_width(rex_w, has_66),
{
    if has_66 && !rex_w {
        Width::W16
    } else {
        Width::W32
    }
}

#[verifier::opaque]
pub open spec fn spec_decode_primary_e0_ff(
    code: Seq<u8>,
    off: int,
    op1: u8,
    p1: usize,
    rip: u64,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> Option<(X86Inst, usize)> {
    let clen = code.len() as int;
    if op1 == 0xe4 {
        match spec_read_u8(code, p1 as int) {
            Some((imm8, p2)) => spec_finish_decode(X86Inst::PortIn { width: Width::W8, port: PortOperand::Imm(imm8) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0xe5 && !(has_66 && rex_w) {
        match spec_read_u8(code, p1 as int) {
            Some((imm8, p2)) => spec_finish_decode(X86Inst::PortIn { width: spec_port_io_width(rex_w, has_66), port: PortOperand::Imm(imm8) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0xe6 {
        match spec_read_u8(code, p1 as int) {
            Some((imm8, p2)) => spec_finish_decode(X86Inst::PortOut { width: Width::W8, port: PortOperand::Imm(imm8) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0xe7 && !(has_66 && rex_w) {
        match spec_read_u8(code, p1 as int) {
            Some((imm8, p2)) => spec_finish_decode(X86Inst::PortOut { width: spec_port_io_width(rex_w, has_66), port: PortOperand::Imm(imm8) }, off, p2, clen),
            None => None,
        }
    } else if op1 == 0xe8 && !has_66 {
        match spec_read_u32_le(code, p1 as int) {
            Some((rel32, p2)) => {
                if (p2 as int) - off > 15 {
                    None
                } else {
                    let ft = rip.wrapping_add(((p2 as int) - off) as u64);
                    let target = ft.wrapping_add(spec_sext_u32_to_u64(rel32));
                    spec_finish_decode(X86Inst::Call { target }, off, p2, clen)
                }
            }
            None => None,
        }
    } else if op1 == 0xe9 && !has_66 {
        match spec_read_u32_le(code, p1 as int) {
            Some((rel32, p2)) => {
                if (p2 as int) - off > 15 {
                    None
                } else {
                    let ft = rip.wrapping_add(((p2 as int) - off) as u64);
                    let target = ft.wrapping_add(spec_sext_u32_to_u64(rel32));
                    spec_finish_decode(X86Inst::Jmp { target }, off, p2, clen)
                }
            }
            None => None,
        }
    } else if op1 == 0xeb && !has_66 {
        match spec_read_u8(code, p1 as int) {
            Some((rel8, p2)) => {
                if (p2 as int) - off > 15 {
                    None
                } else {
                    let ft = rip.wrapping_add(((p2 as int) - off) as u64);
                    let target = ft.wrapping_add(spec_sext_u8_to_u64(rel8));
                    spec_finish_decode(X86Inst::Jmp { target }, off, p2, clen)
                }
            }
            None => None,
        }
    } else if op1 == 0xec {
        spec_finish_decode(X86Inst::PortIn { width: Width::W8, port: PortOperand::Dx }, off, p1, clen)
    } else if op1 == 0xed && !(has_66 && rex_w) {
        spec_finish_decode(X86Inst::PortIn { width: spec_port_io_width(rex_w, has_66), port: PortOperand::Dx }, off, p1, clen)
    } else if op1 == 0xee {
        spec_finish_decode(X86Inst::PortOut { width: Width::W8, port: PortOperand::Dx }, off, p1, clen)
    } else if op1 == 0xef && !(has_66 && rex_w) {
        spec_finish_decode(X86Inst::PortOut { width: spec_port_io_width(rex_w, has_66), port: PortOperand::Dx }, off, p1, clen)
    } else if op1 == 0xf6 || op1 == 0xf7 {
        let w = if op1 == 0xf6 { Width::W8 } else { spec_op_width(rex_w, has_66) };
        let hr = if op1 == 0xf6 { has_rex } else { true };
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, rm, p2)) => {
                if ext_f == 0 || ext_f == 1 {
                    match spec_read_imm_for_width(code, p2 as int, w) {
                        Some((imm, p3)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: w, has_rex: hr, dst: rm, src_op: Operand::Imm(imm) }, off, p3, clen),
                        None => None,
                    }
                } else if ext_f == 2 {
                    spec_finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Not, width: w, has_rex: hr, dst: rm }, off, p2, clen)
                } else if ext_f == 3 {
                    spec_finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Neg, width: w, has_rex: hr, dst: rm }, off, p2, clen)
                } else if op1 == 0xf6 && !has_rex && matches!(rm, RegOrMem::Reg(r) if 4u8 <= r && r < 8u8) {
                    None
                } else if ext_f == 4 {
                    spec_finish_decode(X86Inst::Mul { signed: false, width: w, form: MulForm::OneOp { src: rm } }, off, p2, clen)
                } else if ext_f == 5 {
                    spec_finish_decode(X86Inst::Mul { signed: true, width: w, form: MulForm::OneOp { src: rm } }, off, p2, clen)
                } else if ext_f == 6 {
                    spec_finish_decode(X86Inst::Div { signed: false, width: w, src: rm }, off, p2, clen)
                } else {
                    spec_finish_decode(X86Inst::Div { signed: true, width: w, src: rm }, off, p2, clen)
                }
            }
            None => None,
        }
    } else if op1 == 0xf4 && !has_66 {
        spec_finish_decode(X86Inst::Hlt, off, p1, clen)
    } else if op1 == 0xfa && !has_66 {
        spec_finish_decode(X86Inst::Cli, off, p1, clen)
    } else if op1 == 0xfb && !has_66 {
        spec_finish_decode(X86Inst::Sti, off, p1, clen)
    } else if op1 == 0xfc {
        spec_finish_decode(X86Inst::Cld, off, p1, clen)
    } else if op1 == 0xfd {
        spec_finish_decode(X86Inst::Std, off, p1, clen)
    } else if op1 == 0xfe {
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, rm, p2)) => {
                if ext_f == 0 {
                    spec_finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Inc, width: Width::W8, has_rex, dst: rm }, off, p2, clen)
                } else if ext_f == 1 {
                    spec_finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Dec, width: Width::W8, has_rex, dst: rm }, off, p2, clen)
                } else {
                    None
                }
            }
            None => None,
        }
    } else if op1 == 0xff {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, rm, p2)) => {
                if ext_f == 0 {
                    spec_finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Inc, width: w, has_rex: true, dst: rm }, off, p2, clen)
                } else if ext_f == 1 {
                    spec_finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Dec, width: w, has_rex: true, dst: rm }, off, p2, clen)
                } else if ext_f == 6 && !has_66 {
                    spec_finish_decode(X86Inst::Push { src_op: spec_rm_to_operand(rm) }, off, p2, clen)
                } else {
                    None
                }
            }
            None => None,
        }
    } else {
        None
    }
}

#[verifier::opaque]
pub open spec fn spec_decode_primary_c0_ff(
    code: Seq<u8>,
    off: int,
    op1: u8,
    p1: usize,
    rip: u64,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> Option<(X86Inst, usize)> {
    let clen = code.len() as int;
    if op1 >= 0xe0 {
        spec_decode_primary_e0_ff(code, off, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b)
    } else if op1 == 0xc0 || op1 == 0xc1 {
        let w = if op1 == 0xc0 { Width::W8 } else { spec_op_width(rex_w, has_66) };
        let hr = if op1 == 0xc0 { has_rex } else { true };
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, rm, p2)) => match spec_read_u8(code, p2 as int) {
                Some((imm8, p3)) => match spec_shift_op_from_ext(ext_f) {
                    Some(sh_op) => spec_finish_decode(X86Inst::Shift { sh_op, width: w, has_rex: hr, dst: rm, count: ShiftCount::Imm(imm8) }, off, p3, clen),
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    } else if op1 == 0xc3 && !has_66 {
        spec_finish_decode(X86Inst::Ret, off, p1, clen)
    } else if op1 == 0xc6 {
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, rm, p2)) => {
                if ext_f != 0 {
                    None
                } else {
                    match spec_read_u8(code, p2 as int) {
                        Some((imm8, p3)) =>
                            spec_finish_decode(X86Inst::Mov { width: Width::W8, has_rex, dst: rm, src_op: Operand::Imm(imm8 as u64) }, off, p3, clen),
                        None => None,
                    }
                }
            }
            None => None,
        }
    } else if op1 == 0xc7 {
        let w = spec_op_width(rex_w, has_66);
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, rm, p2)) => {
                if ext_f != 0 {
                    None
                } else {
                    match spec_read_imm_for_width(code, p2 as int, w) {
                        Some((imm, p3)) =>
                            spec_finish_decode(X86Inst::Mov { width: w, has_rex: true, dst: rm, src_op: Operand::Imm(imm) }, off, p3, clen),
                        None => None,
                    }
                }
            }
            None => None,
        }
    } else if op1 == 0xc9 && !has_66 {
        spec_finish_decode(X86Inst::Leave, off, p1, clen)
    } else if op1 == 0xcf && rex_w && !has_66 {
        spec_finish_decode(X86Inst::Iretq, off, p1, clen)
    } else if op1 == 0xd0 || op1 == 0xd1 || op1 == 0xd2 || op1 == 0xd3 {
        let is_byte = op1 == 0xd0 || op1 == 0xd2;
        let w = if is_byte { Width::W8 } else { spec_op_width(rex_w, has_66) };
        let hr = if is_byte { has_rex } else { true };
        let count = if op1 == 0xd0 || op1 == 0xd1 { ShiftCount::Imm(1) } else { ShiftCount::Cl };
        match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
            Some((_reg_f, ext_f, rm, p2)) => match spec_shift_op_from_ext(ext_f) {
                Some(sh_op) => spec_finish_decode(X86Inst::Shift { sh_op, width: w, has_rex: hr, dst: rm, count }, off, p2, clen),
                None => None,
            },
            None => None,
        }
    } else {
        None
    }
}

#[verifier::rlimit(35)]
fn decode_primary_e0_ff(
    code: &[u8],
    off: usize,
    op1: u8,
    p1: usize,
    rip: u64,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> (res: Option<(X86Inst, usize)>)
    requires
        off < p1,
        p1 <= code@.len(),
    ensures
        res == spec_decode_primary_e0_ff(code@, off as int, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    reveal(spec_decode_primary_e0_ff);
    let clen = code.len();
    if op1 == 0xe4 {
        let (imm8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::PortIn { width: Width::W8, port: PortOperand::Imm(imm8) }, off, p2, clen);
    }
    if op1 == 0xe5 && !(has_66 && rex_w) {
        let (imm8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::PortIn { width: port_io_width(rex_w, has_66), port: PortOperand::Imm(imm8) }, off, p2, clen);
    }
    if op1 == 0xe6 {
        let (imm8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::PortOut { width: Width::W8, port: PortOperand::Imm(imm8) }, off, p2, clen);
    }
    if op1 == 0xe7 && !(has_66 && rex_w) {
        let (imm8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::PortOut { width: port_io_width(rex_w, has_66), port: PortOperand::Imm(imm8) }, off, p2, clen);
    }
    if op1 == 0xe8 && !has_66 {
        let (rel32, p2) = match read_u32_le(code, p1) {
            Some(x) => x,
            None => return None,
        };
        if p2 - off > 15 {
            return None;
        }
        let ft = rip.wrapping_add((p2 - off) as u64);
        let target = ft.wrapping_add(sext_u32_to_u64(rel32));
        return finish_decode(X86Inst::Call { target }, off, p2, clen);
    }
    if op1 == 0xe9 && !has_66 {
        let (rel32, p2) = match read_u32_le(code, p1) {
            Some(x) => x,
            None => return None,
        };
        if p2 - off > 15 {
            return None;
        }
        let ft = rip.wrapping_add((p2 - off) as u64);
        let target = ft.wrapping_add(sext_u32_to_u64(rel32));
        return finish_decode(X86Inst::Jmp { target }, off, p2, clen);
    }
    if op1 == 0xeb && !has_66 {
        let (rel8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        if p2 - off > 15 {
            return None;
        }
        let ft = rip.wrapping_add((p2 - off) as u64);
        let target = ft.wrapping_add(sext_u8_to_u64(rel8));
        return finish_decode(X86Inst::Jmp { target }, off, p2, clen);
    }
    if op1 == 0xec {
        return finish_decode(X86Inst::PortIn { width: Width::W8, port: PortOperand::Dx }, off, p1, clen);
    }
    if op1 == 0xed && !(has_66 && rex_w) {
        return finish_decode(X86Inst::PortIn { width: port_io_width(rex_w, has_66), port: PortOperand::Dx }, off, p1, clen);
    }
    if op1 == 0xee {
        return finish_decode(X86Inst::PortOut { width: Width::W8, port: PortOperand::Dx }, off, p1, clen);
    }
    if op1 == 0xef && !(has_66 && rex_w) {
        return finish_decode(X86Inst::PortOut { width: port_io_width(rex_w, has_66), port: PortOperand::Dx }, off, p1, clen);
    }
    if op1 == 0xf6 || op1 == 0xf7 {
        let w = if op1 == 0xf6 { Width::W8 } else { op_width(rex_w, has_66) };
        let hr = if op1 == 0xf6 { has_rex } else { true };
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        if ext_f == 0 || ext_f == 1 {
            let (imm, p3) = match read_imm_for_width(code, p2, w) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: w, has_rex: hr, dst: rm, src_op: Operand::Imm(imm) }, off, p3, clen);
        } else if ext_f == 2 {
            return finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Not, width: w, has_rex: hr, dst: rm }, off, p2, clen);
        } else if ext_f == 3 {
            return finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Neg, width: w, has_rex: hr, dst: rm }, off, p2, clen);
        } else if op1 == 0xf6 && !has_rex && matches!(rm, RegOrMem::Reg(r) if 4u8 <= r && r < 8u8) {
            return None;
        } else if ext_f == 4 {
            return finish_decode(X86Inst::Mul { signed: false, width: w, form: MulForm::OneOp { src: rm } }, off, p2, clen);
        } else if ext_f == 5 {
            return finish_decode(X86Inst::Mul { signed: true, width: w, form: MulForm::OneOp { src: rm } }, off, p2, clen);
        } else if ext_f == 6 {
            return finish_decode(X86Inst::Div { signed: false, width: w, src: rm }, off, p2, clen);
        } else {
            return finish_decode(X86Inst::Div { signed: true, width: w, src: rm }, off, p2, clen);
        }
    }
    if op1 == 0xf4 && !has_66 {
        return finish_decode(X86Inst::Hlt, off, p1, clen);
    }
    if op1 == 0xfa && !has_66 {
        return finish_decode(X86Inst::Cli, off, p1, clen);
    }
    if op1 == 0xfb && !has_66 {
        return finish_decode(X86Inst::Sti, off, p1, clen);
    }
    if op1 == 0xfc {
        return finish_decode(X86Inst::Cld, off, p1, clen);
    }
    if op1 == 0xfd {
        return finish_decode(X86Inst::Std, off, p1, clen);
    }
    if op1 == 0xfe {
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        if ext_f == 0 {
            return finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Inc, width: Width::W8, has_rex, dst: rm }, off, p2, clen);
        } else if ext_f == 1 {
            return finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Dec, width: Width::W8, has_rex, dst: rm }, off, p2, clen);
        } else {
            return None;
        }
    }
    if op1 == 0xff {
        let w = op_width(rex_w, has_66);
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        if ext_f == 0 {
            return finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Inc, width: w, has_rex: true, dst: rm }, off, p2, clen);
        } else if ext_f == 1 {
            return finish_decode(X86Inst::AluUnary { un_op: UnaryOp::Dec, width: w, has_rex: true, dst: rm }, off, p2, clen);
        } else if ext_f == 6 && !has_66 {
            return finish_decode(X86Inst::Push { src_op: rm_to_operand(rm) }, off, p2, clen);
        } else {
            return None;
        }
    }
    None
}

fn decode_primary_c0_ff(
    code: &[u8],
    off: usize,
    op1: u8,
    p1: usize,
    rip: u64,
    has_66: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
) -> (res: Option<(X86Inst, usize)>)
    requires
        off < p1,
        p1 <= code@.len(),
    ensures
        res == spec_decode_primary_c0_ff(code@, off as int, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    reveal(spec_decode_primary_c0_ff);
    if op1 >= 0xe0 {
        return decode_primary_e0_ff(code, off, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b);
    }
    let clen = code.len();
    if op1 == 0xc0 || op1 == 0xc1 {
        let w = if op1 == 0xc0 { Width::W8 } else { op_width(rex_w, has_66) };
        let hr = if op1 == 0xc0 { has_rex } else { true };
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        let (imm8, p3) = match read_u8(code, p2) {
            Some(x) => x,
            None => return None,
        };
        return match shift_op_from_ext(ext_f) {
            Some(sh_op) => finish_decode(X86Inst::Shift { sh_op, width: w, has_rex: hr, dst: rm, count: ShiftCount::Imm(imm8) }, off, p3, clen),
            None => None,
        };
    }
    if op1 == 0xc3 && !has_66 {
        return finish_decode(X86Inst::Ret, off, p1, clen);
    }
    if op1 == 0xc6 {
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        if ext_f != 0 {
            return None;
        }
        let (imm8, p3) = match read_u8(code, p2) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Mov { width: Width::W8, has_rex, dst: rm, src_op: Operand::Imm(imm8 as u64) }, off, p3, clen);
    }
    if op1 == 0xc7 {
        let w = op_width(rex_w, has_66);
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        if ext_f != 0 {
            return None;
        }
        let (imm, p3) = match read_imm_for_width(code, p2, w) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Mov { width: w, has_rex: true, dst: rm, src_op: Operand::Imm(imm) }, off, p3, clen);
    }
    if op1 == 0xc9 && !has_66 {
        return finish_decode(X86Inst::Leave, off, p1, clen);
    }
    if op1 == 0xcf && rex_w && !has_66 {
        return finish_decode(X86Inst::Iretq, off, p1, clen);
    }
    if op1 == 0xd0 || op1 == 0xd1 || op1 == 0xd2 || op1 == 0xd3 {
        let is_byte = op1 == 0xd0 || op1 == 0xd2;
        let w = if is_byte { Width::W8 } else { op_width(rex_w, has_66) };
        let hr = if is_byte { has_rex } else { true };
        let count = if op1 == 0xd0 || op1 == 0xd1 { ShiftCount::Imm(1) } else { ShiftCount::Cl };
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return match shift_op_from_ext(ext_f) {
            Some(sh_op) => finish_decode(X86Inst::Shift { sh_op, width: w, has_rex: hr, dst: rm, count }, off, p2, clen),
            None => None,
        };
    }
    None
}

pub open spec fn spec_inst_allows_lock_prefix(inst: X86Inst) -> bool {
    match inst {
        X86Inst::AluBin { bin_op, dst: RegOrMem::Mem(_), .. } =>
            !matches!(bin_op, AluOp::Cmp | AluOp::Test),
        X86Inst::AluUnary { dst: RegOrMem::Mem(_), .. } => true,
        X86Inst::BitTest { set_bit: true, base: RegOrMem::Mem(_), .. } => true,
        X86Inst::Xchg { rm: RegOrMem::Mem(_), .. } => true,
        X86Inst::Xadd { dst: RegOrMem::Mem(_), .. } => true,
        X86Inst::Cmpxchg { dst: RegOrMem::Mem(_), .. } => true,
        _ => false,
    }
}

fn inst_allows_lock_prefix(inst: X86Inst) -> (ok: bool)
    ensures
        ok == spec_inst_allows_lock_prefix(inst),
{
    match inst {
        X86Inst::AluBin { bin_op, dst: RegOrMem::Mem(_), .. } =>
            !matches!(bin_op, AluOp::Cmp | AluOp::Test),
        X86Inst::AluUnary { dst: RegOrMem::Mem(_), .. } => true,
        X86Inst::BitTest { set_bit: true, base: RegOrMem::Mem(_), .. } => true,
        X86Inst::Xchg { rm: RegOrMem::Mem(_), .. } => true,
        X86Inst::Xadd { dst: RegOrMem::Mem(_), .. } => true,
        X86Inst::Cmpxchg { dst: RegOrMem::Mem(_), .. } => true,
        _ => false,
    }
}

pub open spec fn spec_scan_prefixes(
    code: Seq<u8>,
    pos: int,
    rem: nat,
    has_66: bool,
    has_f2: bool,
    has_f3: bool,
    has_lock: bool,
) -> (int, bool, bool, bool, bool)
    decreases rem,
{
    if rem == 0 || pos < 0 || pos >= code.len() {
        (pos, has_66, has_f2, has_f3, has_lock)
    } else {
        let b = code[pos];
        if b == 0x66 {
            spec_scan_prefixes(code, pos + 1, (rem - 1) as nat, true, has_f2, has_f3, has_lock)
        } else if b == 0xf0 {
            spec_scan_prefixes(code, pos + 1, (rem - 1) as nat, has_66, has_f2, has_f3, true)
        } else if b == 0xf2 {
            spec_scan_prefixes(code, pos + 1, (rem - 1) as nat, has_66, true, has_f3, has_lock)
        } else if b == 0xf3 {
            spec_scan_prefixes(code, pos + 1, (rem - 1) as nat, has_66, has_f2, true, has_lock)
        } else if b == 0x2e || b == 0x3e {
            spec_scan_prefixes(code, pos + 1, (rem - 1) as nat, has_66, has_f2, has_f3, has_lock)
        } else {
            (pos, has_66, has_f2, has_f3, has_lock)
        }
    }
}

pub open spec fn spec_dummy_mem() -> MemAddr {
    MemAddr { base: None, index: None, disp: 0i64, rip_rel: false }
}

fn dummy_mem() -> (m: MemAddr)
    ensures m == spec_dummy_mem(),
{
    MemAddr { base: None, index: None, disp: 0i64, rip_rel: false }
}

pub open spec fn spec_vex_bin_op_map1_66(op: u8) -> Option<SimdAluOp> {
    if op == 0x60 { Some(SimdAluOp::Vpunpcklbw) }
    else if op == 0x61 { Some(SimdAluOp::Vpunpcklwd) }
    else if op == 0x62 { Some(SimdAluOp::Vpunpckldq) }
    else if op == 0x65 { Some(SimdAluOp::Vpcmpgtw) }
    else if op == 0x68 { Some(SimdAluOp::Vpunpckhbw) }
    else if op == 0x69 { Some(SimdAluOp::Vpunpckhwd) }
    else if op == 0x6a { Some(SimdAluOp::Vpunpckhdq) }
    else if op == 0x6c { Some(SimdAluOp::Vpunpcklqdq) }
    else if op == 0x6d { Some(SimdAluOp::Vpunpckhqdq) }
    else if op == 0x74 { Some(SimdAluOp::Vpcmpeqb) }
    else if op == 0x75 { Some(SimdAluOp::Vpcmpeqw) }
    else if op == 0x76 { Some(SimdAluOp::Vpcmpeqd) }
    else if op == 0xd4 { Some(SimdAluOp::Vpaddq) }
    else if op == 0xd5 { Some(SimdAluOp::Vpmullw) }
    else if op == 0xdb { Some(SimdAluOp::Vpand) }
    else if op == 0xdf { Some(SimdAluOp::Vpandn) }
    else if op == 0xe4 { Some(SimdAluOp::Vpmulhuw) }
    else if op == 0xe5 { Some(SimdAluOp::Vpmulhw) }
    else if op == 0xeb { Some(SimdAluOp::Vpor) }
    else if op == 0xef { Some(SimdAluOp::Vpxor) }
    else if op == 0xf4 { Some(SimdAluOp::Vpmuludq) }
    else if op == 0xf8 { Some(SimdAluOp::Vpsubb) }
    else if op == 0xf9 { Some(SimdAluOp::Vpsubw) }
    else if op == 0xfa { Some(SimdAluOp::Vpsubd) }
    else if op == 0xfb { Some(SimdAluOp::Vpsubq) }
    else if op == 0xfc { Some(SimdAluOp::Vpaddb) }
    else if op == 0xfd { Some(SimdAluOp::Vpaddw) }
    else if op == 0xfe { Some(SimdAluOp::Vpaddd) }
    else { None }
}

fn vex_bin_op_map1_66(op: u8) -> (res: Option<SimdAluOp>)
    ensures res == spec_vex_bin_op_map1_66(op),
{
    if op == 0x60 { Some(SimdAluOp::Vpunpcklbw) }
    else if op == 0x61 { Some(SimdAluOp::Vpunpcklwd) }
    else if op == 0x62 { Some(SimdAluOp::Vpunpckldq) }
    else if op == 0x65 { Some(SimdAluOp::Vpcmpgtw) }
    else if op == 0x68 { Some(SimdAluOp::Vpunpckhbw) }
    else if op == 0x69 { Some(SimdAluOp::Vpunpckhwd) }
    else if op == 0x6a { Some(SimdAluOp::Vpunpckhdq) }
    else if op == 0x6c { Some(SimdAluOp::Vpunpcklqdq) }
    else if op == 0x6d { Some(SimdAluOp::Vpunpckhqdq) }
    else if op == 0x74 { Some(SimdAluOp::Vpcmpeqb) }
    else if op == 0x75 { Some(SimdAluOp::Vpcmpeqw) }
    else if op == 0x76 { Some(SimdAluOp::Vpcmpeqd) }
    else if op == 0xd4 { Some(SimdAluOp::Vpaddq) }
    else if op == 0xd5 { Some(SimdAluOp::Vpmullw) }
    else if op == 0xdb { Some(SimdAluOp::Vpand) }
    else if op == 0xdf { Some(SimdAluOp::Vpandn) }
    else if op == 0xe4 { Some(SimdAluOp::Vpmulhuw) }
    else if op == 0xe5 { Some(SimdAluOp::Vpmulhw) }
    else if op == 0xeb { Some(SimdAluOp::Vpor) }
    else if op == 0xef { Some(SimdAluOp::Vpxor) }
    else if op == 0xf4 { Some(SimdAluOp::Vpmuludq) }
    else if op == 0xf8 { Some(SimdAluOp::Vpsubb) }
    else if op == 0xf9 { Some(SimdAluOp::Vpsubw) }
    else if op == 0xfa { Some(SimdAluOp::Vpsubd) }
    else if op == 0xfb { Some(SimdAluOp::Vpsubq) }
    else if op == 0xfc { Some(SimdAluOp::Vpaddb) }
    else if op == 0xfd { Some(SimdAluOp::Vpaddw) }
    else if op == 0xfe { Some(SimdAluOp::Vpaddd) }
    else { None }
}

pub open spec fn spec_vex_shift_op(op: u8, ext_f: u8) -> Option<SimdShiftImmOp> {
    if op == 0x71 {
        if ext_f == 2 { Some(SimdShiftImmOp::Vpsrlw) }
        else if ext_f == 4 { Some(SimdShiftImmOp::Vpsraw) }
        else if ext_f == 6 { Some(SimdShiftImmOp::Vpsllw) }
        else { None }
    } else if op == 0x72 {
        if ext_f == 2 { Some(SimdShiftImmOp::Vpsrld) }
        else if ext_f == 4 { Some(SimdShiftImmOp::Vpsrad) }
        else if ext_f == 6 { Some(SimdShiftImmOp::Vpslld) }
        else { None }
    } else if op == 0x73 {
        if ext_f == 2 { Some(SimdShiftImmOp::Vpsrlq) }
        else if ext_f == 3 { Some(SimdShiftImmOp::Vpsrldq) }
        else if ext_f == 6 { Some(SimdShiftImmOp::Vpsllq) }
        else if ext_f == 7 { Some(SimdShiftImmOp::Vpslldq) }
        else { None }
    } else {
        None
    }
}

fn vex_shift_op(op: u8, ext_f: u8) -> (res: Option<SimdShiftImmOp>)
    ensures res == spec_vex_shift_op(op, ext_f),
{
    if op == 0x71 {
        if ext_f == 2 { Some(SimdShiftImmOp::Vpsrlw) }
        else if ext_f == 4 { Some(SimdShiftImmOp::Vpsraw) }
        else if ext_f == 6 { Some(SimdShiftImmOp::Vpsllw) }
        else { None }
    } else if op == 0x72 {
        if ext_f == 2 { Some(SimdShiftImmOp::Vpsrld) }
        else if ext_f == 4 { Some(SimdShiftImmOp::Vpsrad) }
        else if ext_f == 6 { Some(SimdShiftImmOp::Vpslld) }
        else { None }
    } else if op == 0x73 {
        if ext_f == 2 { Some(SimdShiftImmOp::Vpsrlq) }
        else if ext_f == 3 { Some(SimdShiftImmOp::Vpsrldq) }
        else if ext_f == 6 { Some(SimdShiftImmOp::Vpsllq) }
        else if ext_f == 7 { Some(SimdShiftImmOp::Vpslldq) }
        else { None }
    } else {
        None
    }
}

pub open spec fn spec_decode_vex_payload(
    code: Seq<u8>,
    off: int,
    p_op: usize,
    clen: int,
    map: u8,
    pp: u8,
    vex_w: bool,
    vex_r: bool,
    vex_x: bool,
    vex_b: bool,
    vvvv: u8,
    is_256: bool,
) -> Option<(X86Inst, usize)> {
    match spec_read_u8(code, p_op as int) {
        None => None,
        Some((op, p1)) => {
            if map == 1u8 {
                if pp == 0u8 && op == 0x77u8 && vvvv == 0u8 {
                    let si = if is_256 { SimdInst::Vzeroall } else { SimdInst::Vzeroupper };
                    spec_finish_decode(X86Inst::Simd(si), off, p1, clen)
                } else if pp == 1u8 {
                    if let Some(alu_op) = spec_vex_bin_op_map1_66(op) {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => {
                                let (is_m, sr, sm) = match rm {
                                    RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                    RegOrMem::Mem(m) => (true, 0u8, m),
                                };
                                spec_finish_decode(
                                    X86Inst::Simd(SimdInst::SimdBin {
                                        op: alu_op, is_256, dst: reg_f, src1: vvvv,
                                        src2_is_mem: is_m, src2_reg: sr, src2_mem: sm,
                                    }),
                                    off, p2, clen,
                                )
                            }
                            None => None,
                        }
                    } else if op == 0x6fu8 && vvvv == 0u8 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => match rm {
                                RegOrMem::Reg(r) => spec_finish_decode(X86Inst::Simd(SimdInst::VmovdqaReg { is_256, dst: reg_f, src: r }), off, p2, clen),
                                RegOrMem::Mem(m) => spec_finish_decode(X86Inst::Simd(SimdInst::VmovdqaLoad { is_256, dst: reg_f, src: m }), off, p2, clen),
                            },
                            None => None,
                        }
                    } else if op == 0x7fu8 && vvvv == 0u8 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => match rm {
                                RegOrMem::Reg(r) => spec_finish_decode(X86Inst::Simd(SimdInst::VmovdqaReg { is_256, dst: r, src: reg_f }), off, p2, clen),
                                RegOrMem::Mem(m) => spec_finish_decode(X86Inst::Simd(SimdInst::VmovdqaStore { is_256, dst: m, src: reg_f }), off, p2, clen),
                            },
                            None => None,
                        }
                    } else if op == 0x6eu8 && vvvv == 0u8 && !is_256 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => {
                                let si = if vex_w { SimdInst::VmovqToXmm { dst: reg_f, src: rm } } else { SimdInst::VmovdToXmm { dst: reg_f, src: rm } };
                                spec_finish_decode(X86Inst::Simd(si), off, p2, clen)
                            }
                            None => None,
                        }
                    } else if op == 0x7eu8 && vvvv == 0u8 && !is_256 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => {
                                let si = if vex_w { SimdInst::VmovqFromXmm { dst: rm, src: reg_f } } else { SimdInst::VmovdFromXmm { dst: rm, src: reg_f } };
                                spec_finish_decode(X86Inst::Simd(si), off, p2, clen)
                            }
                            None => None,
                        }
                    } else if op == 0xd6u8 && vvvv == 0u8 && !is_256 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, RegOrMem::Mem(m), p2)) =>
                                spec_finish_decode(X86Inst::Simd(SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(m), src: reg_f }), off, p2, clen),
                            _ => None,
                        }
                    } else if op == 0x70u8 && vvvv == 0u8 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => match spec_read_u8(code, p2 as int) {
                                Some((imm, p3)) => {
                                    let (is_m, sr, sm) = match rm {
                                        RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                        RegOrMem::Mem(m) => (true, 0u8, m),
                                    };
                                    spec_finish_decode(
                                        X86Inst::Simd(SimdInst::SimdShuffleImm {
                                            op: SimdShuffleImmOp::Vpshufd, is_256, dst: reg_f,
                                            src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                                        }),
                                        off, p3, clen,
                                    )
                                }
                                None => None,
                            },
                            None => None,
                        }
                    } else if op == 0x71u8 || op == 0x72u8 || op == 0x73u8 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((_reg_f, ext_f, RegOrMem::Reg(rm_reg), p2)) => match spec_vex_shift_op(op, ext_f) {
                                Some(sh_op) => match spec_read_u8(code, p2 as int) {
                                    Some((imm, p3)) =>
                                        spec_finish_decode(
                                            X86Inst::Simd(SimdInst::SimdShiftImm {
                                                op: sh_op, is_256, dst: vvvv, src: rm_reg, imm,
                                            }),
                                            off, p3, clen,
                                        ),
                                    None => None,
                                },
                                None => None,
                            },
                            _ => None,
                        }
                    } else {
                        None
                    }
                } else if pp == 2u8 {
                    if op == 0x6fu8 && vvvv == 0u8 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => match rm {
                                RegOrMem::Reg(r) => spec_finish_decode(X86Inst::Simd(SimdInst::VmovdquReg { is_256, dst: reg_f, src: r }), off, p2, clen),
                                RegOrMem::Mem(m) => spec_finish_decode(X86Inst::Simd(SimdInst::VmovdquLoad { is_256, dst: reg_f, src: m }), off, p2, clen),
                            },
                            None => None,
                        }
                    } else if op == 0x7fu8 && vvvv == 0u8 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => match rm {
                                RegOrMem::Reg(r) => spec_finish_decode(X86Inst::Simd(SimdInst::VmovdquReg { is_256, dst: r, src: reg_f }), off, p2, clen),
                                RegOrMem::Mem(m) => spec_finish_decode(X86Inst::Simd(SimdInst::VmovdquStore { is_256, dst: m, src: reg_f }), off, p2, clen),
                            },
                            None => None,
                        }
                    } else if op == 0x7eu8 && vvvv == 0u8 && !is_256 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, RegOrMem::Mem(m), p2)) =>
                                spec_finish_decode(X86Inst::Simd(SimdInst::VmovqToXmm { dst: reg_f, src: RegOrMem::Mem(m) }), off, p2, clen),
                            _ => None,
                        }
                    } else if op == 0x70u8 && vvvv == 0u8 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => match spec_read_u8(code, p2 as int) {
                                Some((imm, p3)) => {
                                    let (is_m, sr, sm) = match rm {
                                        RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                        RegOrMem::Mem(m) => (true, 0u8, m),
                                    };
                                    spec_finish_decode(
                                        X86Inst::Simd(SimdInst::SimdShuffleImm {
                                            op: SimdShuffleImmOp::Vpshufhw, is_256, dst: reg_f,
                                            src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                                        }),
                                        off, p3, clen,
                                    )
                                }
                                None => None,
                            },
                            None => None,
                        }
                    } else {
                        None
                    }
                } else if pp == 3u8 && op == 0x70u8 && vvvv == 0u8 {
                    match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                        Some((reg_f, _, rm, p2)) => match spec_read_u8(code, p2 as int) {
                            Some((imm, p3)) => {
                                let (is_m, sr, sm) = match rm {
                                    RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                    RegOrMem::Mem(m) => (true, 0u8, m),
                                };
                                spec_finish_decode(
                                    X86Inst::Simd(SimdInst::SimdShuffleImm {
                                        op: SimdShuffleImmOp::Vpshuflw, is_256, dst: reg_f,
                                        src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                                    }),
                                    off, p3, clen,
                                )
                            }
                            None => None,
                        },
                        None => None,
                    }
                } else {
                    None
                }
            } else if map == 2u8 {
                if pp == 3u8 && op == 0xf6u8 && !is_256 {
                    let w = if vex_w { Width::W64 } else { Width::W32 };
                    match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                        Some((reg_f, _, rm, p2)) =>
                            spec_finish_decode(X86Inst::Mulx { width: w, dst_hi: reg_f, dst_lo: vvvv, src: rm }, off, p2, clen),
                        None => None,
                    }
                } else if pp == 1u8 {
                    if op == 0x00u8 || (op == 0x36u8 && is_256 && !vex_w) || (op == 0xdcu8 && !is_256) || (op == 0xddu8 && !is_256) {
                        let alu_op = if op == 0x00u8 { SimdAluOp::Vpshufb }
                            else if op == 0x36u8 { SimdAluOp::Vpermd }
                            else if op == 0xdcu8 { SimdAluOp::Vaesenc }
                            else { SimdAluOp::Vaesenclast };
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => {
                                let (is_m, sr, sm) = match rm {
                                    RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                    RegOrMem::Mem(m) => (true, 0u8, m),
                                };
                                spec_finish_decode(
                                    X86Inst::Simd(SimdInst::SimdBin {
                                        op: alu_op, is_256, dst: reg_f, src1: vvvv,
                                        src2_is_mem: is_m, src2_reg: sr, src2_mem: sm,
                                    }),
                                    off, p2, clen,
                                )
                            }
                            None => None,
                        }
                    } else if (op == 0x58u8 || op == 0x59u8 || op == 0x78u8 || op == 0x79u8) && vvvv == 0u8 && !vex_w {
                        let elem = if op == 0x78u8 { SimdElemWidth::B8 }
                            else if op == 0x79u8 { SimdElemWidth::W16 }
                            else if op == 0x58u8 { SimdElemWidth::D32 }
                            else { SimdElemWidth::Q64 };
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, rm, p2)) => {
                                let (is_m, sr, sm) = match rm {
                                    RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                    RegOrMem::Mem(m) => (true, 0u8, m),
                                };
                                spec_finish_decode(
                                    X86Inst::Simd(SimdInst::Vpbroadcast {
                                        is_256, elem, dst: reg_f, src_is_mem: is_m, src_reg: sr, src_mem: sm,
                                    }),
                                    off, p2, clen,
                                )
                            }
                            None => None,
                        }
                    } else if op == 0x5au8 && is_256 && !vex_w && vvvv == 0u8 {
                        match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                            Some((reg_f, _, RegOrMem::Mem(m), p2)) =>
                                spec_finish_decode(X86Inst::Simd(SimdInst::Vbroadcasti128 { dst: reg_f, src: m }), off, p2, clen),
                            _ => None,
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else if map == 3u8 && pp == 1u8 {
                if op == 0x00u8 && is_256 && vex_w && vvvv == 0u8 {
                    match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                        Some((reg_f, _, rm, p2)) => match spec_read_u8(code, p2 as int) {
                            Some((imm, p3)) => {
                                let (is_m, sr, sm) = match rm {
                                    RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                    RegOrMem::Mem(m) => (true, 0u8, m),
                                };
                                spec_finish_decode(
                                    X86Inst::Simd(SimdInst::SimdShuffleImm {
                                        op: SimdShuffleImmOp::Vpermq, is_256: true, dst: reg_f,
                                        src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                                    }),
                                    off, p3, clen,
                                )
                            }
                            None => None,
                        },
                        None => None,
                    }
                } else if op == 0xdfu8 && !is_256 && vvvv == 0u8 {
                    match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                        Some((reg_f, _, rm, p2)) => match spec_read_u8(code, p2 as int) {
                            Some((imm, p3)) => {
                                let (is_m, sr, sm) = match rm {
                                    RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                    RegOrMem::Mem(m) => (true, 0u8, m),
                                };
                                spec_finish_decode(
                                    X86Inst::Simd(SimdInst::SimdShuffleImm {
                                        op: SimdShuffleImmOp::Vaeskeygenassist, is_256: false, dst: reg_f,
                                        src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                                    }),
                                    off, p3, clen,
                                )
                            }
                            None => None,
                        },
                        None => None,
                    }
                } else if op == 0x39u8 && is_256 && !vex_w && vvvv == 0u8 {
                    match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                        Some((reg_f, _, rm, p2)) => match spec_read_u8(code, p2 as int) {
                            Some((imm, p3)) => {
                                let (is_m, dr, dm) = match rm {
                                    RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                    RegOrMem::Mem(m) => (true, 0u8, m),
                                };
                                spec_finish_decode(
                                    X86Inst::Simd(SimdInst::Vextracti128 {
                                        dst_is_mem: is_m, dst_reg: dr, dst_mem: dm, src: reg_f, imm,
                                    }),
                                    off, p3, clen,
                                )
                            }
                            None => None,
                        },
                        None => None,
                    }
                } else if (op == 0x02u8 && !vex_w) || (op == 0x0eu8 && !vex_w) || op == 0x0fu8
                    || (op == 0x38u8 && is_256 && !vex_w) || (op == 0x44u8 && !is_256) || (op == 0x46u8 && is_256 && !vex_w)
                {
                    let bi_op = if op == 0x02u8 { SimdBinImmOp::Vpblendd }
                        else if op == 0x0eu8 { SimdBinImmOp::Vpblendw }
                        else if op == 0x0fu8 { SimdBinImmOp::Vpalignr }
                        else if op == 0x38u8 { SimdBinImmOp::Vinserti128 }
                        else if op == 0x44u8 { SimdBinImmOp::Vpclmulqdq }
                        else { SimdBinImmOp::Vperm2i128 };
                    match spec_decode_modrm(code, p1 as int, vex_r, vex_x, vex_b) {
                        Some((reg_f, _, rm, p2)) => match spec_read_u8(code, p2 as int) {
                            Some((imm, p3)) => {
                                let (is_m, sr, sm) = match rm {
                                    RegOrMem::Reg(r) => (false, r, spec_dummy_mem()),
                                    RegOrMem::Mem(m) => (true, 0u8, m),
                                };
                                spec_finish_decode(
                                    X86Inst::Simd(SimdInst::SimdBinImm {
                                        op: bi_op, is_256, dst: reg_f, src1: vvvv,
                                        src2_is_mem: is_m, src2_reg: sr, src2_mem: sm, imm,
                                    }),
                                    off, p3, clen,
                                )
                            }
                            None => None,
                        },
                        None => None,
                    }
                } else {
                    None
                }
            } else {
                None
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_decode_vex_inst(
    code: Seq<u8>,
    off: int,
    op1: u8,
    p1: usize,
    clen: int,
) -> Option<(X86Inst, usize)> {
    if op1 == 0xc5u8 {
        match spec_read_u8(code, p1 as int) {
            None => None,
            Some((b1, p2)) => {
                let vex_r = (b1 & 0x80u8) == 0u8;
                let vvvv = (((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) as u8;
                let is_256 = (b1 & 0x04u8) != 0u8;
                let pp = b1 & 0x03u8;
                spec_decode_vex_payload(code, off, p2, clen, 1u8, pp, false, vex_r, false, false, vvvv, is_256)
            }
        }
    } else {
        match spec_read_u8(code, p1 as int) {
            None => None,
            Some((b1, p2)) => match spec_read_u8(code, p2 as int) {
                None => None,
                Some((b2, p3)) => {
                    let map = b1 & 0x1fu8;
                    if map < 1u8 || map > 3u8 {
                        None
                    } else {
                        let vex_r = (b1 & 0x80u8) == 0u8;
                        let vex_x = (b1 & 0x40u8) == 0u8;
                        let vex_b = (b1 & 0x20u8) == 0u8;
                        let vex_w = (b2 & 0x80u8) != 0u8;
                        let vvvv = (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) as u8;
                        let is_256 = (b2 & 0x04u8) != 0u8;
                        let pp = b2 & 0x03u8;
                        spec_decode_vex_payload(code, off, p3, clen, map, pp, vex_w, vex_r, vex_x, vex_b, vvvv, is_256)
                    }
                }
            },
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
fn decode_vex_payload(
    code: &[u8],
    off: usize,
    p_op: usize,
    clen: usize,
    map: u8,
    pp: u8,
    vex_w: bool,
    vex_r: bool,
    vex_x: bool,
    vex_b: bool,
    vvvv: u8,
    is_256: bool,
) -> (res: Option<(X86Inst, usize)>)
    requires
        clen == code@.len(),
        off < p_op <= code@.len(),
        vvvv < 16u8,
    ensures
        res == spec_decode_vex_payload(code@, off as int, p_op, clen as int, map, pp, vex_w, vex_r, vex_x, vex_b, vvvv, is_256),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    let (op, p1) = match read_u8(code, p_op) {
        Some(x) => x,
        None => return None,
    };
    if map == 1u8 {
        if pp == 0u8 && op == 0x77u8 && vvvv == 0u8 {
            let si = if is_256 { SimdInst::Vzeroall } else { SimdInst::Vzeroupper };
            return finish_decode(X86Inst::Simd(si), off, p1, clen);
        } else if pp == 1u8 {
            if let Some(alu_op) = vex_bin_op_map1_66(op) {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                let (is_m, sr, sm) = match rm {
                    RegOrMem::Reg(r) => (false, r, dummy_mem()),
                    RegOrMem::Mem(m) => (true, 0u8, m),
                };
                return finish_decode(
                    X86Inst::Simd(SimdInst::SimdBin {
                        op: alu_op, is_256, dst: reg_f, src1: vvvv,
                        src2_is_mem: is_m, src2_reg: sr, src2_mem: sm,
                    }),
                    off, p2, clen,
                );
            } else if op == 0x6fu8 && vvvv == 0u8 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                return match rm {
                    RegOrMem::Reg(r) => finish_decode(X86Inst::Simd(SimdInst::VmovdqaReg { is_256, dst: reg_f, src: r }), off, p2, clen),
                    RegOrMem::Mem(m) => finish_decode(X86Inst::Simd(SimdInst::VmovdqaLoad { is_256, dst: reg_f, src: m }), off, p2, clen),
                };
            } else if op == 0x7fu8 && vvvv == 0u8 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                return match rm {
                    RegOrMem::Reg(r) => finish_decode(X86Inst::Simd(SimdInst::VmovdqaReg { is_256, dst: r, src: reg_f }), off, p2, clen),
                    RegOrMem::Mem(m) => finish_decode(X86Inst::Simd(SimdInst::VmovdqaStore { is_256, dst: m, src: reg_f }), off, p2, clen),
                };
            } else if op == 0x6eu8 && vvvv == 0u8 && !is_256 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                let si = if vex_w { SimdInst::VmovqToXmm { dst: reg_f, src: rm } } else { SimdInst::VmovdToXmm { dst: reg_f, src: rm } };
                return finish_decode(X86Inst::Simd(si), off, p2, clen);
            } else if op == 0x7eu8 && vvvv == 0u8 && !is_256 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                let si = if vex_w { SimdInst::VmovqFromXmm { dst: rm, src: reg_f } } else { SimdInst::VmovdFromXmm { dst: rm, src: reg_f } };
                return finish_decode(X86Inst::Simd(si), off, p2, clen);
            } else if op == 0xd6u8 && vvvv == 0u8 && !is_256 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                return match rm {
                    RegOrMem::Mem(m) => finish_decode(X86Inst::Simd(SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(m), src: reg_f }), off, p2, clen),
                    RegOrMem::Reg(_) => None,
                };
            } else if op == 0x70u8 && vvvv == 0u8 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                let (imm, p3) = match read_u8(code, p2) {
                    Some(x) => x,
                    None => return None,
                };
                let (is_m, sr, sm) = match rm {
                    RegOrMem::Reg(r) => (false, r, dummy_mem()),
                    RegOrMem::Mem(m) => (true, 0u8, m),
                };
                return finish_decode(
                    X86Inst::Simd(SimdInst::SimdShuffleImm {
                        op: SimdShuffleImmOp::Vpshufd, is_256, dst: reg_f,
                        src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                    }),
                    off, p3, clen,
                );
            } else if op == 0x71u8 || op == 0x72u8 || op == 0x73u8 {
                let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                let RegOrMem::Reg(rm_reg) = rm else { return None; };
                let Some(sh_op) = vex_shift_op(op, ext_f) else { return None; };
                let (imm, p3) = match read_u8(code, p2) {
                    Some(x) => x,
                    None => return None,
                };
                return finish_decode(
                    X86Inst::Simd(SimdInst::SimdShiftImm {
                        op: sh_op, is_256, dst: vvvv, src: rm_reg, imm,
                    }),
                    off, p3, clen,
                );
            }
            return None;
        } else if pp == 2u8 {
            if op == 0x6fu8 && vvvv == 0u8 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                return match rm {
                    RegOrMem::Reg(r) => finish_decode(X86Inst::Simd(SimdInst::VmovdquReg { is_256, dst: reg_f, src: r }), off, p2, clen),
                    RegOrMem::Mem(m) => finish_decode(X86Inst::Simd(SimdInst::VmovdquLoad { is_256, dst: reg_f, src: m }), off, p2, clen),
                };
            } else if op == 0x7fu8 && vvvv == 0u8 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                return match rm {
                    RegOrMem::Reg(r) => finish_decode(X86Inst::Simd(SimdInst::VmovdquReg { is_256, dst: r, src: reg_f }), off, p2, clen),
                    RegOrMem::Mem(m) => finish_decode(X86Inst::Simd(SimdInst::VmovdquStore { is_256, dst: m, src: reg_f }), off, p2, clen),
                };
            } else if op == 0x7eu8 && vvvv == 0u8 && !is_256 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                return match rm {
                    RegOrMem::Mem(m) => finish_decode(X86Inst::Simd(SimdInst::VmovqToXmm { dst: reg_f, src: RegOrMem::Mem(m) }), off, p2, clen),
                    RegOrMem::Reg(_) => None,
                };
            } else if op == 0x70u8 && vvvv == 0u8 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                let (imm, p3) = match read_u8(code, p2) {
                    Some(x) => x,
                    None => return None,
                };
                let (is_m, sr, sm) = match rm {
                    RegOrMem::Reg(r) => (false, r, dummy_mem()),
                    RegOrMem::Mem(m) => (true, 0u8, m),
                };
                return finish_decode(
                    X86Inst::Simd(SimdInst::SimdShuffleImm {
                        op: SimdShuffleImmOp::Vpshufhw, is_256, dst: reg_f,
                        src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                    }),
                    off, p3, clen,
                );
            }
            return None;
        } else if pp == 3u8 && op == 0x70u8 && vvvv == 0u8 {
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                Some(x) => x,
                None => return None,
            };
            let (imm, p3) = match read_u8(code, p2) {
                Some(x) => x,
                None => return None,
            };
            let (is_m, sr, sm) = match rm {
                RegOrMem::Reg(r) => (false, r, dummy_mem()),
                RegOrMem::Mem(m) => (true, 0u8, m),
            };
            return finish_decode(
                X86Inst::Simd(SimdInst::SimdShuffleImm {
                    op: SimdShuffleImmOp::Vpshuflw, is_256, dst: reg_f,
                    src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                }),
                off, p3, clen,
            );
        }
        return None;
    } else if map == 2u8 {
        if pp == 3u8 && op == 0xf6u8 && !is_256 {
            let w = if vex_w { Width::W64 } else { Width::W32 };
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::Mulx { width: w, dst_hi: reg_f, dst_lo: vvvv, src: rm }, off, p2, clen);
        } else if pp == 1u8 {
            if op == 0x00u8 || (op == 0x36u8 && is_256 && !vex_w) || (op == 0xdcu8 && !is_256) || (op == 0xddu8 && !is_256) {
                let alu_op = if op == 0x00u8 { SimdAluOp::Vpshufb }
                    else if op == 0x36u8 { SimdAluOp::Vpermd }
                    else if op == 0xdcu8 { SimdAluOp::Vaesenc }
                    else { SimdAluOp::Vaesenclast };
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                let (is_m, sr, sm) = match rm {
                    RegOrMem::Reg(r) => (false, r, dummy_mem()),
                    RegOrMem::Mem(m) => (true, 0u8, m),
                };
                return finish_decode(
                    X86Inst::Simd(SimdInst::SimdBin {
                        op: alu_op, is_256, dst: reg_f, src1: vvvv,
                        src2_is_mem: is_m, src2_reg: sr, src2_mem: sm,
                    }),
                    off, p2, clen,
                );
            } else if (op == 0x58u8 || op == 0x59u8 || op == 0x78u8 || op == 0x79u8) && vvvv == 0u8 && !vex_w {
                let elem = if op == 0x78u8 { SimdElemWidth::B8 }
                    else if op == 0x79u8 { SimdElemWidth::W16 }
                    else if op == 0x58u8 { SimdElemWidth::D32 }
                    else { SimdElemWidth::Q64 };
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                let (is_m, sr, sm) = match rm {
                    RegOrMem::Reg(r) => (false, r, dummy_mem()),
                    RegOrMem::Mem(m) => (true, 0u8, m),
                };
                return finish_decode(
                    X86Inst::Simd(SimdInst::Vpbroadcast {
                        is_256, elem, dst: reg_f, src_is_mem: is_m, src_reg: sr, src_mem: sm,
                    }),
                    off, p2, clen,
                );
            } else if op == 0x5au8 && is_256 && !vex_w && vvvv == 0u8 {
                let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                    Some(x) => x,
                    None => return None,
                };
                return match rm {
                    RegOrMem::Mem(m) => finish_decode(X86Inst::Simd(SimdInst::Vbroadcasti128 { dst: reg_f, src: m }), off, p2, clen),
                    RegOrMem::Reg(_) => None,
                };
            }
        }
        return None;
    } else if map == 3u8 && pp == 1u8 {
        if op == 0x00u8 && is_256 && vex_w && vvvv == 0u8 {
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                Some(x) => x,
                None => return None,
            };
            let (imm, p3) = match read_u8(code, p2) {
                Some(x) => x,
                None => return None,
            };
            let (is_m, sr, sm) = match rm {
                RegOrMem::Reg(r) => (false, r, dummy_mem()),
                RegOrMem::Mem(m) => (true, 0u8, m),
            };
            return finish_decode(
                X86Inst::Simd(SimdInst::SimdShuffleImm {
                    op: SimdShuffleImmOp::Vpermq, is_256: true, dst: reg_f,
                    src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                }),
                off, p3, clen,
            );
        } else if op == 0xdfu8 && !is_256 && vvvv == 0u8 {
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                Some(x) => x,
                None => return None,
            };
            let (imm, p3) = match read_u8(code, p2) {
                Some(x) => x,
                None => return None,
            };
            let (is_m, sr, sm) = match rm {
                RegOrMem::Reg(r) => (false, r, dummy_mem()),
                RegOrMem::Mem(m) => (true, 0u8, m),
            };
            return finish_decode(
                X86Inst::Simd(SimdInst::SimdShuffleImm {
                    op: SimdShuffleImmOp::Vaeskeygenassist, is_256: false, dst: reg_f,
                    src_is_mem: is_m, src_reg: sr, src_mem: sm, imm,
                }),
                off, p3, clen,
            );
        } else if op == 0x39u8 && is_256 && !vex_w && vvvv == 0u8 {
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                Some(x) => x,
                None => return None,
            };
            let (imm, p3) = match read_u8(code, p2) {
                Some(x) => x,
                None => return None,
            };
            let (is_m, dr, dm) = match rm {
                RegOrMem::Reg(r) => (false, r, dummy_mem()),
                RegOrMem::Mem(m) => (true, 0u8, m),
            };
            return finish_decode(
                X86Inst::Simd(SimdInst::Vextracti128 {
                    dst_is_mem: is_m, dst_reg: dr, dst_mem: dm, src: reg_f, imm,
                }),
                off, p3, clen,
            );
        } else if (op == 0x02u8 && !vex_w) || (op == 0x0eu8 && !vex_w) || op == 0x0fu8
            || (op == 0x38u8 && is_256 && !vex_w) || (op == 0x44u8 && !is_256) || (op == 0x46u8 && is_256 && !vex_w)
        {
            let bi_op = if op == 0x02u8 { SimdBinImmOp::Vpblendd }
                else if op == 0x0eu8 { SimdBinImmOp::Vpblendw }
                else if op == 0x0fu8 { SimdBinImmOp::Vpalignr }
                else if op == 0x38u8 { SimdBinImmOp::Vinserti128 }
                else if op == 0x44u8 { SimdBinImmOp::Vpclmulqdq }
                else { SimdBinImmOp::Vperm2i128 };
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, vex_r, vex_x, vex_b) {
                Some(x) => x,
                None => return None,
            };
            let (imm, p3) = match read_u8(code, p2) {
                Some(x) => x,
                None => return None,
            };
            let (is_m, sr, sm) = match rm {
                RegOrMem::Reg(r) => (false, r, dummy_mem()),
                RegOrMem::Mem(m) => (true, 0u8, m),
            };
            return finish_decode(
                X86Inst::Simd(SimdInst::SimdBinImm {
                    op: bi_op, is_256, dst: reg_f, src1: vvvv,
                    src2_is_mem: is_m, src2_reg: sr, src2_mem: sm, imm,
                }),
                off, p3, clen,
            );
        }
    }
    None
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
fn decode_vex_inst(
    code: &[u8],
    off: usize,
    op1: u8,
    p1: usize,
    clen: usize,
) -> (res: Option<(X86Inst, usize)>)
    requires
        clen == code@.len(),
        off < p1 <= code@.len(),
        op1 == 0xc4u8 || op1 == 0xc5u8,
    ensures
        res == spec_decode_vex_inst(code@, off as int, op1, p1, clen as int),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    proof { reveal(spec_decode_vex_inst); }
    if op1 == 0xc5u8 {
        let (b1, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        let vex_r = (b1 & 0x80u8) == 0u8;
        let vvvv = ((b1 ^ 0xffu8) >> 3u8) & 0x0fu8;
        proof { assert((((b1 ^ 0xffu8) >> 3u8) & 0x0fu8) < 16u8) by (bit_vector); }
        let is_256 = (b1 & 0x04u8) != 0u8;
        let pp = b1 & 0x03u8;
        decode_vex_payload(code, off, p2, clen, 1u8, pp, false, vex_r, false, false, vvvv, is_256)
    } else {
        let (b1, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        let (b2, p3) = match read_u8(code, p2) {
            Some(x) => x,
            None => return None,
        };
        let map = b1 & 0x1fu8;
        if map < 1u8 || map > 3u8 {
            return None;
        }
        let vex_r = (b1 & 0x80u8) == 0u8;
        let vex_x = (b1 & 0x40u8) == 0u8;
        let vex_b = (b1 & 0x20u8) == 0u8;
        let vex_w = (b2 & 0x80u8) != 0u8;
        let vvvv = ((b2 ^ 0xffu8) >> 3u8) & 0x0fu8;
        proof { assert((((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) < 16u8) by (bit_vector); }
        let is_256 = (b2 & 0x04u8) != 0u8;
        let pp = b2 & 0x03u8;
        decode_vex_payload(code, off, p3, clen, map, pp, vex_w, vex_r, vex_x, vex_b, vvvv, is_256)
    }
}

#[verifier::opaque]
pub open spec fn spec_decode_after_prefixes(
    code: Seq<u8>,
    off: int,
    pos0: int,
    rip: u64,
    has_66: bool,
    has_f3: bool,
) -> Option<(X86Inst, usize)> {
    let clen = code.len() as int;
    let (pos, has_rex, rex_w, rex_r, rex_x, rex_b) =
        if pos0 < clen && 0x40 <= code[pos0] && code[pos0] <= 0x4f {
            let b = code[pos0];
            (
                pos0 + 1,
                true,
                (b & 0x08) != 0,
                (b & 0x04) != 0,
                (b & 0x02) != 0,
                (b & 0x01) != 0,
            )
        } else {
            (pos0, false, false, false, false, false)
        };
    match spec_read_u8(code, pos) {
        None => None,
        Some((op1, p1)) => {
            if has_f3 {
                if op1 == 0xa4 {
                    spec_finish_decode(X86Inst::RepMovs { width: Width::W8 }, off, p1, clen)
                } else if op1 == 0xa5 {
                    spec_finish_decode(X86Inst::RepMovs { width: spec_op_width(rex_w, has_66) }, off, p1, clen)
                } else if op1 == 0xaa {
                    spec_finish_decode(X86Inst::RepStos { width: Width::W8 }, off, p1, clen)
                } else if op1 == 0xab {
                    spec_finish_decode(X86Inst::RepStos { width: spec_op_width(rex_w, has_66) }, off, p1, clen)
                } else if op1 == 0x90 && !rex_b && !has_66 {
                    spec_finish_decode(X86Inst::Nop, off, p1, clen)
                } else if op1 == 0x0f {
                    match spec_read_u8(code, p1 as int) {
                        Some((0x1e, p2)) if !has_66 => match spec_read_u8(code, p2 as int) {
                            Some((0xfa, p3)) => spec_finish_decode(X86Inst::Nop, off, p3, clen),
                            _ => None,
                        },
                        Some((0x38, p2)) if !has_66 => match spec_read_u8(code, p2 as int) {
                            Some((0xf6, p3)) => {
                                let w = if rex_w { Width::W64 } else { Width::W32 };
                                match spec_decode_modrm(code, p3 as int, rex_r, rex_x, rex_b) {
                                    Some((reg_f, _, rm, p4)) =>
                                        spec_finish_decode(X86Inst::Adox { width: w, dst_reg: reg_f, src: rm }, off, p4, clen),
                                    None => None,
                                }
                            }
                            _ => None,
                        },
                        _ => None,
                    }
                } else {
                    None
                }
            } else if (op1 == 0xc4 || op1 == 0xc5) && !has_66 && !has_rex {
                spec_decode_vex_inst(code, off, op1, p1, clen)
            } else if op1 <= 0x3d && (op1 & 7) <= 5 {
                let bin_op = spec_alu_op_from_code(op1 >> 3);
                let sub_kind = op1 & 7;
                if sub_kind == 0 {
                    match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                        Some((reg_f, _, rm, p2)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op, width: Width::W8, has_rex, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen),
                        None => None,
                    }
                } else if sub_kind == 1 {
                    let w = spec_op_width(rex_w, has_66);
                    match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                        Some((reg_f, _, rm, p2)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op, width: w, has_rex: true, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen),
                        None => None,
                    }
                } else if sub_kind == 2 {
                    match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                        Some((reg_f, _, rm, p2)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op, width: Width::W8, has_rex, dst: RegOrMem::Reg(reg_f), src_op: spec_rm_to_operand(rm) }, off, p2, clen),
                        None => None,
                    }
                } else if sub_kind == 3 {
                    let w = spec_op_width(rex_w, has_66);
                    match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                        Some((reg_f, _, rm, p2)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op, width: w, has_rex: true, dst: RegOrMem::Reg(reg_f), src_op: spec_rm_to_operand(rm) }, off, p2, clen),
                        None => None,
                    }
                } else if sub_kind == 4 {
                    match spec_read_u8(code, p1 as int) {
                        Some((imm8, p2)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op, width: Width::W8, has_rex: false, dst: RegOrMem::Reg(0), src_op: Operand::Imm(imm8 as u64) }, off, p2, clen),
                        None => None,
                    }
                } else {
                    let w = spec_op_width(rex_w, has_66);
                    match spec_read_imm_for_width(code, p1 as int, w) {
                        Some((imm, p2)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op, width: w, has_rex: true, dst: RegOrMem::Reg(0), src_op: Operand::Imm(imm) }, off, p2, clen),
                        None => None,
                    }
                }
            } else if op1 == 0x0f {
                spec_decode_0f_escape(code, off, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b)
            } else if op1 >= 0x86 {
                spec_decode_primary_high(code, off, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b)
            } else if 0x50 <= op1 && op1 <= 0x57 {
                if has_66 {
                    None
                } else {
                    let reg = (((op1 - 0x50) as u8) | (if rex_b { 8u8 } else { 0u8 })) as u8;
                    spec_finish_decode(X86Inst::Push { src_op: Operand::Reg(reg) }, off, p1, clen)
                }
            } else if 0x58 <= op1 && op1 <= 0x5f {
                if has_66 {
                    None
                } else {
                    let reg = (((op1 - 0x58) as u8) | (if rex_b { 8u8 } else { 0u8 })) as u8;
                    spec_finish_decode(X86Inst::Pop { dst_reg: reg }, off, p1, clen)
                }
            } else if op1 == 0x63 && rex_w {
                match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p2)) =>
                        spec_finish_decode(X86Inst::Movsx { dst_width: Width::W64, src_width: Width::W32, src_has_rex: true, dst_reg: reg_f, src: rm }, off, p2, clen),
                    None => None,
                }
            } else if op1 == 0x68 && !has_66 {
                match spec_read_u32_le(code, p1 as int) {
                    Some((imm32, p2)) =>
                        spec_finish_decode(X86Inst::Push { src_op: Operand::Imm(spec_sext_u32_to_u64(imm32)) }, off, p2, clen),
                    None => None,
                }
            } else if op1 == 0x6a && !has_66 {
                match spec_read_u8(code, p1 as int) {
                    Some((imm8, p2)) =>
                        spec_finish_decode(X86Inst::Push { src_op: Operand::Imm(spec_sext_u8_to_u64(imm8)) }, off, p2, clen),
                    None => None,
                }
            } else if op1 == 0x69 {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p2)) => match spec_read_imm_for_width(code, p2 as int, w) {
                        Some((imm, p3)) =>
                            spec_finish_decode(X86Inst::Mul { signed: true, width: w, form: MulForm::ThreeOp { dst_reg: reg_f, src: rm, imm } }, off, p3, clen),
                        None => None,
                    },
                    None => None,
                }
            } else if op1 == 0x6b {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p2)) => match spec_read_u8(code, p2 as int) {
                        Some((imm8, p3)) => {
                            let imm = spec_sign_extend(imm8 as u64, Width::W8, w);
                            spec_finish_decode(X86Inst::Mul { signed: true, width: w, form: MulForm::ThreeOp { dst_reg: reg_f, src: rm, imm } }, off, p3, clen)
                        }
                        None => None,
                    },
                    None => None,
                }
            } else if 0x70 <= op1 && op1 <= 0x7f && !has_66 {
                match spec_read_u8(code, p1 as int) {
                    Some((rel8, p2)) => {
                        if (p2 as int) - off > 15 {
                            None
                        } else {
                            let ft = rip.wrapping_add(((p2 as int) - off) as u64);
                            let target = ft.wrapping_add(spec_sext_u8_to_u64(rel8));
                            spec_finish_decode(X86Inst::Jcc { cc: op1 & 0xf, target }, off, p2, clen)
                        }
                    }
                    None => None,
                }
            } else if op1 == 0x80 {
                match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                    Some((_reg_f, ext_f, rm, p2)) => match spec_read_u8(code, p2 as int) {
                        Some((imm8, p3)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op: spec_alu_op_from_code(ext_f), width: Width::W8, has_rex, dst: rm, src_op: Operand::Imm(imm8 as u64) }, off, p3, clen),
                        None => None,
                    },
                    None => None,
                }
            } else if op1 == 0x81 {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                    Some((_reg_f, ext_f, rm, p2)) => match spec_read_imm_for_width(code, p2 as int, w) {
                        Some((imm, p3)) =>
                            spec_finish_decode(X86Inst::AluBin { bin_op: spec_alu_op_from_code(ext_f), width: w, has_rex: true, dst: rm, src_op: Operand::Imm(imm) }, off, p3, clen),
                        None => None,
                    },
                    None => None,
                }
            } else if op1 == 0x83 {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                    Some((_reg_f, ext_f, rm, p2)) => match spec_read_u8(code, p2 as int) {
                        Some((imm8, p3)) => {
                            let imm = spec_sign_extend(imm8 as u64, Width::W8, w);
                            spec_finish_decode(X86Inst::AluBin { bin_op: spec_alu_op_from_code(ext_f), width: w, has_rex: true, dst: rm, src_op: Operand::Imm(imm) }, off, p3, clen)
                        }
                        None => None,
                    },
                    None => None,
                }
            } else if op1 == 0x84 {
                match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p2)) =>
                        spec_finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: Width::W8, has_rex, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen),
                    None => None,
                }
            } else if op1 == 0x85 {
                let w = spec_op_width(rex_w, has_66);
                match spec_decode_modrm(code, p1 as int, rex_r, rex_x, rex_b) {
                    Some((reg_f, _, rm, p2)) =>
                        spec_finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: w, has_rex: true, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen),
                    None => None,
                }
            } else {
                None
            }
        }
    }
}

pub open spec fn spec_decode_x86_64(
    code: Seq<u8>,
    off: int,
    rip: u64,
) -> Option<(X86Inst, usize)> {
    let clen = code.len() as int;
    if off < 0 || off > clen || clen > usize::MAX as int {
        None
    } else {
        let (pos0, has_66, has_f2, has_f3, has_lock) = spec_scan_prefixes(code, off, 15, false, false, false, false);
        if has_f2 || (has_lock && has_f3) {
            None
        } else {
            match spec_decode_after_prefixes(code, off, pos0, rip, has_66, has_f3) {
                None => None,
                Some((inst, len)) =>
                    if !has_lock || spec_inst_allows_lock_prefix(inst) {
                        Some((inst, len))
                    } else {
                        None
                    },
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn decode_after_prefixes(
    code: &[u8],
    off: usize,
    pos0: usize,
    rip: u64,
    has_66: bool,
    has_f3: bool,
) -> (res: Option<(X86Inst, usize)>)
    requires
        off <= pos0 <= code@.len(),
    ensures
        res == spec_decode_after_prefixes(code@, off as int, pos0 as int, rip, has_66, has_f3),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    reveal(spec_decode_after_prefixes);
    let clen = code.len();
    let mut pos = pos0;
    let mut has_rex = false;
    let mut rex_w = false;
    let mut rex_r = false;
    let mut rex_x = false;
    let mut rex_b = false;

    if pos < clen {
        let b = code[pos];
        if 0x40 <= b && b <= 0x4f {
            has_rex = true;
            rex_w = (b & 0x08) != 0;
            rex_r = (b & 0x04) != 0;
            rex_x = (b & 0x02) != 0;
            rex_b = (b & 0x01) != 0;
            pos += 1;
        }
    }

    let (op1, p1) = match read_u8(code, pos) {
        Some(x) => x,
        None => return None,
    };

    if has_f3 {
        if op1 == 0xa4 {
            return finish_decode(X86Inst::RepMovs { width: Width::W8 }, off, p1, clen);
        } else if op1 == 0xa5 {
            return finish_decode(X86Inst::RepMovs { width: op_width(rex_w, has_66) }, off, p1, clen);
        } else if op1 == 0xaa {
            return finish_decode(X86Inst::RepStos { width: Width::W8 }, off, p1, clen);
        } else if op1 == 0xab {
            return finish_decode(X86Inst::RepStos { width: op_width(rex_w, has_66) }, off, p1, clen);
        } else if op1 == 0x90 && !rex_b && !has_66 {
            return finish_decode(X86Inst::Nop, off, p1, clen);
        } else if op1 == 0x0f {
            let (op2, p2) = match read_u8(code, p1) {
                Some(x) => x,
                None => return None,
            };
            if op2 == 0x1e && !has_66 {
                let (op3, p3) = match read_u8(code, p2) {
                    Some(x) => x,
                    None => return None,
                };
                if op3 == 0xfa {
                    return finish_decode(X86Inst::Nop, off, p3, clen);
                }
            } else if op2 == 0x38 && !has_66 {
                let (op3, p3) = match read_u8(code, p2) {
                    Some(x) => x,
                    None => return None,
                };
                if op3 == 0xf6 {
                    let w = if rex_w { Width::W64 } else { Width::W32 };
                    let (reg_f, _, rm, p4) = match decode_modrm(code, p3, rex_r, rex_x, rex_b) {
                        Some(x) => x,
                        None => return None,
                    };
                    return finish_decode(X86Inst::Adox { width: w, dst_reg: reg_f, src: rm }, off, p4, clen);
                }
            }
            return None;
        } else {
            return None;
        }
    }

    if (op1 == 0xc4 || op1 == 0xc5) && !has_66 && !has_rex {
        return decode_vex_inst(code, off, op1, p1, clen);
    }

    if op1 <= 0x3d && (op1 & 7) <= 5 {
        let bin_op = alu_op_from_code(op1 >> 3);
        let sub_kind = op1 & 7;
        if sub_kind == 0 {
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::AluBin { bin_op, width: Width::W8, has_rex, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen);
        } else if sub_kind == 1 {
            let w = op_width(rex_w, has_66);
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::AluBin { bin_op, width: w, has_rex: true, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen);
        } else if sub_kind == 2 {
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::AluBin { bin_op, width: Width::W8, has_rex, dst: RegOrMem::Reg(reg_f), src_op: rm_to_operand(rm) }, off, p2, clen);
        } else if sub_kind == 3 {
            let w = op_width(rex_w, has_66);
            let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::AluBin { bin_op, width: w, has_rex: true, dst: RegOrMem::Reg(reg_f), src_op: rm_to_operand(rm) }, off, p2, clen);
        } else if sub_kind == 4 {
            let (imm8, p2) = match read_u8(code, p1) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::AluBin { bin_op, width: Width::W8, has_rex: false, dst: RegOrMem::Reg(0), src_op: Operand::Imm(imm8 as u64) }, off, p2, clen);
        } else {
            let w = op_width(rex_w, has_66);
            let (imm, p2) = match read_imm_for_width(code, p1, w) {
                Some(x) => x,
                None => return None,
            };
            return finish_decode(X86Inst::AluBin { bin_op, width: w, has_rex: true, dst: RegOrMem::Reg(0), src_op: Operand::Imm(imm) }, off, p2, clen);
        }
    }

    if op1 == 0x0f {
        return decode_0f_escape(code, off, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b);
    }

    if op1 >= 0x86 {
        return decode_primary_high(code, off, op1, p1, rip, has_66, has_rex, rex_w, rex_r, rex_x, rex_b);
    }

    if 0x50 <= op1 && op1 <= 0x57 {
        if has_66 {
            return None;
        }
        let reg = (op1 - 0x50) | (if rex_b { 8 } else { 0 });
        return finish_decode(X86Inst::Push { src_op: Operand::Reg(reg) }, off, p1, clen);
    }
    if 0x58 <= op1 && op1 <= 0x5f {
        if has_66 {
            return None;
        }
        let reg = (op1 - 0x58) | (if rex_b { 8 } else { 0 });
        return finish_decode(X86Inst::Pop { dst_reg: reg }, off, p1, clen);
    }
    if op1 == 0x63 && rex_w {
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Movsx { dst_width: Width::W64, src_width: Width::W32, src_has_rex: true, dst_reg: reg_f, src: rm }, off, p2, clen);
    }
    if op1 == 0x68 && !has_66 {
        let (imm32, p2) = match read_u32_le(code, p1) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Push { src_op: Operand::Imm(sext_u32_to_u64(imm32)) }, off, p2, clen);
    }
    if op1 == 0x6a && !has_66 {
        let (imm8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Push { src_op: Operand::Imm(sext_u8_to_u64(imm8)) }, off, p2, clen);
    }
    if op1 == 0x69 {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        let (imm, p3) = match read_imm_for_width(code, p2, w) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::Mul { signed: true, width: w, form: MulForm::ThreeOp { dst_reg: reg_f, src: rm, imm } }, off, p3, clen);
    }
    if op1 == 0x6b {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        let (imm8, p3) = match read_u8(code, p2) {
            Some(x) => x,
            None => return None,
        };
        let imm = sign_extend_val(imm8 as u64, Width::W8, w);
        return finish_decode(X86Inst::Mul { signed: true, width: w, form: MulForm::ThreeOp { dst_reg: reg_f, src: rm, imm } }, off, p3, clen);
    }
    if 0x70 <= op1 && op1 <= 0x7f && !has_66 {
        let (rel8, p2) = match read_u8(code, p1) {
            Some(x) => x,
            None => return None,
        };
        if p2 - off > 15 {
            return None;
        }
        let ft = rip.wrapping_add((p2 - off) as u64);
        let target = ft.wrapping_add(sext_u8_to_u64(rel8));
        return finish_decode(X86Inst::Jcc { cc: op1 & 0xf, target }, off, p2, clen);
    }
    if op1 == 0x80 {
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        let (imm8, p3) = match read_u8(code, p2) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::AluBin { bin_op: alu_op_from_code(ext_f), width: Width::W8, has_rex, dst: rm, src_op: Operand::Imm(imm8 as u64) }, off, p3, clen);
    }
    if op1 == 0x81 {
        let w = op_width(rex_w, has_66);
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        let (imm, p3) = match read_imm_for_width(code, p2, w) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::AluBin { bin_op: alu_op_from_code(ext_f), width: w, has_rex: true, dst: rm, src_op: Operand::Imm(imm) }, off, p3, clen);
    }
    if op1 == 0x83 {
        let w = op_width(rex_w, has_66);
        let (_reg_f, ext_f, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        let (imm8, p3) = match read_u8(code, p2) {
            Some(x) => x,
            None => return None,
        };
        let imm = sign_extend_val(imm8 as u64, Width::W8, w);
        return finish_decode(X86Inst::AluBin { bin_op: alu_op_from_code(ext_f), width: w, has_rex: true, dst: rm, src_op: Operand::Imm(imm) }, off, p3, clen);
    }
    if op1 == 0x84 {
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: Width::W8, has_rex, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen);
    }
    if op1 == 0x85 {
        let w = op_width(rex_w, has_66);
        let (reg_f, _, rm, p2) = match decode_modrm(code, p1, rex_r, rex_x, rex_b) {
            Some(x) => x,
            None => return None,
        };
        return finish_decode(X86Inst::AluBin { bin_op: AluOp::Test, width: w, has_rex: true, dst: rm, src_op: Operand::Reg(reg_f) }, off, p2, clen);
    }

    None
}

/// Decode a single `x86_64` instruction starting at `code[off]` (with virtual address `rip`).
///
/// Returns `Some((inst, byte_len))` where `1 <= byte_len <= 15`, or `None` if the opcode
/// is unmodeled, a hardware trap (`ud2` / `int3`), has an illegal `lock` prefix, or is truncated.
#[verifier::rlimit(45)]
pub fn decode_x86_64(code: &[u8], off: usize, rip: u64) -> (res: Option<(X86Inst, usize)>)
    requires
        off <= code@.len(),
    ensures
        res == spec_decode_x86_64(code@, off as int, rip),
        res matches Some((_inst, len)) ==> 1 <= len && len <= 15 && off + len <= code@.len(),
{
    let clen = code.len();
    let mut pos = off;
    let mut has_66 = false;
    let mut has_f2 = false;
    let mut has_f3 = false;
    let mut has_lock = false;
    let mut pcount: usize = 0;
    let mut keep_scanning = true;

    while keep_scanning && pcount < 15 && pos < clen
        invariant
            clen == code@.len(),
            off <= pos <= clen,
            pcount <= 15,
            pos - off == pcount,
            keep_scanning ==>
                spec_scan_prefixes(code@, pos as int, (15 - pcount) as nat, has_66, has_f2, has_f3, has_lock)
                    == spec_scan_prefixes(code@, off as int, 15, false, false, false, false),
            !keep_scanning ==>
                (pos as int, has_66, has_f2, has_f3, has_lock)
                    == spec_scan_prefixes(code@, off as int, 15, false, false, false, false),
        decreases 15 - pcount + (if keep_scanning { 1int } else { 0int }),
    {
        let b = code[pos];
        if b == 0x66 {
            has_66 = true;
            pos += 1;
            pcount += 1;
        } else if b == 0xf0 {
            has_lock = true;
            pos += 1;
            pcount += 1;
        } else if b == 0xf2 {
            has_f2 = true;
            pos += 1;
            pcount += 1;
        } else if b == 0xf3 {
            has_f3 = true;
            pos += 1;
            pcount += 1;
        } else if b == 0x2e || b == 0x3e {
            pos += 1;
            pcount += 1;
        } else {
            proof {
                assert(spec_scan_prefixes(code@, pos as int, (15 - pcount) as nat, has_66, has_f2, has_f3, has_lock)
                    == (pos as int, has_66, has_f2, has_f3, has_lock));
            }
            keep_scanning = false;
        }
    }
    proof {
        if keep_scanning {
            assert(spec_scan_prefixes(code@, pos as int, (15 - pcount) as nat, has_66, has_f2, has_f3, has_lock)
                == (pos as int, has_66, has_f2, has_f3, has_lock));
        }
    }

    if has_f2 || (has_lock && has_f3) {
        return None;
    }

    match decode_after_prefixes(code, off, pos, rip, has_66, has_f3) {
        None => None,
        Some((inst, len)) => {
            if !has_lock || inst_allows_lock_prefix(inst) {
                Some((inst, len))
            } else {
                None
            }
        }
    }
}

} // verus!
