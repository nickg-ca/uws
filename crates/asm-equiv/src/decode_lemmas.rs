//! Fast, parameterized Verus decoding lemmas over `uws_x86_ct::isa::decoder::spec_decode_x86_64`.
//!
//! Each lemma reveals only the minimal opaque decoder functions inside a scoped
//! `assert(...) by { ... }` block and matches an instruction purely from its exact
//! opcode bytes at `code[off..]`.

use vstd::prelude::*;

verus! {

use uws_x86_ct::isa::decoder::*;
use uws_x86_ct::isa::model::*;

pub open spec fn spec_is_prefix(b: u8) -> bool {
    b == 0x66u8 || b == 0xf0u8 || b == 0xf2u8 || b == 0xf3u8 || b == 0x2eu8 || b == 0x3eu8
}

pub open spec fn spec_rex_byte(w: bool, r: bool, x: bool, b: bool) -> u8 {
    (0x40u8
        + (if w { 8u8 } else { 0u8 })
        + (if r { 4u8 } else { 0u8 })
        + (if x { 2u8 } else { 0u8 })
        + (if b { 1u8 } else { 0u8 })) as u8
}

pub open spec fn spec_modrm_byte(mod_bits: u8, reg_f: u8, rm_low: u8) -> u8 {
    ((mod_bits % 4u8) * 64u8 + (reg_f % 8u8) * 8u8 + (rm_low % 8u8)) as u8
}

/// Helper: decode REX prefix byte into `(rex_w, rex_r, rex_x, rex_b)`.
proof fn lemma_rex_bits(w: bool, r: bool, x: bool, b: bool)
    ensures
        0x40u8 <= spec_rex_byte(w, r, x, b) && spec_rex_byte(w, r, x, b) <= 0x4fu8,
        ((spec_rex_byte(w, r, x, b) & 0x08u8) != 0u8) == w,
        ((spec_rex_byte(w, r, x, b) & 0x04u8) != 0u8) == r,
        ((spec_rex_byte(w, r, x, b) & 0x02u8) != 0u8) == x,
        ((spec_rex_byte(w, r, x, b) & 0x01u8) != 0u8) == b,
        !spec_is_prefix(spec_rex_byte(w, r, x, b)),
{
    let rex = spec_rex_byte(w, r, x, b);
    assert(0x40u8 <= rex && rex <= 0x4fu8
        && ((rex & 0x08u8) != 0u8) == w
        && ((rex & 0x04u8) != 0u8) == r
        && ((rex & 0x02u8) != 0u8) == x
        && ((rex & 0x01u8) != 0u8) == b) by (bit_vector)
        requires
            rex == (0x40u8
                + (if w { 8u8 } else { 0u8 })
                + (if r { 4u8 } else { 0u8 })
                + (if x { 2u8 } else { 0u8 })
                + (if b { 1u8 } else { 0u8 })) as u8;
}

/// Helper: decode `modrm` byte for `mod == 3` (register-register).
proof fn lemma_decode_modrm_reg_reg(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    rm_reg: u8,
)
    requires
        0 <= pos && pos + 1 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        rm_reg < 16u8,
        rex_r == (reg_f >= 8u8),
        rex_b == (rm_reg >= 8u8),
        code[pos] == spec_modrm_byte(3u8, reg_f, rm_reg),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((reg_f, (reg_f & 7u8), RegOrMem::Reg(rm_reg), (pos + 1) as usize)),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    assert(mb == 3u8 && ef == (reg_f & 7u8) && rf == reg_f && rr == rm_reg) by (bit_vector)
        requires
            reg_f < 16u8,
            rm_reg < 16u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (rm_reg >= 8u8),
            modrm == ((3u8 * 64u8 + (reg_f % 8u8) * 8u8 + (rm_reg % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 }));
    reveal(spec_decode_modrm);
}

/// Helper: decode `modrm` byte for `[base]` or `[base + disp8]` (`base & 7 != 4`).
proof fn lemma_decode_modrm_base_disp(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= pos && pos + (if use_disp8 { 2int } else { 1int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        use_disp8 || (base != 5u8 && base != 13u8),
        use_disp8 || disp == 0i8,
        rex_r == (reg_f >= 8u8),
        rex_b == (base >= 8u8),
        code[pos] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, reg_f, base),
        !use_disp8 || code[pos + 1] == (disp as u8),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
                (pos + (if use_disp8 { 2int } else { 1int })) as usize,
            )),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let rr = rl | (if rex_b { 8u8 } else { 0u8 });
    let exp_mb: u8 = if use_disp8 { 1u8 } else { 0u8 };
    assert((base & 7u8) != 4u8 && (use_disp8 || (base & 7u8) != 5u8)) by (bit_vector)
        requires
            base < 16u8,
            base != 4u8 && base != 12u8,
            use_disp8 || (base != 5u8 && base != 13u8);
    assert(mb == exp_mb && ef == (reg_f & 7u8) && rl == (base & 7u8) && rf == reg_f && rr == base) by (bit_vector)
        requires
            reg_f < 16u8,
            base < 16u8,
            exp_mb == 0u8 || exp_mb == 1u8,
            rex_r == (reg_f >= 8u8),
            rex_b == (base >= 8u8),
            modrm == (((exp_mb % 4u8) * 64u8 + (reg_f % 8u8) * 8u8 + (base % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 })),
            rr == (rl | (if rex_b { 8u8 } else { 0u8 }));
    if use_disp8 {
        assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector);
    }
    reveal(spec_decode_modrm);
}

/// Helper: decode `modrm` byte for `[rsp]` or `[rsp + disp8]` (SIB `0x24`).
proof fn lemma_decode_modrm_rsp_disp(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= pos && pos + (if use_disp8 { 3int } else { 2int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        rex_r == (reg_f >= 8u8),
        !rex_x,
        !rex_b,
        use_disp8 || disp == 0i8,
        code[pos] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, reg_f, 4u8),
        code[pos + 1] == 0x24u8,
        !use_disp8 || code[pos + 2] == (disp as u8),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((
                reg_f,
                (reg_f & 7u8),
                RegOrMem::Mem(MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
                (pos + (if use_disp8 { 3int } else { 2int })) as usize,
            )),
{
    let modrm = code[pos];
    let mb = (modrm >> 6u8) & 3u8;
    let ef = (modrm >> 3u8) & 7u8;
    let rl = modrm & 7u8;
    let rf = ef | (if rex_r { 8u8 } else { 0u8 });
    let exp_mb: u8 = if use_disp8 { 1u8 } else { 0u8 };
    assert(mb == exp_mb && ef == (reg_f & 7u8) && rl == 4u8 && rf == reg_f) by (bit_vector)
        requires
            reg_f < 16u8,
            exp_mb == 0u8 || exp_mb == 1u8,
            rex_r == (reg_f >= 8u8),
            modrm == (((exp_mb % 4u8) * 64u8 + (reg_f % 8u8) * 8u8 + (4u8 % 8u8)) as u8),
            mb == ((modrm >> 6u8) & 3u8),
            ef == ((modrm >> 3u8) & 7u8),
            rl == (modrm & 7u8),
            rf == (ef | (if rex_r { 8u8 } else { 0u8 }));
    assert(spec_read_u8(code, pos) == Some((modrm, (pos + 1) as usize)));
    assert(spec_read_u8(code, pos + 1) == Some((0x24u8, (pos + 2) as usize)));
    if use_disp8 {
        assert(spec_read_u8(code, pos + 2) == Some((disp as u8, (pos + 3) as usize)));
        assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector);
    }
    assert(((0x24u8 >> 6u8) & 3u8) == 0u8
        && ((0x24u8 >> 3u8) & 7u8) == 4u8
        && (0x24u8 & 7u8) == 4u8
        && (4u8 | 0u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((
            reg_f,
            (reg_f & 7u8),
            RegOrMem::Mem(MemAddr {
                base: Some(4u8),
                index: None,
                disp: disp as i64,
                rip_rel: false,
            }),
            (pos + (if use_disp8 { 3int } else { 2int })) as usize,
        ))) by {
        reveal(spec_decode_modrm);
    };
}

/// Bridge: if `code[off]` is not a prefix byte and `spec_decode_after_prefixes` yields `Some`,
/// then `spec_decode_x86_64` yields the exact same result.
pub proof fn lemma_decode_no_prefix(
    code: Seq<u8>,
    off: int,
    rip: u64,
    inst: X86Inst,
    len: usize,
)
    requires
        0 <= off < code.len(),
        code.len() <= usize::MAX as int,
        !spec_is_prefix(code[off]),
        spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len)),
    ensures
        spec_decode_x86_64(code, off, rip) == Some((inst, len)),
{
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false)
        == (off, false, false, false, false));
}

/// Single-byte or REX+1-byte `push r64` (`0x50..=0x57`, optional `0x41` prefix for `r8..r15`).
pub proof fn lemma_decode_push_r64(code: Seq<u8>, off: int, rip: u64, reg: u8)
    requires
        0 <= off && off + (if reg >= 8u8 { 2int } else { 1int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 16u8,
        if reg < 8u8 {
            code[off] == (0x50u8 + reg) as u8
        } else {
            code[off] == 0x41u8 && code[off + 1] == (0x50u8 + (reg - 8u8)) as u8
        },
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Push { src_op: Operand::Reg(reg) }, if reg >= 8u8 { 2usize } else { 1usize })),
{
    let len: usize = if reg >= 8u8 { 2usize } else { 1usize };
    let inst = X86Inst::Push { src_op: Operand::Reg(reg) };
    if reg >= 8u8 {
        assert(spec_rex_byte(false, false, false, true) == 0x41u8) by (bit_vector);
        lemma_rex_bits(false, false, false, true);
        let op1 = code[off + 1];
        assert(0x50u8 <= op1 && op1 <= 0x57u8 && (((op1 - 0x50u8) as u8) | 8u8) == reg) by (bit_vector)
            requires 8u8 <= reg && reg < 16u8, op1 == ((0x50u8 + (reg - 8u8)) as u8);
    } else {
        let op1 = code[off];
        assert(0x50u8 <= op1 && op1 <= 0x57u8 && (((op1 - 0x50u8) as u8) | 0u8) == reg) by (bit_vector)
            requires reg < 8u8, op1 == ((0x50u8 + reg) as u8);
    }
    assert(spec_alu_op_from_code(6u8) == AluOp::Xor) by {
        assert((6u8 & 7u8) == 6u8) by (bit_vector);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// Single-byte or REX+1-byte `pop r64` (`0x58..=0x5f`, optional `0x41` prefix for `r8..r15`).
pub proof fn lemma_decode_pop_r64(code: Seq<u8>, off: int, rip: u64, reg: u8)
    requires
        0 <= off && off + (if reg >= 8u8 { 2int } else { 1int }) <= code.len(),
        code.len() <= usize::MAX as int,
        reg < 16u8,
        if reg < 8u8 {
            code[off] == (0x58u8 + reg) as u8
        } else {
            code[off] == 0x41u8 && code[off + 1] == (0x58u8 + (reg - 8u8)) as u8
        },
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Pop { dst_reg: reg }, if reg >= 8u8 { 2usize } else { 1usize })),
{
    let len: usize = if reg >= 8u8 { 2usize } else { 1usize };
    let inst = X86Inst::Pop { dst_reg: reg };
    if reg >= 8u8 {
        assert(spec_rex_byte(false, false, false, true) == 0x41u8) by (bit_vector);
        lemma_rex_bits(false, false, false, true);
        let op1 = code[off + 1];
        assert(0x58u8 <= op1 && op1 <= 0x5fu8 && (((op1 - 0x58u8) as u8) | 8u8) == reg) by (bit_vector)
            requires 8u8 <= reg && reg < 16u8, op1 == ((0x58u8 + (reg - 8u8)) as u8);
    } else {
        let op1 = code[off];
        assert(0x58u8 <= op1 && op1 <= 0x5fu8 && (((op1 - 0x58u8) as u8) | 0u8) == reg) by (bit_vector)
            requires reg < 8u8, op1 == ((0x58u8 + reg) as u8);
    }
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// Near `ret` (`0xc3`).
pub proof fn lemma_decode_ret(code: Seq<u8>, off: int, rip: u64)
    requires
        0 <= off && off + 1 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xc3u8,
    ensures
        spec_decode_x86_64(code, off, rip) == Some((X86Inst::Ret, 1usize)),
{
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false)
        == Some((X86Inst::Ret, 1usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
        reveal(spec_decode_primary_c0_ff);
    };
    lemma_decode_no_prefix(code, off, rip, X86Inst::Ret, 1usize);
}

/// `mov dst, src` (64-bit, opcode `0x89`).
pub proof fn lemma_decode_mov_rr64(code: Seq<u8>, off: int, rip: u64, dst: u8, src: u8)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        code[off] == spec_rex_byte(true, src >= 8u8, false, dst >= 8u8),
        code[off + 1] == 0x89u8,
        code[off + 2] == spec_modrm_byte(3u8, src, dst),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Reg(src),
            }, 3usize)),
{
    lemma_rex_bits(true, src >= 8u8, false, dst >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 2, src >= 8u8, false, dst >= 8u8, src, dst);
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Reg(src),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 3usize);
}

/// `mov dst, [base]` / `mov dst, [base + disp8]` (64-bit, opcode `0x8b`, `base & 7 != 4`).
pub proof fn lemma_decode_mov_rm64_base_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    base: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 4int } else { 3int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        use_disp8 || (base != 5u8 && base != 13u8),
        use_disp8 || disp == 0i8,
        code[off] == spec_rex_byte(true, dst >= 8u8, false, base >= 8u8),
        code[off + 1] == 0x8bu8,
        code[off + 2] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, dst, base),
        !use_disp8 || code[off + 3] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Mem(MemAddr {
                    base: Some(base),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
            }, if use_disp8 { 4usize } else { 3usize })),
{
    let len: usize = if use_disp8 { 4usize } else { 3usize };
    lemma_rex_bits(true, dst >= 8u8, false, base >= 8u8);
    lemma_decode_modrm_base_disp(code, off + 2, dst >= 8u8, false, base >= 8u8, dst, base, disp, use_disp8);
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Mem(MemAddr {
            base: Some(base),
            index: None,
            disp: disp as i64,
            rip_rel: false,
        }),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// `mov dst, [rsp]` / `mov dst, [rsp + disp8]` (64-bit, opcode `0x8b`, SIB `0x24`).
pub proof fn lemma_decode_mov_rm64_rsp_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 5int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        use_disp8 || disp == 0i8,
        code[off] == spec_rex_byte(true, dst >= 8u8, false, false),
        code[off + 1] == 0x8bu8,
        code[off + 2] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, dst, 4u8),
        code[off + 3] == 0x24u8,
        !use_disp8 || code[off + 4] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Mem(MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
            }, if use_disp8 { 5usize } else { 4usize })),
{
    let len: usize = if use_disp8 { 5usize } else { 4usize };
    lemma_rex_bits(true, dst >= 8u8, false, false);
    lemma_decode_modrm_rsp_disp(code, off + 2, dst >= 8u8, false, false, dst, disp, use_disp8);
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Mem(MemAddr {
            base: Some(4u8),
            index: None,
            disp: disp as i64,
            rip_rel: false,
        }),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// `mov [base], src` / `mov [base + disp8], src` (64-bit, opcode `0x89`, `base & 7 != 4`).
pub proof fn lemma_decode_mov_mr64_base_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    base: u8,
    disp: i8,
    src: u8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 4int } else { 3int }) <= code.len(),
        code.len() <= usize::MAX as int,
        src < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        use_disp8 || (base != 5u8 && base != 13u8),
        use_disp8 || disp == 0i8,
        code[off] == spec_rex_byte(true, src >= 8u8, false, base >= 8u8),
        code[off + 1] == 0x89u8,
        code[off + 2] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, src, base),
        !use_disp8 || code[off + 3] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
                src_op: Operand::Reg(src),
            }, if use_disp8 { 4usize } else { 3usize })),
{
    let len: usize = if use_disp8 { 4usize } else { 3usize };
    lemma_rex_bits(true, src >= 8u8, false, base >= 8u8);
    lemma_decode_modrm_base_disp(code, off + 2, src >= 8u8, false, base >= 8u8, src, base, disp, use_disp8);
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Mem(MemAddr {
            base: Some(base),
            index: None,
            disp: disp as i64,
            rip_rel: false,
        }),
        src_op: Operand::Reg(src),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// `mov [rsp], src` / `mov [rsp + disp8], src` (64-bit, opcode `0x89`, SIB `0x24`).
pub proof fn lemma_decode_mov_mr64_rsp_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    disp: i8,
    src: u8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 5int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        src < 16u8,
        use_disp8 || disp == 0i8,
        code[off] == spec_rex_byte(true, src >= 8u8, false, false),
        code[off + 1] == 0x89u8,
        code[off + 2] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, src, 4u8),
        code[off + 3] == 0x24u8,
        !use_disp8 || code[off + 4] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Mem(MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
                src_op: Operand::Reg(src),
            }, if use_disp8 { 5usize } else { 4usize })),
{
    let len: usize = if use_disp8 { 5usize } else { 4usize };
    lemma_rex_bits(true, src >= 8u8, false, false);
    lemma_decode_modrm_rsp_disp(code, off + 2, src >= 8u8, false, false, src, disp, use_disp8);
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Mem(MemAddr {
            base: Some(4u8),
            index: None,
            disp: disp as i64,
            rip_rel: false,
        }),
        src_op: Operand::Reg(src),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// Helper: prove `spec_read_u32_le(code, pos) == Some((imm32, pos + 4))` from 4 concrete bytes.
pub proof fn lemma_read_u32_le_bytes(
    code: Seq<u8>,
    pos: int,
    b0: u8,
    b1: u8,
    b2: u8,
    b3: u8,
    imm32: u32,
)
    requires
        0 <= pos && pos + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        code[pos] == b0,
        code[pos + 1] == b1,
        code[pos + 2] == b2,
        code[pos + 3] == b3,
        imm32 as nat == (b0 as nat) + (b1 as nat) * 256nat + (b2 as nat) * 65536nat + (b3 as nat) * 16777216nat,
    ensures
        spec_read_u32_le(code, pos) == Some((imm32, (pos + 4) as usize)),
{
    assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) as nat
        == (b0 as nat) + (b1 as nat) * 256nat + (b2 as nat) * 65536nat + (b3 as nat) * 16777216nat)
        by (bit_vector);
}

/// Helper: prove `spec_read_u64_le(code, pos) == Some((imm64, pos + 8))` from 8 concrete bytes.
pub proof fn lemma_read_u64_le_bytes(
    code: Seq<u8>,
    pos: int,
    b0: u8,
    b1: u8,
    b2: u8,
    b3: u8,
    b4: u8,
    b5: u8,
    b6: u8,
    b7: u8,
    imm64: u64,
)
    requires
        0 <= pos && pos + 8 <= code.len(),
        code.len() <= usize::MAX as int,
        code[pos] == b0,
        code[pos + 1] == b1,
        code[pos + 2] == b2,
        code[pos + 3] == b3,
        code[pos + 4] == b4,
        code[pos + 5] == b5,
        code[pos + 6] == b6,
        code[pos + 7] == b7,
        imm64 == spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7),
    ensures
        spec_read_u64_le(code, pos) == Some((imm64, (pos + 8) as usize)),
{
    let lo = ((b0 as u64)
        | ((b1 as u64) << 8u64)
        | ((b2 as u64) << 16u64)
        | ((b3 as u64) << 24u64)) as u64;
    let hi = ((b4 as u64)
        | ((b5 as u64) << 8u64)
        | ((b6 as u64) << 16u64)
        | ((b7 as u64) << 24u64)) as u64;
    assert((lo | (hi << 32u64)) == (
        (b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64)
    )) by (bit_vector)
        requires
            lo == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)),
            hi == ((b4 as u64) | ((b5 as u64) << 8u64) | ((b6 as u64) << 16u64) | ((b7 as u64) << 24u64));
    assert(spec_read_u64_le(code, pos) == Some((imm64, (pos + 8) as usize)));
}

/// `mov r32, imm32` (zero-extends to 64 bits; opcode `0xb8..=0xbf`, optional `0x41` for `r8..r15`).
pub proof fn lemma_decode_mov_ri32(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    imm32: u32,
)
    requires
        0 <= off && off + (if dst >= 8u8 { 6int } else { 5int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        if dst < 8u8 {
            code[off] == (0xb8u8 + dst) as u8
                && spec_read_u32_le(code, off + 1) == Some((imm32, (off + 5) as usize))
        } else {
            code[off] == 0x41u8
                && code[off + 1] == (0xb8u8 + (dst - 8u8)) as u8
                && spec_read_u32_le(code, off + 2) == Some((imm32, (off + 6) as usize))
        },
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W32,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(imm32 as u64),
            }, if dst >= 8u8 { 6usize } else { 5usize })),
{
    let len: usize = if dst >= 8u8 { 6usize } else { 5usize };
    if dst >= 8u8 {
        assert(spec_rex_byte(false, false, false, true) == 0x41u8) by (bit_vector);
        lemma_rex_bits(false, false, false, true);
        let op1 = code[off + 1];
        assert(0xb8u8 <= op1 && op1 <= 0xbfu8 && (((op1 - 0xb8u8) as u8) | 8u8) == dst) by (bit_vector)
            requires 8u8 <= dst && dst < 16u8, op1 == ((0xb8u8 + (dst - 8u8)) as u8);
    } else {
        let op1 = code[off];
        assert(0xb8u8 <= op1 && op1 <= 0xbfu8 && (((op1 - 0xb8u8) as u8) | 0u8) == dst) by (bit_vector)
            requires dst < 8u8, op1 == ((0xb8u8 + dst) as u8);
    }
    let inst = X86Inst::Mov {
        width: Width::W32,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Imm(imm32 as u64),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// `movabs r64, imm64` (opcode `0x48/0x49 0xb8..=0xbf imm64`).
pub proof fn lemma_decode_mov_abs_ri64(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    imm64: u64,
)
    requires
        0 <= off && off + 10 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == (0xb8u8 + (dst % 8u8)) as u8,
        spec_read_u64_le(code, off + 2) == Some((imm64, (off + 10) as usize)),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(imm64),
            }, 10usize)),
{
    let rex_b = dst >= 8u8;
    lemma_rex_bits(true, false, false, rex_b);
    let op = code[off + 1];
    assert(0xb8u8 <= op && op <= 0xbfu8
        && (((op - 0xb8u8) as u8) | (if rex_b { 8u8 } else { 0u8 })) == dst) by (bit_vector)
        requires
            dst < 16u8,
            rex_b == (dst >= 8u8),
            op == (0xb8u8 + (dst % 8u8)) as u8;
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Imm(imm64),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 10usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 10usize);
}

/// Generic 64-bit register-register `AluBin`.
pub proof fn lemma_decode_alu_rr64(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op_byte: u8,
    bin_op: AluOp,
    dst: u8,
    src: u8,
)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        (op_byte == 0x01u8 && bin_op == AluOp::Add)
            || (op_byte == 0x11u8 && bin_op == AluOp::Adc)
            || (op_byte == 0x09u8 && bin_op == AluOp::Or)
            || (op_byte == 0x19u8 && bin_op == AluOp::Sbb)
            || (op_byte == 0x21u8 && bin_op == AluOp::And)
            || (op_byte == 0x29u8 && bin_op == AluOp::Sub)
            || (op_byte == 0x31u8 && bin_op == AluOp::Xor)
            || (op_byte == 0x39u8 && bin_op == AluOp::Cmp)
            || (op_byte == 0x85u8 && bin_op == AluOp::Test),
        code[off] == spec_rex_byte(true, src >= 8u8, false, dst >= 8u8),
        code[off + 1] == op_byte,
        code[off + 2] == spec_modrm_byte(3u8, src, dst),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Reg(src),
            }, 3usize)),
{
    lemma_rex_bits(true, src >= 8u8, false, dst >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 2, src >= 8u8, false, dst >= 8u8, src, dst);
    let inst = X86Inst::AluBin {
        bin_op,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Reg(src),
    };
    if op_byte == 0x85u8 {
        assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 3usize))) by {
            reveal(spec_decode_after_prefixes);
        };
    } else {
        assert(op_byte <= 0x3du8 && (op_byte & 7u8) == 1u8) by (bit_vector)
            requires op_byte == 0x01u8 || op_byte == 0x11u8 || op_byte == 0x09u8
                || op_byte == 0x19u8 || op_byte == 0x21u8 || op_byte == 0x29u8
                || op_byte == 0x31u8 || op_byte == 0x39u8;
        assert(spec_alu_op_from_code(op_byte >> 3u8) == bin_op) by {
            assert((0x01u8 >> 3u8) == 0u8 && (0x09u8 >> 3u8) == 1u8
                && (0x11u8 >> 3u8) == 2u8 && (0x19u8 >> 3u8) == 3u8
                && (0x21u8 >> 3u8) == 4u8 && (0x29u8 >> 3u8) == 5u8
                && (0x31u8 >> 3u8) == 6u8 && (0x39u8 >> 3u8) == 7u8
                && (0u8 & 7u8) == 0u8 && (1u8 & 7u8) == 1u8
                && (2u8 & 7u8) == 2u8 && (3u8 & 7u8) == 3u8
                && (4u8 & 7u8) == 4u8 && (5u8 & 7u8) == 5u8
                && (6u8 & 7u8) == 6u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
        };
        assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 3usize))) by {
            reveal(spec_decode_after_prefixes);
        };
    }
    lemma_decode_no_prefix(code, off, rip, inst, 3usize);
}

/// 32-bit `xor dst32, src32` (zero-extends to 64 bits; opcode `0x31`, optional REX `0x40..0x45`).
pub proof fn lemma_decode_xor_rr32(code: Seq<u8>, off: int, rip: u64, dst: u8, src: u8)
    requires
        0 <= off && off + (if dst >= 8u8 || src >= 8u8 { 3int } else { 2int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        if dst >= 8u8 || src >= 8u8 {
            code[off] == spec_rex_byte(false, src >= 8u8, false, dst >= 8u8)
                && code[off + 1] == 0x31u8
                && code[off + 2] == spec_modrm_byte(3u8, src, dst)
        } else {
            code[off] == 0x31u8
                && code[off + 1] == spec_modrm_byte(3u8, src, dst)
        },
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op: AluOp::Xor,
                width: Width::W32,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Reg(src),
            }, if dst >= 8u8 || src >= 8u8 { 3usize } else { 2usize })),
{
    let has_rex_b = dst >= 8u8 || src >= 8u8;
    let len: usize = if has_rex_b { 3usize } else { 2usize };
    let modrm_pos = if has_rex_b { off + 2 } else { off + 1 };
    if has_rex_b {
        lemma_rex_bits(false, src >= 8u8, false, dst >= 8u8);
    }
    lemma_decode_modrm_reg_reg(code, modrm_pos, src >= 8u8, false, dst >= 8u8, src, dst);
    let inst = X86Inst::AluBin {
        bin_op: AluOp::Xor,
        width: Width::W32,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Reg(src),
    };
    assert(0x31u8 <= 0x3du8 && (0x31u8 & 7u8) == 1u8 && (0x31u8 >> 3u8) == 6u8 && (6u8 & 7u8) == 6u8) by (bit_vector);
    assert(spec_alu_op_from_code(6u8) == AluOp::Xor);
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// 64-bit `AluBin r64, imm8` (opcode `0x83`, sign-extended `imm8`).
pub proof fn lemma_decode_alu_ri64_s8(
    code: Seq<u8>,
    off: int,
    rip: u64,
    ext_f: u8,
    bin_op: AluOp,
    dst: u8,
    imm8: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        ext_f < 8u8,
        bin_op == spec_alu_op_from_code(ext_f),
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0x83u8,
        code[off + 2] == spec_modrm_byte(3u8, ext_f, dst),
        code[off + 3] == imm8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(spec_sign_extend(imm8 as u64, Width::W8, Width::W64)),
            }, 4usize)),
{
    lemma_rex_bits(true, false, false, dst >= 8u8);
    assert((ext_f & 7u8) == ext_f) by (bit_vector)
        requires ext_f < 8u8;
    lemma_decode_modrm_reg_reg(code, off + 2, false, false, dst >= 8u8, ext_f, dst);
    let inst = X86Inst::AluBin {
        bin_op,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Imm(spec_sign_extend(imm8 as u64, Width::W8, Width::W64)),
    };
    assert(spec_read_u8(code, off + 3) == Some((imm8, (off + 4) as usize)));
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 4usize))) by {
        reveal(spec_decode_after_prefixes);
        assert(spec_op_width(true, false) == Width::W64);
        assert(spec_read_u8(code, off) == Some((code[off], (off + 1) as usize)));
        assert(spec_read_u8(code, off + 1) == Some((0x83u8, (off + 2) as usize)));
        assert(spec_finish_decode(inst, off, (off + 4) as usize, code.len() as int)
            == Some((inst, 4usize)));
    };
    lemma_decode_no_prefix(code, off, rip, inst, 4usize);
}

/// 64-bit `shl`/`shr r64, 1` (`0xd1`) or `shl`/`shr r64, imm8` (`0xc1`).
pub proof fn lemma_decode_shift_ri64(
    code: Seq<u8>,
    off: int,
    rip: u64,
    sh_op: ShiftOp,
    ext_f: u8,
    dst: u8,
    cnt: u8,
    is_one_short: bool,
)
    requires
        0 <= off && off + (if is_one_short { 3int } else { 4int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        (sh_op == ShiftOp::Shl && ext_f == 4u8) || (sh_op == ShiftOp::Shr && ext_f == 5u8),
        !is_one_short || cnt == 1u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == (if is_one_short { 0xd1u8 } else { 0xc1u8 }),
        code[off + 2] == spec_modrm_byte(3u8, ext_f, dst),
        is_one_short || code[off + 3] == cnt,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Shift {
                sh_op,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                count: ShiftCount::Imm(cnt),
            }, if is_one_short { 3usize } else { 4usize })),
{
    let len: usize = if is_one_short { 3usize } else { 4usize };
    lemma_rex_bits(true, false, false, dst >= 8u8);
    assert((ext_f & 7u8) == ext_f) by (bit_vector)
        requires ext_f < 8u8;
    lemma_decode_modrm_reg_reg(code, off + 2, false, false, dst >= 8u8, ext_f, dst);
    let inst = X86Inst::Shift {
        sh_op,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        count: ShiftCount::Imm(cnt),
    };
    assert((4u8 & 7u8) == 4u8 && (5u8 & 7u8) == 5u8) by (bit_vector);
    assert(spec_shift_op_from_ext(ext_f) == Some(sh_op));
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
        reveal(spec_decode_primary_c0_ff);
        assert(spec_op_width(true, false) == Width::W64);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// 64-bit `cmovcc dst, src` (`REX.W 0x0f (0x40|cc) ModRM`).
pub proof fn lemma_decode_cmovcc_rr64(
    code: Seq<u8>,
    off: int,
    rip: u64,
    cc: u8,
    dst: u8,
    src: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        cc < 16u8,
        dst < 16u8,
        src < 16u8,
        code[off] == spec_rex_byte(true, dst >= 8u8, false, src >= 8u8),
        code[off + 1] == 0x0fu8,
        code[off + 2] == (0x40u8 + cc) as u8,
        code[off + 3] == spec_modrm_byte(3u8, dst, src),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Cmovcc {
                cc,
                width: Width::W64,
                dst_reg: dst,
                src: RegOrMem::Reg(src),
            }, 4usize)),
{
    let op2 = code[off + 2];
    assert(0x40u8 <= op2 && op2 <= 0x4fu8 && (op2 & 0x0fu8) == cc) by (bit_vector)
        requires cc < 16u8, op2 == (0x40u8 + cc) as u8;
    lemma_rex_bits(true, dst >= 8u8, false, src >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 3, dst >= 8u8, false, src >= 8u8, dst, src);
    let inst = X86Inst::Cmovcc { cc, width: Width::W64, dst_reg: dst, src: RegOrMem::Reg(src) };
    assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 4usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_0f_escape);
        assert(spec_op_width(true, false) == Width::W64);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 4usize);
}

/// 64-bit `adcx dst, src` (`66 REX.W 0f 38 f6 ModRM`).
pub proof fn lemma_decode_adcx_rr64(code: Seq<u8>, off: int, rip: u64, dst: u8, src: u8)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        code[off] == 0x66u8,
        code[off + 1] == spec_rex_byte(true, dst >= 8u8, false, src >= 8u8),
        code[off + 2] == 0x0fu8,
        code[off + 3] == 0x38u8,
        code[off + 4] == 0xf6u8,
        code[off + 5] == spec_modrm_byte(3u8, dst, src),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Adcx {
                width: Width::W64,
                dst_reg: dst,
                src: RegOrMem::Reg(src),
            }, 6usize)),
{
    lemma_rex_bits(true, dst >= 8u8, false, src >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 5, dst >= 8u8, false, src >= 8u8, dst, src);
    let inst = X86Inst::Adcx { width: Width::W64, dst_reg: dst, src: RegOrMem::Reg(src) };
    assert(spec_scan_prefixes(code, off + 1, 14, true, false, false, false)
        == (off + 1, true, false, false, false));
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false)
        == (off + 1, true, false, false, false));
    assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
    assert(spec_read_u8(code, off + 2) == Some((0x0fu8, (off + 3) as usize)));
    assert(spec_read_u8(code, off + 3) == Some((0x38u8, (off + 4) as usize)));
    assert(spec_read_u8(code, off + 4) == Some((0xf6u8, (off + 5) as usize)));
    assert(spec_decode_0f_escape(code, off, (off + 3) as usize, rip, true, true, true, dst >= 8u8, false, src >= 8u8)
        == Some((inst, 6usize))) by {
        reveal(spec_decode_0f_escape);
    };
    assert(spec_decode_after_prefixes(code, off, off + 1, rip, true, false) == Some((inst, 6usize))) by {
        reveal(spec_decode_after_prefixes);
    };
}

/// 64-bit `adox dst, src` (`f3 REX.W 0f 38 f6 ModRM`).
pub proof fn lemma_decode_adox_rr64(code: Seq<u8>, off: int, rip: u64, dst: u8, src: u8)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        code[off] == 0xf3u8,
        code[off + 1] == spec_rex_byte(true, dst >= 8u8, false, src >= 8u8),
        code[off + 2] == 0x0fu8,
        code[off + 3] == 0x38u8,
        code[off + 4] == 0xf6u8,
        code[off + 5] == spec_modrm_byte(3u8, dst, src),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Adox {
                width: Width::W64,
                dst_reg: dst,
                src: RegOrMem::Reg(src),
            }, 6usize)),
{
    lemma_rex_bits(true, dst >= 8u8, false, src >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 5, dst >= 8u8, false, src >= 8u8, dst, src);
    let inst = X86Inst::Adox { width: Width::W64, dst_reg: dst, src: RegOrMem::Reg(src) };
    assert(spec_scan_prefixes(code, off + 1, 14, false, false, true, false)
        == (off + 1, false, false, true, false));
    assert(spec_scan_prefixes(code, off, 15, false, false, false, false)
        == (off + 1, false, false, true, false));
    assert(spec_decode_after_prefixes(code, off, off + 1, rip, false, true) == Some((inst, 6usize))) by {
        reveal(spec_decode_after_prefixes);
    };
}

/// 64-bit `mulx dst_hi, dst_lo, src_reg` (`c4 b1 b2 f6 ModRM`, map=2, pp=3, W=1, L=0).
pub proof fn lemma_decode_mulx_rr64(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst_hi: u8,
    dst_lo: u8,
    src: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst_hi < 16u8,
        dst_lo < 16u8,
        src < 16u8,
        code[off] == 0xc4u8,
        code[off + 1] == (0x42u8 + (if dst_hi >= 8u8 { 0u8 } else { 0x80u8 }) + (if src >= 8u8 { 0u8 } else { 0x20u8 })) as u8,
        code[off + 2] == (0x83u8 + (15u8 - dst_lo) * 8u8) as u8,
        code[off + 3] == 0xf6u8,
        code[off + 4] == spec_modrm_byte(3u8, dst_hi, src),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mulx {
                width: Width::W64,
                dst_hi,
                dst_lo,
                src: RegOrMem::Reg(src),
            }, 5usize)),
{
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    let vex_r = dst_hi >= 8u8;
    let vex_b = src >= 8u8;
    assert((b1 & 0x1fu8) == 2u8
        && ((b1 & 0x80u8) == 0u8) == vex_r
        && (b1 & 0x40u8) != 0u8
        && ((b1 & 0x20u8) == 0u8) == vex_b) by (bit_vector)
        requires
            vex_r == (dst_hi >= 8u8),
            vex_b == (src >= 8u8),
            b1 == (0x42u8 + (if dst_hi >= 8u8 { 0u8 } else { 0x80u8 }) + (if src >= 8u8 { 0u8 } else { 0x20u8 })) as u8;
    assert((b2 & 0x80u8) != 0u8
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == dst_lo
        && (b2 & 0x04u8) == 0u8
        && (b2 & 0x03u8) == 3u8) by (bit_vector)
        requires
            dst_lo < 16u8,
            b2 == (0x83u8 + (15u8 - dst_lo) * 8u8) as u8;
    lemma_decode_modrm_reg_reg(code, off + 4, vex_r, false, vex_b, dst_hi, src);
    let inst = X86Inst::Mulx { width: Width::W64, dst_hi, dst_lo, src: RegOrMem::Reg(src) };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 5usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_vex_inst);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 5usize);
}

/// 64-bit `mulx dst_hi, dst_lo, [rsp]` / `[rsp + disp8]`.
pub proof fn lemma_decode_mulx_rm64_rsp_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst_hi: u8,
    dst_lo: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 7int } else { 6int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst_hi < 16u8,
        dst_lo < 16u8,
        use_disp8 || disp == 0i8,
        code[off] == 0xc4u8,
        code[off + 1] == (0x62u8 + (if dst_hi >= 8u8 { 0u8 } else { 0x80u8 })) as u8,
        code[off + 2] == (0x83u8 + (15u8 - dst_lo) * 8u8) as u8,
        code[off + 3] == 0xf6u8,
        code[off + 4] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, dst_hi, 4u8),
        code[off + 5] == 0x24u8,
        !use_disp8 || code[off + 6] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mulx {
                width: Width::W64,
                dst_hi,
                dst_lo,
                src: RegOrMem::Mem(MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
            }, if use_disp8 { 7usize } else { 6usize })),
{
    let len: usize = if use_disp8 { 7usize } else { 6usize };
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    let vex_r = dst_hi >= 8u8;
    assert((b1 & 0x1fu8) == 2u8
        && ((b1 & 0x80u8) == 0u8) == vex_r
        && (b1 & 0x40u8) != 0u8
        && (b1 & 0x20u8) != 0u8) by (bit_vector)
        requires
            vex_r == (dst_hi >= 8u8),
            b1 == (0x62u8 + (if dst_hi >= 8u8 { 0u8 } else { 0x80u8 })) as u8;
    assert((b2 & 0x80u8) != 0u8
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == dst_lo
        && (b2 & 0x04u8) == 0u8
        && (b2 & 0x03u8) == 3u8) by (bit_vector)
        requires
            dst_lo < 16u8,
            b2 == (0x83u8 + (15u8 - dst_lo) * 8u8) as u8;
    lemma_decode_modrm_rsp_disp(code, off + 4, vex_r, false, false, dst_hi, disp, use_disp8);
    let inst = X86Inst::Mulx {
        width: Width::W64,
        dst_hi,
        dst_lo,
        src: RegOrMem::Mem(MemAddr {
            base: Some(4u8),
            index: None,
            disp: disp as i64,
            rip_rel: false,
        }),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_vex_inst);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// 64-bit `mulx dst_hi, dst_lo, [base]` / `[base + disp8]` (`base & 7 != 4`).
pub proof fn lemma_decode_mulx_rm64_base_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst_hi: u8,
    dst_lo: u8,
    base: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 6int } else { 5int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst_hi < 16u8,
        dst_lo < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        use_disp8 || (base != 5u8 && base != 13u8),
        use_disp8 || disp == 0i8,
        code[off] == 0xc4u8,
        code[off + 1] == (0x42u8 + (if dst_hi >= 8u8 { 0u8 } else { 0x80u8 }) + (if base >= 8u8 { 0u8 } else { 0x20u8 })) as u8,
        code[off + 2] == (0x83u8 + (15u8 - dst_lo) * 8u8) as u8,
        code[off + 3] == 0xf6u8,
        code[off + 4] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, dst_hi, base),
        !use_disp8 || code[off + 5] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mulx {
                width: Width::W64,
                dst_hi,
                dst_lo,
                src: RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
            }, if use_disp8 { 6usize } else { 5usize })),
{
    let len: usize = if use_disp8 { 6usize } else { 5usize };
    let b1 = code[off + 1];
    let b2 = code[off + 2];
    let vex_r = dst_hi >= 8u8;
    let vex_b = base >= 8u8;
    assert((b1 & 0x1fu8) == 2u8
        && ((b1 & 0x80u8) == 0u8) == vex_r
        && (b1 & 0x40u8) != 0u8
        && ((b1 & 0x20u8) == 0u8) == vex_b) by (bit_vector)
        requires
            vex_r == (dst_hi >= 8u8),
            vex_b == (base >= 8u8),
            b1 == (0x42u8 + (if dst_hi >= 8u8 { 0u8 } else { 0x80u8 }) + (if base >= 8u8 { 0u8 } else { 0x20u8 })) as u8;
    assert((b2 & 0x80u8) != 0u8
        && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == dst_lo
        && (b2 & 0x04u8) == 0u8
        && (b2 & 0x03u8) == 3u8) by (bit_vector)
        requires
            dst_lo < 16u8,
            b2 == (0x83u8 + (15u8 - dst_lo) * 8u8) as u8;
    lemma_decode_modrm_base_disp(code, off + 4, vex_r, false, vex_b, dst_hi, base, disp, use_disp8);
    let inst = X86Inst::Mulx {
        width: Width::W64,
        dst_hi,
        dst_lo,
        src: RegOrMem::Mem(MemAddr {
            base: Some(base),
            index: None,
            disp: disp as i64,
            rip_rel: false,
        }),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_vex_inst);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// Zero-overhead wrapper for `adc dst, 0` (`REX.W 0x83 /2 0x00`).
pub proof fn lemma_decode_adc_r64_zero(code: Seq<u8>, off: int, rip: u64, dst: u8)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0x83u8,
        code[off + 2] == spec_modrm_byte(3u8, 2u8, dst),
        code[off + 3] == 0x00u8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op: AluOp::Adc,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(0u64),
            }, 4usize)),
{
    assert(spec_sign_extend(0u64, Width::W8, Width::W64) == 0u64) by (bit_vector);
    assert((2u8 & 7u8) == 2u8) by (bit_vector);
    assert((0u64 & 0xffff_ffff_ffff_ffffu64) == 0u64) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, off, rip, 2u8, AluOp::Adc, dst, 0u8);
}

/// Zero-overhead wrapper for `add/sub r64, imm8` (`REX.W 0x83 /0|/5 imm8`, `imm8 < 128`).
pub proof fn lemma_decode_addsub_r64_imm8(
    code: Seq<u8>,
    off: int,
    rip: u64,
    ext_f: u8,
    op: AluOp,
    dst: u8,
    imm8: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        imm8 < 128u8,
        (ext_f == 0u8 && op == AluOp::Add) || (ext_f == 5u8 && op == AluOp::Sub),
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0x83u8,
        code[off + 2] == spec_modrm_byte(3u8, ext_f, dst),
        code[off + 3] == imm8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op: op,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(imm8 as u64),
            }, 4usize)),
{
    assert(spec_sign_extend(imm8 as u64, Width::W8, Width::W64) == (imm8 as u64)) by (bit_vector)
        requires imm8 < 128u8;
    assert((0u8 & 7u8) == 0u8 && (5u8 & 7u8) == 5u8) by (bit_vector);
    assert(((imm8 as u64) & 0xffff_ffff_ffff_ffffu64) == (imm8 as u64)) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, off, rip, ext_f, op, dst, imm8);
}

/// Zero-overhead wrapper for `sbb dst, 0` (`REX.W 0x83 /3 0x00`).
pub proof fn lemma_decode_sbb_r64_zero(code: Seq<u8>, off: int, rip: u64, dst: u8)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0x83u8,
        code[off + 2] == spec_modrm_byte(3u8, 3u8, dst),
        code[off + 3] == 0x00u8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op: AluOp::Sbb,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(0u64),
            }, 4usize)),
{
    assert(spec_sign_extend(0u64, Width::W8, Width::W64) == 0u64) by (bit_vector);
    assert((3u8 & 7u8) == 3u8) by (bit_vector);
    assert((0u64 & 0xffff_ffff_ffff_ffffu64) == 0u64) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, off, rip, 3u8, AluOp::Sbb, dst, 0u8);
}

/// 64-bit `alu dst, [base]` / `[base + disp8]` (`REX.W op modrm [disp8]`, `op in {0x03,0x0b,0x13,0x1b,0x23,0x2b,0x33,0x3b}`).
pub proof fn lemma_decode_alu_rm64_base_disp(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op_byte: u8,
    bin_op: AluOp,
    dst: u8,
    base: u8,
    disp: i8,
    use_disp8: bool,
)
    requires
        0 <= off && off + (if use_disp8 { 4int } else { 3int }) <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        base < 16u8,
        base != 4u8 && base != 12u8,
        use_disp8 || (base != 5u8 && base != 13u8),
        use_disp8 || disp == 0i8,
        (op_byte == 0x2bu8 && bin_op == AluOp::Sub)
            || (op_byte == 0x1bu8 && bin_op == AluOp::Sbb)
            || (op_byte == 0x03u8 && bin_op == AluOp::Add)
            || (op_byte == 0x13u8 && bin_op == AluOp::Adc),
        code[off] == spec_rex_byte(true, dst >= 8u8, false, base >= 8u8),
        code[off + 1] == op_byte,
        code[off + 2] == spec_modrm_byte(if use_disp8 { 1u8 } else { 0u8 }, dst, base),
        !use_disp8 || code[off + 3] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Mem(MemAddr {
                    base: Some(base),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
            }, if use_disp8 { 4usize } else { 3usize })),
{
    let len: usize = if use_disp8 { 4usize } else { 3usize };
    let rex_r = dst >= 8u8;
    let rex_b = base >= 8u8;
    lemma_rex_bits(true, rex_r, false, rex_b);
    lemma_decode_modrm_base_disp(code, off + 2, rex_r, false, rex_b, dst, base, disp, use_disp8);
    let inst = X86Inst::AluBin {
        bin_op,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Mem(MemAddr {
            base: Some(base),
            index: None,
            disp: disp as i64,
            rip_rel: false,
        }),
    };
    assert(op_byte <= 0x3du8 && (op_byte & 7u8) == 3u8) by (bit_vector)
        requires op_byte == 0x03u8 || op_byte == 0x13u8 || op_byte == 0x1bu8 || op_byte == 0x2bu8;
    assert(spec_alu_op_from_code(op_byte >> 3u8) == bin_op) by {
        assert((0x03u8 >> 3u8) == 0u8 && (0x13u8 >> 3u8) == 2u8
            && (0x1bu8 >> 3u8) == 3u8 && (0x2bu8 >> 3u8) == 5u8
            && (0u8 & 7u8) == 0u8 && (2u8 & 7u8) == 2u8
            && (3u8 & 7u8) == 3u8 && (5u8 & 7u8) == 5u8) by (bit_vector);
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, len))) by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, len);
}

/// Helper: decode `modrm + sib` for `mod == 0` with `base` and `index != 4` (`base & 7 != 5`).
proof fn lemma_decode_modrm_sib_mod0(
    code: Seq<u8>,
    pos: int,
    rex_r: bool,
    rex_x: bool,
    rex_b: bool,
    reg_f: u8,
    base: u8,
    idx: u8,
    sc_bits: u8,
    scale: u8,
)
    requires
        0 <= pos && pos + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        reg_f < 16u8,
        base < 16u8,
        idx < 16u8,
        idx != 4u8,
        (base & 7u8) != 5u8,
        rex_r == (reg_f >= 8u8),
        rex_x == (idx >= 8u8),
        rex_b == (base >= 8u8),
        (sc_bits == 0u8 && scale == 1u8)
            || (sc_bits == 1u8 && scale == 2u8)
            || (sc_bits == 2u8 && scale == 4u8)
            || (sc_bits == 3u8 && scale == 8u8),
        code[pos] == spec_modrm_byte(0u8, reg_f, 4u8),
        code[pos + 1] == spec_modrm_byte(sc_bits, idx, base),
    ensures
        spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
            == Some((
                reg_f,
                reg_f % 8u8,
                RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: Some((idx, scale)),
                    disp: 0i64,
                    rip_rel: false,
                }),
                (pos + 2) as usize,
            )),
{
    let modrm = code[pos];
    let sib = code[pos + 1];
    assert(((modrm >> 6u8) & 3u8) == 0u8 && ((modrm >> 3u8) & 7u8) == (reg_f % 8u8) && (modrm & 7u8) == 4u8)
        by (bit_vector)
        requires modrm == ((0u8 % 4u8) * 64u8 + (reg_f % 8u8) * 8u8 + (4u8 % 8u8)) as u8;
    assert(((sib >> 6u8) & 3u8) == sc_bits && ((sib >> 3u8) & 7u8) == (idx % 8u8) && (sib & 7u8) == (base % 8u8))
        by (bit_vector)
        requires sc_bits < 4u8, sib == ((sc_bits % 4u8) * 64u8 + (idx % 8u8) * 8u8 + (base % 8u8)) as u8;
    assert(((reg_f % 8u8) | (if rex_r { 8u8 } else { 0u8 })) == reg_f) by (bit_vector)
        requires reg_f < 16u8, rex_r == (reg_f >= 8u8);
    assert(((idx % 8u8) | (if rex_x { 8u8 } else { 0u8 })) == idx) by (bit_vector)
        requires idx < 16u8, rex_x == (idx >= 8u8);
    assert(((base % 8u8) | (if rex_b { 8u8 } else { 0u8 })) == base && (base % 8u8) != 5u8) by (bit_vector)
        requires base < 16u8, rex_b == (base >= 8u8), (base & 7u8) != 5u8;
    assert(spec_decode_modrm(code, pos, rex_r, rex_x, rex_b)
        == Some((
            reg_f,
            reg_f % 8u8,
            RegOrMem::Mem(MemAddr {
                base: Some(base),
                index: Some((idx, scale)),
                disp: 0i64,
                rip_rel: false,
            }),
            (pos + 2) as usize,
        ))) by {
        reveal(spec_decode_modrm);
    };
}

/// `mov dst, [rsp + disp32]` (64-bit, opcode `0x8b`, `mod=2`, SIB `0x24`).
pub proof fn lemma_decode_mov_rm64_rsp_disp32(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    disp: u32,
)
    requires
        0 <= off && off + 8 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        disp < 0x8000_0000u32,
        code[off] == spec_rex_byte(true, dst >= 8u8, false, false),
        code[off + 1] == 0x8bu8,
        code[off + 2] == spec_modrm_byte(2u8, dst, 4u8),
        code[off + 3] == 0x24u8,
        code[off + 4] == (disp & 0xffu32) as u8,
        code[off + 5] == ((disp >> 8u32) & 0xffu32) as u8,
        code[off + 6] == ((disp >> 16u32) & 0xffu32) as u8,
        code[off + 7] == ((disp >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Mem(MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
            }, 8usize)),
{
    let rex_r = dst >= 8u8;
    lemma_rex_bits(true, rex_r, false, false);
    let db0 = code[off + 4]; let db1 = code[off + 5]; let db2 = code[off + 6]; let db3 = code[off + 7];
    assert(disp as nat == (db0 as nat) + (db1 as nat) * 256nat
        + (db2 as nat) * 65536nat + (db3 as nat) * 16777216nat) by (bit_vector)
        requires
            db0 == (disp & 0xffu32) as u8,
            db1 == ((disp >> 8u32) & 0xffu32) as u8,
            db2 == ((disp >> 16u32) & 0xffu32) as u8,
            db3 == ((disp >> 24u32) & 0xffu32) as u8;
    lemma_read_u32_le_bytes(code, off + 4, db0, db1, db2, db3, disp);
    assert(spec_sext_u32_to_i64(disp) == disp as i64) by (bit_vector)
        requires disp < 0x8000_0000u32;
    let modrm = code[off + 2];
    assert(((modrm >> 6u8) & 3u8) == 2u8 && ((modrm >> 3u8) & 7u8) == (dst % 8u8) && (modrm & 7u8) == 4u8)
        by (bit_vector)
        requires modrm == ((2u8 % 4u8) * 64u8 + (dst % 8u8) * 8u8 + (4u8 % 8u8)) as u8;
    assert(((dst % 8u8) | (if rex_r { 8u8 } else { 0u8 })) == dst) by (bit_vector)
        requires dst < 16u8, rex_r == (dst >= 8u8);
    assert(((0x24u8 >> 3u8) & 7u8) == 4u8 && (0x24u8 & 7u8) == 4u8 && (4u8 | 0u8) == 4u8) by (bit_vector);
    assert(spec_decode_modrm(code, off + 2, rex_r, false, false)
        == Some((
            dst,
            dst % 8u8,
            RegOrMem::Mem(MemAddr { base: Some(4u8), index: None, disp: disp as i64, rip_rel: false }),
            (off + 8) as usize,
        ))) by {
        reveal(spec_decode_modrm);
    };
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Mem(MemAddr { base: Some(4u8), index: None, disp: disp as i64, rip_rel: false }),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 8usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 8usize);
}

/// `lea dst, [base + idx*4]` (64-bit, `mod=0`, `sc=2`, `idx != 4`, `base & 7 != 5`).
pub proof fn lemma_decode_lea_r64_sib_x4(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    base: u8,
    idx: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        base < 16u8,
        idx < 16u8,
        idx != 4u8,
        (base & 7u8) != 5u8,
        code[off] == spec_rex_byte(true, dst >= 8u8, idx >= 8u8, base >= 8u8),
        code[off + 1] == 0x8du8,
        code[off + 2] == spec_modrm_byte(0u8, dst, 4u8),
        code[off + 3] == spec_modrm_byte(2u8, idx, base),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Lea {
                width: Width::W64,
                dst_reg: dst,
                addr: MemAddr {
                    base: Some(base),
                    index: Some((idx, 4u8)),
                    disp: 0i64,
                    rip_rel: false,
                },
            }, 4usize)),
{
    lemma_rex_bits(true, dst >= 8u8, idx >= 8u8, base >= 8u8);
    lemma_decode_modrm_sib_mod0(code, off + 2, dst >= 8u8, idx >= 8u8, base >= 8u8, dst, base, idx, 2u8, 4u8);
    let inst = X86Inst::Lea {
        width: Width::W64,
        dst_reg: dst,
        addr: MemAddr { base: Some(base), index: Some((idx, 4u8)), disp: 0i64, rip_rel: false },
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 4usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 4usize);
}

/// `mul src` (64-bit unsigned one-op multiply, `REX.W 0xf7 /4`).
pub proof fn lemma_decode_mul_r64(code: Seq<u8>, off: int, rip: u64, src: u8)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        src < 16u8,
        code[off] == spec_rex_byte(true, false, false, src >= 8u8),
        code[off + 1] == 0xf7u8,
        code[off + 2] == spec_modrm_byte(3u8, 4u8, src),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mul {
                signed: false,
                width: Width::W64,
                form: MulForm::OneOp { src: RegOrMem::Reg(src) },
            }, 3usize)),
{
    lemma_rex_bits(true, false, false, src >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 2, false, false, src >= 8u8, 4u8, src);
    let inst = X86Inst::Mul { signed: false, width: Width::W64, form: MulForm::OneOp { src: RegOrMem::Reg(src) } };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
        reveal(spec_decode_primary_c0_ff);
        reveal(spec_decode_primary_e0_ff);
        reveal(spec_finish_decode);
        assert(spec_op_width(true, false) == Width::W64);
        assert((4u8 & 7u8) == 4u8) by (bit_vector);
        assert((off + 2) as usize as int == off + 2);
        assert(((off + 3) as usize as int) - off == 3 && ((off + 3) as usize as int) <= code.len());
        assert(spec_decode_primary_e0_ff(code, off, 0xf7u8, (off + 2) as usize, rip, false, true, true, false, false, src >= 8u8)
            == Some((inst, 3usize)));
        assert(spec_decode_primary_c0_ff(code, off, 0xf7u8, (off + 2) as usize, rip, false, true, true, false, false, src >= 8u8)
            == Some((inst, 3usize)));
        assert(spec_decode_primary_high(code, off, 0xf7u8, (off + 2) as usize, rip, false, true, true, false, false, src >= 8u8)
            == Some((inst, 3usize)));
    };
    lemma_decode_no_prefix(code, off, rip, inst, 3usize);
}

/// `shrd dst, src, imm8` (64-bit, `REX.W 0x0f 0xac modrm imm8`).
pub proof fn lemma_decode_shrd_rri64(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    src: u8,
    imm8: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        code[off] == spec_rex_byte(true, src >= 8u8, false, dst >= 8u8),
        code[off + 1] == 0x0fu8,
        code[off + 2] == 0xacu8,
        code[off + 3] == spec_modrm_byte(3u8, src, dst),
        code[off + 4] == imm8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::DoubleShift {
                left: false,
                width: Width::W64,
                dst: RegOrMem::Reg(dst),
                src_reg: src,
                count: ShiftCount::Imm(imm8),
            }, 5usize)),
{
    lemma_rex_bits(true, src >= 8u8, false, dst >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 3, src >= 8u8, false, dst >= 8u8, src, dst);
    let inst = X86Inst::DoubleShift {
        left: false,
        width: Width::W64,
        dst: RegOrMem::Reg(dst),
        src_reg: src,
        count: ShiftCount::Imm(imm8),
    };
    assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 5usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_0f_escape);
        assert(spec_op_width(true, false) == Width::W64);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 5usize);
}

/// `inc dst` (64-bit, `REX.W 0xff /0`).
pub proof fn lemma_decode_inc_r64(code: Seq<u8>, off: int, rip: u64, dst: u8)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0xffu8,
        code[off + 2] == spec_modrm_byte(3u8, 0u8, dst),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluUnary {
                un_op: UnaryOp::Inc,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
            }, 3usize)),
{
    lemma_rex_bits(true, false, false, dst >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 2, false, false, dst >= 8u8, 0u8, dst);
    let inst = X86Inst::AluUnary { un_op: UnaryOp::Inc, width: Width::W64, has_rex: true, dst: RegOrMem::Reg(dst) };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
        reveal(spec_decode_primary_c0_ff);
        reveal(spec_decode_primary_e0_ff);
        reveal(spec_finish_decode);
        assert(spec_op_width(true, false) == Width::W64);
        assert((0u8 & 7u8) == 0u8) by (bit_vector);
        assert((off + 2) as usize as int == off + 2);
        assert(((off + 3) as usize as int) - off == 3 && ((off + 3) as usize as int) <= code.len());
        assert(spec_decode_primary_e0_ff(code, off, 0xffu8, (off + 2) as usize, rip, false, true, true, false, false, dst >= 8u8)
            == Some((inst, 3usize)));
        assert(spec_decode_primary_c0_ff(code, off, 0xffu8, (off + 2) as usize, rip, false, true, true, false, false, dst >= 8u8)
            == Some((inst, 3usize)));
        assert(spec_decode_primary_high(code, off, 0xffu8, (off + 2) as usize, rip, false, true, true, false, false, dst >= 8u8)
            == Some((inst, 3usize)));
    };
    lemma_decode_no_prefix(code, off, rip, inst, 3usize);
}

/// `movzx dst32, BYTE PTR [base + idx*1]` (`0x0f 0xb6`, `mod=0`, `sc=0`, `idx != 4`, `base & 7 != 5`).
pub proof fn lemma_decode_movzx_r32_m8_sib(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    base: u8,
    idx: u8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        base < 16u8,
        idx < 16u8,
        idx != 4u8,
        (base & 7u8) != 5u8,
        code[off] == spec_rex_byte(false, dst >= 8u8, idx >= 8u8, base >= 8u8),
        code[off + 1] == 0x0fu8,
        code[off + 2] == 0xb6u8,
        code[off + 3] == spec_modrm_byte(0u8, dst, 4u8),
        code[off + 4] == spec_modrm_byte(0u8, idx, base),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Movzx {
                dst_width: Width::W32,
                src_width: Width::W8,
                src_has_rex: true,
                dst_reg: dst,
                src: RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: Some((idx, 1u8)),
                    disp: 0i64,
                    rip_rel: false,
                }),
            }, 5usize)),
{
    lemma_rex_bits(false, dst >= 8u8, idx >= 8u8, base >= 8u8);
    lemma_decode_modrm_sib_mod0(code, off + 3, dst >= 8u8, idx >= 8u8, base >= 8u8, dst, base, idx, 0u8, 1u8);
    let inst = X86Inst::Movzx {
        dst_width: Width::W32,
        src_width: Width::W8,
        src_has_rex: true,
        dst_reg: dst,
        src: RegOrMem::Mem(MemAddr { base: Some(base), index: Some((idx, 1u8)), disp: 0i64, rip_rel: false }),
    };
    assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 5usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_0f_escape);
        reveal(spec_decode_0f_b0_ff);
        assert(spec_op_width(false, false) == Width::W32);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 5usize);
}

/// `mov BYTE PTR [base + idx*1], src8` (no REX, `0x88`, `mod=0`, `sc=0`, `src < 4`, `idx != 4`, `base < 8`, `base != 5`).
pub proof fn lemma_decode_mov_m8_sib_r8_norex(
    code: Seq<u8>,
    off: int,
    rip: u64,
    src: u8,
    base: u8,
    idx: u8,
)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        src < 4u8,
        base < 8u8,
        base != 5u8,
        idx < 8u8,
        idx != 4u8,
        code[off] == 0x88u8,
        code[off + 1] == spec_modrm_byte(0u8, src, 4u8),
        code[off + 2] == spec_modrm_byte(0u8, idx, base),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W8,
                has_rex: false,
                dst: RegOrMem::Mem(MemAddr {
                    base: Some(base),
                    index: Some((idx, 1u8)),
                    disp: 0i64,
                    rip_rel: false,
                }),
                src_op: Operand::Reg(src),
            }, 3usize)),
{
    assert((base & 7u8) != 5u8) by (bit_vector) requires base < 8u8, base != 5u8;
    lemma_decode_modrm_sib_mod0(code, off + 1, false, false, false, src, base, idx, 0u8, 1u8);
    let inst = X86Inst::Mov {
        width: Width::W8,
        has_rex: false,
        dst: RegOrMem::Mem(MemAddr { base: Some(base), index: Some((idx, 1u8)), disp: 0i64, rip_rel: false }),
        src_op: Operand::Reg(src),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 3usize);
}

/// `and r32, imm32` (no REX, `0x81 /4 imm32`, `dst < 8`).
pub proof fn lemma_decode_and_r32_imm32_norex(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    imm: u32,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 8u8,
        code[off] == 0x81u8,
        code[off + 1] == spec_modrm_byte(3u8, 4u8, dst),
        code[off + 2] == (imm & 0xffu32) as u8,
        code[off + 3] == ((imm >> 8u32) & 0xffu32) as u8,
        code[off + 4] == ((imm >> 16u32) & 0xffu32) as u8,
        code[off + 5] == ((imm >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op: AluOp::And,
                width: Width::W32,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(imm as u64),
            }, 6usize)),
{
    lemma_decode_modrm_reg_reg(code, off + 1, false, false, false, 4u8, dst);
    let ib0 = code[off + 2]; let ib1 = code[off + 3]; let ib2 = code[off + 4]; let ib3 = code[off + 5];
    assert(imm as nat == (ib0 as nat) + (ib1 as nat) * 256nat
        + (ib2 as nat) * 65536nat + (ib3 as nat) * 16777216nat) by (bit_vector)
        requires
            ib0 == (imm & 0xffu32) as u8,
            ib1 == ((imm >> 8u32) & 0xffu32) as u8,
            ib2 == ((imm >> 16u32) & 0xffu32) as u8,
            ib3 == ((imm >> 24u32) & 0xffu32) as u8;
    lemma_read_u32_le_bytes(code, off + 2, ib0, ib1, ib2, ib3, imm);
    assert((4u8 & 7u8) == 4u8) by (bit_vector);
    let inst = X86Inst::AluBin {
        bin_op: AluOp::And,
        width: Width::W32,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Imm(imm as u64),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 6usize))) by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 6usize);
}

/// `cmp r64, imm8` (`REX.W 0x83 /7 imm8`, `imm8 < 128`).
pub proof fn lemma_decode_cmp_r64_imm8(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    imm8: u8,
)
    requires
        0 <= off && off + 4 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        imm8 < 128u8,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0x83u8,
        code[off + 2] == spec_modrm_byte(3u8, 7u8, dst),
        code[off + 3] == imm8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op: AluOp::Cmp,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(imm8 as u64),
            }, 4usize)),
{
    assert(spec_sign_extend(imm8 as u64, Width::W8, Width::W64) == (imm8 as u64)) by (bit_vector)
        requires imm8 < 128u8;
    assert((7u8 & 7u8) == 7u8) by (bit_vector);
    assert(((imm8 as u64) & 0xffff_ffff_ffff_ffffu64) == (imm8 as u64)) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, off, rip, 7u8, AluOp::Cmp, dst, imm8);
}

/// `test dst, src` (64-bit, `REX.W 0x85 modrm`).
pub proof fn lemma_decode_test_rr64(code: Seq<u8>, off: int, rip: u64, dst: u8, src: u8)
    requires
        0 <= off && off + 3 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        src < 16u8,
        code[off] == spec_rex_byte(true, src >= 8u8, false, dst >= 8u8),
        code[off + 1] == 0x85u8,
        code[off + 2] == spec_modrm_byte(3u8, src, dst),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op: AluOp::Test,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Reg(src),
            }, 3usize)),
{
    lemma_rex_bits(true, src >= 8u8, false, dst >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 2, src >= 8u8, false, dst >= 8u8, src, dst);
    let inst = X86Inst::AluBin {
        bin_op: AluOp::Test,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Reg(src),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 3usize))) by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 3usize);
}

/// `jcc rel8` (`0x70..0x7f rel8`).
pub proof fn lemma_decode_jcc_rel8(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op: u8,
    rel8: u8,
)
    requires
        0 <= off && off + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        0x70u8 <= op && op <= 0x7fu8,
        code[off] == op,
        code[off + 1] == rel8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Jcc {
                cc: op & 0xfu8,
                target: rip.wrapping_add(2u64).wrapping_add(spec_sext_u8_to_u64(rel8)),
            }, 2usize)),
{
    let inst = X86Inst::Jcc {
        cc: op & 0xfu8,
        target: rip.wrapping_add(2u64).wrapping_add(spec_sext_u8_to_u64(rel8)),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 2usize))) by {
        reveal(spec_decode_after_prefixes);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 2usize);
}

/// `jcc rel32` (`0x0f 0x80..0x8f rel32`).
pub proof fn lemma_decode_jcc_rel32(
    code: Seq<u8>,
    off: int,
    rip: u64,
    op2: u8,
    rel32: u32,
)
    requires
        0 <= off && off + 6 <= code.len(),
        code.len() <= usize::MAX as int,
        0x80u8 <= op2 && op2 <= 0x8fu8,
        code[off] == 0x0fu8,
        code[off + 1] == op2,
        code[off + 2] == (rel32 & 0xffu32) as u8,
        code[off + 3] == ((rel32 >> 8u32) & 0xffu32) as u8,
        code[off + 4] == ((rel32 >> 16u32) & 0xffu32) as u8,
        code[off + 5] == ((rel32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Jcc {
                cc: op2 & 0xfu8,
                target: rip.wrapping_add(6u64).wrapping_add(spec_sext_u32_to_u64(rel32)),
            }, 6usize)),
{
    let rb0 = code[off + 2]; let rb1 = code[off + 3]; let rb2 = code[off + 4]; let rb3 = code[off + 5];
    assert(rel32 as nat == (rb0 as nat) + (rb1 as nat) * 256nat
        + (rb2 as nat) * 65536nat + (rb3 as nat) * 16777216nat) by (bit_vector)
        requires
            rb0 == (rel32 & 0xffu32) as u8,
            rb1 == ((rel32 >> 8u32) & 0xffu32) as u8,
            rb2 == ((rel32 >> 16u32) & 0xffu32) as u8,
            rb3 == ((rel32 >> 24u32) & 0xffu32) as u8;
    lemma_read_u32_le_bytes(code, off + 2, rb0, rb1, rb2, rb3, rel32);
    let inst = X86Inst::Jcc {
        cc: op2 & 0xfu8,
        target: rip.wrapping_add(6u64).wrapping_add(spec_sext_u32_to_u64(rel32)),
    };
    assert((0x0fu8 & 7u8) == 7u8) by (bit_vector);
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 6usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_0f_escape);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 6usize);
}

/// `jmp rel8` (`0xeb rel8`).
pub proof fn lemma_decode_jmp_rel8(code: Seq<u8>, off: int, rip: u64, rel8: u8)
    requires
        0 <= off && off + 2 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xebu8,
        code[off + 1] == rel8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Jmp {
                target: rip.wrapping_add(2u64).wrapping_add(spec_sext_u8_to_u64(rel8)),
            }, 2usize)),
{
    let inst = X86Inst::Jmp {
        target: rip.wrapping_add(2u64).wrapping_add(spec_sext_u8_to_u64(rel8)),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 2usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
        reveal(spec_decode_primary_c0_ff);
        reveal(spec_decode_primary_e0_ff);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 2usize);
}

/// `jmp rel32` (`0xe9 rel32`).
pub proof fn lemma_decode_jmp_rel32(code: Seq<u8>, off: int, rip: u64, rel32: u32)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        code[off] == 0xe9u8,
        code[off + 1] == (rel32 & 0xffu32) as u8,
        code[off + 2] == ((rel32 >> 8u32) & 0xffu32) as u8,
        code[off + 3] == ((rel32 >> 16u32) & 0xffu32) as u8,
        code[off + 4] == ((rel32 >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Jmp {
                target: rip.wrapping_add(5u64).wrapping_add(spec_sext_u32_to_u64(rel32)),
            }, 5usize)),
{
    let jb0 = code[off + 1]; let jb1 = code[off + 2]; let jb2 = code[off + 3]; let jb3 = code[off + 4];
    assert(rel32 as nat == (jb0 as nat) + (jb1 as nat) * 256nat
        + (jb2 as nat) * 65536nat + (jb3 as nat) * 16777216nat) by (bit_vector)
        requires
            jb0 == (rel32 & 0xffu32) as u8,
            jb1 == ((rel32 >> 8u32) & 0xffu32) as u8,
            jb2 == ((rel32 >> 16u32) & 0xffu32) as u8,
            jb3 == ((rel32 >> 24u32) & 0xffu32) as u8;
    lemma_read_u32_le_bytes(code, off + 1, jb0, jb1, jb2, jb3, rel32);
    let inst = X86Inst::Jmp {
        target: rip.wrapping_add(5u64).wrapping_add(spec_sext_u32_to_u64(rel32)),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 5usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
        reveal(spec_decode_primary_c0_ff);
        reveal(spec_decode_primary_e0_ff);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 5usize);
}

/// `add dst, [rsp + disp8]` (64-bit, `REX.W 0x03 modrm 0x24 disp8`).
pub proof fn lemma_decode_add_rm64_rsp_disp8(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    disp: i8,
)
    requires
        0 <= off && off + 5 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        code[off] == spec_rex_byte(true, dst >= 8u8, false, false),
        code[off + 1] == 0x03u8,
        code[off + 2] == spec_modrm_byte(1u8, dst, 4u8),
        code[off + 3] == 0x24u8,
        code[off + 4] == (disp as u8),
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::AluBin {
                bin_op: AluOp::Add,
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Mem(MemAddr {
                    base: Some(4u8),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                }),
            }, 5usize)),
{
    lemma_rex_bits(true, dst >= 8u8, false, false);
    lemma_decode_modrm_rsp_disp(code, off + 2, dst >= 8u8, false, false, dst, disp, true);
    assert((0x03u8 >> 3u8) == 0u8 && (0x03u8 & 7u8) == 3u8 && (0u8 & 7u8) == 0u8) by (bit_vector);
    let inst = X86Inst::AluBin {
        bin_op: AluOp::Add,
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Mem(MemAddr { base: Some(4u8), index: None, disp: disp as i64, rip_rel: false }),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 5usize))) by {
        reveal(spec_decode_after_prefixes);
        assert(spec_alu_op_from_code(0u8) == AluOp::Add);
        assert(spec_op_width(true, false) == Width::W64);
    };
    lemma_decode_no_prefix(code, off, rip, inst, 5usize);
}

/// `mov r64, imm32` (sign-extended, `REX.W 0xc7 /0 imm32`, `imm32 < 0x8000_0000`).
pub proof fn lemma_decode_mov_r64_imm32_c7(
    code: Seq<u8>,
    off: int,
    rip: u64,
    dst: u8,
    imm: u32,
)
    requires
        0 <= off && off + 7 <= code.len(),
        code.len() <= usize::MAX as int,
        dst < 16u8,
        imm < 0x8000_0000u32,
        code[off] == spec_rex_byte(true, false, false, dst >= 8u8),
        code[off + 1] == 0xc7u8,
        code[off + 2] == spec_modrm_byte(3u8, 0u8, dst),
        code[off + 3] == (imm & 0xffu32) as u8,
        code[off + 4] == ((imm >> 8u32) & 0xffu32) as u8,
        code[off + 5] == ((imm >> 16u32) & 0xffu32) as u8,
        code[off + 6] == ((imm >> 24u32) & 0xffu32) as u8,
    ensures
        spec_decode_x86_64(code, off, rip)
            == Some((X86Inst::Mov {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(dst),
                src_op: Operand::Imm(imm as u64),
            }, 7usize)),
{
    lemma_rex_bits(true, false, false, dst >= 8u8);
    lemma_decode_modrm_reg_reg(code, off + 2, false, false, dst >= 8u8, 0u8, dst);
    let b0 = code[off + 3]; let b1 = code[off + 4]; let b2 = code[off + 5]; let b3 = code[off + 6];
    assert(imm as nat == (b0 as nat) + (b1 as nat) * 256nat
        + (b2 as nat) * 65536nat + (b3 as nat) * 16777216nat) by (bit_vector)
        requires
            b0 == (imm & 0xffu32) as u8,
            b1 == ((imm >> 8u32) & 0xffu32) as u8,
            b2 == ((imm >> 16u32) & 0xffu32) as u8,
            b3 == ((imm >> 24u32) & 0xffu32) as u8;
    lemma_read_u32_le_bytes(code, off + 3, b0, b1, b2, b3, imm);
    assert(spec_sext_u32_to_u64(imm) == imm as u64) by (bit_vector) requires imm < 0x8000_0000u32;
    assert((0u8 & 7u8) == 0u8) by (bit_vector);
    let inst = X86Inst::Mov {
        width: Width::W64,
        has_rex: true,
        dst: RegOrMem::Reg(dst),
        src_op: Operand::Imm(imm as u64),
    };
    assert(spec_decode_after_prefixes(code, off, off, rip, false, false) == Some((inst, 7usize))) by {
        reveal(spec_decode_after_prefixes);
        reveal(spec_decode_primary_high);
        reveal(spec_decode_primary_c0_ff);
        reveal(spec_finish_decode);
        assert(spec_op_width(true, false) == Width::W64);
        assert((off + 2) as usize as int == off + 2);
        assert((off + 3) as usize as int == off + 3);
        assert(((off + 7) as usize as int) - off == 7 && ((off + 7) as usize as int) <= code.len());
    };
    lemma_decode_no_prefix(code, off, rip, inst, 7usize);
}

} // verus!
