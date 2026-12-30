//! Formal concrete `x86_64` instruction semantics (`eval_inst_spec`),
//! relational constant-time abstract semantics (`spec_step_inst_ct`),
//! and Verus machine-checked non-interference theorems:
//! - [`lemma_step_ct_noninterference`]: single-step constant-time soundness
//! - [`lemma_trace_ct_noninterference`]: whole-trace constant-time soundness

use crate::isa::model::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Helper Specs & Lemmas for Operands, Byte-wise Masking, & Byte-Aligned Shifts
// ============================================================================

pub open spec fn spec_width_u8(w: Width) -> u8 {
    match w {
        Width::W8 => 1u8,
        Width::W16 => 2u8,
        Width::W32 => 4u8,
        Width::W64 => 8u8,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DstLoc {
    RegLoc(u8),
    MemLoc(u64),
}

pub open spec fn spec_resolve_rm_concrete(
    s: SpecConcreteState,
    rm: RegOrMem,
    w: Width,
    fallthrough: u64,
) -> Option<(DstLoc, Option<(u64, u8)>)> {
    match rm {
        RegOrMem::Reg(r) => if r < 16u8 { Some((DstLoc::RegLoc(r), None)) } else { None },
        RegOrMem::Mem(addr) => match spec_eval_addr_concrete(s, addr, fallthrough) {
            Some(ea) => Some((DstLoc::MemLoc(ea), Some((ea, spec_width_u8(w))))),
            None => None,
        },
    }
}

pub open spec fn spec_resolve_rm_ct(
    rel: SpecRelState,
    rm: RegOrMem,
    w: Width,
    fallthrough: u64,
) -> Option<(DstLoc, Option<(u64, u8)>)> {
    match rm {
        RegOrMem::Reg(r) => if r < 16u8 { Some((DstLoc::RegLoc(r), None)) } else { None },
        RegOrMem::Mem(addr) => match spec_eval_addr_ct(rel, addr, fallthrough) {
            Some(ea) => Some((DstLoc::MemLoc(ea), Some((ea, spec_width_u8(w))))),
            None => None,
        },
    }
}

pub open spec fn spec_read_loc_concrete(
    s: SpecConcreteState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
) -> Option<u64> {
    match loc {
        DstLoc::RegLoc(r) => if r < 16u8 { Some(spec_read_reg_concrete(s.regs, r, w, has_rex)) } else { None },
        DstLoc::MemLoc(ea) => spec_read_mem_concrete(s, ea, w),
    }
}

pub open spec fn spec_read_loc_ct(
    rel: SpecRelState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
) -> Option<SecWord> {
    match loc {
        DstLoc::RegLoc(r) => if r < 16u8 { Some(spec_read_reg_rel(rel.regs, r, w, has_rex)) } else { None },
        DstLoc::MemLoc(ea) => spec_read_mem_rel(rel, ea, w),
    }
}

#[verifier::opaque]
pub open spec fn spec_write_loc_concrete(
    s: SpecConcreteState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
    val: u64,
    flags: ArchFlags,
    next_rip: u64,
) -> Option<SpecConcreteState> {
    match loc {
        DstLoc::RegLoc(r) => if r < 16u8 {
            Some(SpecConcreteState {
                regs: spec_write_reg_concrete(s.regs, r, w, has_rex, val),
                flags,
                rip: next_rip,
                ..s
            })
        } else {
            None
        },
        DstLoc::MemLoc(ea) => match spec_write_mem_concrete(s, ea, w, val) {
            Some(m) => Some(SpecConcreteState {
                flags,
                rip: next_rip,
                mem: m,
                ..s
            }),
            None => None,
        },
    }
}

#[verifier::opaque]
pub open spec fn spec_write_loc_ct(
    rel: SpecRelState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
    sw: SecWord,
    flags: RelFlags,
    next_rip: u64,
) -> Option<SpecRelState> {
    match loc {
        DstLoc::RegLoc(r) => if r < 16u8 {
            Some(SpecRelState {
                regs: spec_write_reg_rel(rel.regs, r, w, has_rex, sw),
                flags,
                rip: next_rip,
                ..rel
            })
        } else {
            None
        },
        DstLoc::MemLoc(ea) => match spec_write_mem_rel(rel, ea, w, sw) {
            Some(m) => Some(SpecRelState {
                flags,
                rip: next_rip,
                mem: m,
                ..rel
            }),
            None => None,
        },
    }
}

pub open spec fn spec_read_operand_concrete(
    s: SpecConcreteState,
    op: Operand,
    w: Width,
    has_rex: bool,
    fallthrough: u64,
) -> Option<(u64, Option<(u64, u8)>)> {
    match op {
        Operand::Imm(imm) => Some((imm & spec_width_mask(w), None)),
        Operand::Reg(r) => if r < 16u8 {
            Some((spec_read_reg_concrete(s.regs, r, w, has_rex), None))
        } else {
            None
        },
        Operand::Mem(addr) => match spec_eval_addr_concrete(s, addr, fallthrough) {
            Some(ea) => match spec_read_mem_concrete(s, ea, w) {
                Some(v) => Some((v, Some((ea, spec_width_u8(w))))),
                None => None,
            },
            None => None,
        },
    }
}

pub open spec fn spec_read_operand_ct(
    rel: SpecRelState,
    op: Operand,
    w: Width,
    has_rex: bool,
    fallthrough: u64,
) -> Option<(SecWord, Option<(u64, u8)>)> {
    match op {
        Operand::Imm(imm) => Some((spec_word_from_public(imm & spec_width_mask(w)), None)),
        Operand::Reg(r) => if r < 16u8 {
            Some((spec_read_reg_rel(rel.regs, r, w, has_rex), None))
        } else {
            None
        },
        Operand::Mem(addr) => match spec_eval_addr_ct(rel, addr, fallthrough) {
            Some(ea) => match spec_read_mem_rel(rel, ea, w) {
                Some(sw) => Some((sw, Some((ea, spec_width_u8(w))))),
                None => None,
            },
            None => None,
        },
    }
}

pub open spec fn spec_flags_from_public(f: ArchFlags) -> RelFlags {
    RelFlags {
        cf: SecBit::Public(f.cf),
        pf: SecBit::Public(f.pf),
        af: SecBit::Public(f.af),
        zf: SecBit::Public(f.zf),
        sf: SecBit::Public(f.sf),
        of: SecBit::Public(f.of),
        df: SecBit::Public(f.df),
    }
}

pub open spec fn spec_flags_taint_arith(df: SecBit) -> RelFlags {
    RelFlags {
        cf: SecBit::Secret,
        pf: SecBit::Secret,
        af: SecBit::Secret,
        zf: SecBit::Secret,
        sf: SecBit::Secret,
        of: SecBit::Secret,
        df,
    }
}

pub open spec fn spec_flags_taint_logic(df: SecBit) -> RelFlags {
    RelFlags {
        cf: SecBit::Public(false),
        pf: SecBit::Secret,
        af: SecBit::Secret,
        zf: SecBit::Secret,
        sf: SecBit::Secret,
        of: SecBit::Public(false),
        df,
    }
}

pub open spec fn spec_and_sec_byte(a: SecByte, b: SecByte) -> SecByte {
    match (a, b) {
        (SecByte::Public(0u8), _) => SecByte::Public(0u8),
        (_, SecByte::Public(0u8)) => SecByte::Public(0u8),
        (SecByte::Public(va), SecByte::Public(vb)) => SecByte::Public(va & vb),
        (SecByte::Public(0xffu8), x) => x,
        (x, SecByte::Public(0xffu8)) => x,
        _ => SecByte::Secret,
    }
}

pub open spec fn spec_or_sec_byte(a: SecByte, b: SecByte) -> SecByte {
    match (a, b) {
        (SecByte::Public(0xffu8), _) => SecByte::Public(0xffu8),
        (_, SecByte::Public(0xffu8)) => SecByte::Public(0xffu8),
        (SecByte::Public(va), SecByte::Public(vb)) => SecByte::Public(va | vb),
        (SecByte::Public(0u8), x) => x,
        (x, SecByte::Public(0u8)) => x,
        _ => SecByte::Secret,
    }
}

pub fn and_sec_byte(a: SecByte, b: SecByte) -> (r: SecByte)
    ensures r == spec_and_sec_byte(a, b),
{
    match (a, b) {
        (SecByte::Public(0), _) => SecByte::Public(0),
        (_, SecByte::Public(0)) => SecByte::Public(0),
        (SecByte::Public(va), SecByte::Public(vb)) => SecByte::Public(va & vb),
        (SecByte::Public(0xff), x) => x,
        (x, SecByte::Public(0xff)) => x,
        _ => SecByte::Secret,
    }
}

pub fn or_sec_byte(a: SecByte, b: SecByte) -> (r: SecByte)
    ensures r == spec_or_sec_byte(a, b),
{
    match (a, b) {
        (SecByte::Public(0xff), _) => SecByte::Public(0xff),
        (_, SecByte::Public(0xff)) => SecByte::Public(0xff),
        (SecByte::Public(va), SecByte::Public(vb)) => SecByte::Public(va | vb),
        (SecByte::Public(0), x) => x,
        (x, SecByte::Public(0)) => x,
        _ => SecByte::Secret,
    }
}

pub open spec fn spec_and_sec_word(a: SecWord, b: SecWord) -> SecWord {
    SecWord {
        bytes: [
            spec_and_sec_byte(a.bytes[0], b.bytes[0]),
            spec_and_sec_byte(a.bytes[1], b.bytes[1]),
            spec_and_sec_byte(a.bytes[2], b.bytes[2]),
            spec_and_sec_byte(a.bytes[3], b.bytes[3]),
            spec_and_sec_byte(a.bytes[4], b.bytes[4]),
            spec_and_sec_byte(a.bytes[5], b.bytes[5]),
            spec_and_sec_byte(a.bytes[6], b.bytes[6]),
            spec_and_sec_byte(a.bytes[7], b.bytes[7]),
        ],
    }
}

pub open spec fn spec_or_sec_word(a: SecWord, b: SecWord) -> SecWord {
    SecWord {
        bytes: [
            spec_or_sec_byte(a.bytes[0], b.bytes[0]),
            spec_or_sec_byte(a.bytes[1], b.bytes[1]),
            spec_or_sec_byte(a.bytes[2], b.bytes[2]),
            spec_or_sec_byte(a.bytes[3], b.bytes[3]),
            spec_or_sec_byte(a.bytes[4], b.bytes[4]),
            spec_or_sec_byte(a.bytes[5], b.bytes[5]),
            spec_or_sec_byte(a.bytes[6], b.bytes[6]),
            spec_or_sec_byte(a.bytes[7], b.bytes[7]),
        ],
    }
}

pub proof fn lemma_bitwise_word_sound(
    sw_a: SecWord,
    sw_b: SecWord,
    env: Seq<u8>,
    va: u64,
    vb: u64,
    w: Width,
)
    requires
        spec_word_matches_concrete(sw_a, env, va, w),
        spec_word_matches_concrete(sw_b, env, vb, w),
    ensures
        spec_word_matches_concrete(spec_and_sec_word(sw_a, sw_b), env, (va & spec_width_mask(w)) & (vb & spec_width_mask(w)), w),
        spec_word_matches_concrete(spec_or_sec_word(sw_a, sw_b), env, (va & spec_width_mask(w)) | (vb & spec_width_mask(w)), w),
{
    let mask = spec_width_mask(w);
    assert forall|k: int| 0 <= k < w.spec_bytes() implies (
        sec_byte_matches(#[trigger] spec_and_sec_word(sw_a, sw_b).bytes[k], env, spec_extract_byte((va & mask) & (vb & mask), k))
        && sec_byte_matches(spec_or_sec_word(sw_a, sw_b).bytes[k], env, spec_extract_byte((va & mask) | (vb & mask), k))
    ) by {
        assert(sec_byte_matches(sw_a.bytes[k], env, spec_extract_byte(va, k)));
        assert(sec_byte_matches(sw_b.bytes[k], env, spec_extract_byte(vb, k)));
        let ca = spec_extract_byte(va, k);
        let cb = spec_extract_byte(vb, k);
        lemma_u8_and_zero_or_ff(ca);
        lemma_u8_and_zero_or_ff(cb);
        assert((ca & 0xffu8) == ca && (0xffu8 & ca) == ca && (ca | 0u8) == ca && (0u8 | ca) == ca) by (bit_vector);
        assert((cb & 0xffu8) == cb && (0xffu8 & cb) == cb && (cb | 0u8) == cb && (0u8 | cb) == cb) by (bit_vector);
        if k == 0 {
            assert(spec_extract_byte((va & mask) & (vb & mask), 0) == (ca & cb)
                && spec_extract_byte((va & mask) | (vb & mask), 0) == (ca | cb)) by (bit_vector)
                requires
                    mask == 0xffu64 || mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64,
                    ca == ((va & 0xffu64) as u8),
                    cb == ((vb & 0xffu64) as u8);
        } else if k == 1 {
            assert(spec_extract_byte((va & mask) & (vb & mask), 1) == (ca & cb)
                && spec_extract_byte((va & mask) | (vb & mask), 1) == (ca | cb)) by (bit_vector)
                requires
                    mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64,
                    ca == (((va >> 8u64) & 0xffu64) as u8),
                    cb == (((vb >> 8u64) & 0xffu64) as u8);
        } else if k == 2 {
            assert(spec_extract_byte((va & mask) & (vb & mask), 2) == (ca & cb)
                && spec_extract_byte((va & mask) | (vb & mask), 2) == (ca | cb)) by (bit_vector)
                requires
                    mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64,
                    ca == (((va >> 16u64) & 0xffu64) as u8),
                    cb == (((vb >> 16u64) & 0xffu64) as u8);
        } else if k == 3 {
            assert(spec_extract_byte((va & mask) & (vb & mask), 3) == (ca & cb)
                && spec_extract_byte((va & mask) | (vb & mask), 3) == (ca | cb)) by (bit_vector)
                requires
                    mask == 0xffff_ffffu64 || mask == 0xffff_ffff_ffff_ffffu64,
                    ca == (((va >> 24u64) & 0xffu64) as u8),
                    cb == (((vb >> 24u64) & 0xffu64) as u8);
        } else if k == 4 {
            assert(spec_extract_byte((va & mask) & (vb & mask), 4) == (ca & cb)
                && spec_extract_byte((va & mask) | (vb & mask), 4) == (ca | cb)) by (bit_vector)
                requires
                    mask == 0xffff_ffff_ffff_ffffu64,
                    ca == (((va >> 32u64) & 0xffu64) as u8),
                    cb == (((vb >> 32u64) & 0xffu64) as u8);
        } else if k == 5 {
            assert(spec_extract_byte((va & mask) & (vb & mask), 5) == (ca & cb)
                && spec_extract_byte((va & mask) | (vb & mask), 5) == (ca | cb)) by (bit_vector)
                requires
                    mask == 0xffff_ffff_ffff_ffffu64,
                    ca == (((va >> 40u64) & 0xffu64) as u8),
                    cb == (((vb >> 40u64) & 0xffu64) as u8);
        } else if k == 6 {
            assert(spec_extract_byte((va & mask) & (vb & mask), 6) == (ca & cb)
                && spec_extract_byte((va & mask) | (vb & mask), 6) == (ca | cb)) by (bit_vector)
                requires
                    mask == 0xffff_ffff_ffff_ffffu64,
                    ca == (((va >> 48u64) & 0xffu64) as u8),
                    cb == (((vb >> 48u64) & 0xffu64) as u8);
        } else {
            assert(spec_extract_byte((va & mask) & (vb & mask), 7) == (ca & cb)
                && spec_extract_byte((va & mask) | (vb & mask), 7) == (ca | cb)) by (bit_vector)
                requires
                    mask == 0xffff_ffff_ffff_ffffu64,
                    ca == (((va >> 56u64) & 0xffu64) as u8),
                    cb == (((vb >> 56u64) & 0xffu64) as u8);
        }
    };
}

pub open spec fn spec_bswap_concrete(w: Width, v: u64) -> u64 {
    match w {
        Width::W32 => spec_pack_u64(
            spec_extract_byte(v, 3),
            spec_extract_byte(v, 2),
            spec_extract_byte(v, 1),
            spec_extract_byte(v, 0),
            0, 0, 0, 0,
        ),
        _ => spec_pack_u64(
            spec_extract_byte(v, 7),
            spec_extract_byte(v, 6),
            spec_extract_byte(v, 5),
            spec_extract_byte(v, 4),
            spec_extract_byte(v, 3),
            spec_extract_byte(v, 2),
            spec_extract_byte(v, 1),
            spec_extract_byte(v, 0),
        ),
    }
}

pub open spec fn spec_bswap_rel(w: Width, sw: SecWord) -> SecWord {
    match w {
        Width::W32 => SecWord {
            bytes: [
                sw.bytes[3], sw.bytes[2], sw.bytes[1], sw.bytes[0],
                SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
            ],
        },
        _ => SecWord {
            bytes: [
                sw.bytes[7], sw.bytes[6], sw.bytes[5], sw.bytes[4],
                sw.bytes[3], sw.bytes[2], sw.bytes[1], sw.bytes[0],
            ],
        },
    }
}

pub open spec fn spec_cmov_merge_word(dst_sw: SecWord, src_sw: SecWord) -> SecWord {
    SecWord {
        bytes: [
            if dst_sw.bytes[0] == src_sw.bytes[0] { dst_sw.bytes[0] } else { SecByte::Secret },
            if dst_sw.bytes[1] == src_sw.bytes[1] { dst_sw.bytes[1] } else { SecByte::Secret },
            if dst_sw.bytes[2] == src_sw.bytes[2] { dst_sw.bytes[2] } else { SecByte::Secret },
            if dst_sw.bytes[3] == src_sw.bytes[3] { dst_sw.bytes[3] } else { SecByte::Secret },
            if dst_sw.bytes[4] == src_sw.bytes[4] { dst_sw.bytes[4] } else { SecByte::Secret },
            if dst_sw.bytes[5] == src_sw.bytes[5] { dst_sw.bytes[5] } else { SecByte::Secret },
            if dst_sw.bytes[6] == src_sw.bytes[6] { dst_sw.bytes[6] } else { SecByte::Secret },
            if dst_sw.bytes[7] == src_sw.bytes[7] { dst_sw.bytes[7] } else { SecByte::Secret },
        ],
    }
}

pub open spec fn spec_zero_extend_rel(sw: SecWord, src_w: Width) -> SecWord {
    SecWord {
        bytes: [
            sw.bytes[0],
            if src_w.spec_bytes() >= 2 { sw.bytes[1] } else { SecByte::Public(0) },
            if src_w.spec_bytes() >= 4 { sw.bytes[2] } else { SecByte::Public(0) },
            if src_w.spec_bytes() >= 4 { sw.bytes[3] } else { SecByte::Public(0) },
            if src_w.spec_bytes() >= 8 { sw.bytes[4] } else { SecByte::Public(0) },
            if src_w.spec_bytes() >= 8 { sw.bytes[5] } else { SecByte::Public(0) },
            if src_w.spec_bytes() >= 8 { sw.bytes[6] } else { SecByte::Public(0) },
            if src_w.spec_bytes() >= 8 { sw.bytes[7] } else { SecByte::Public(0) },
        ],
    }
}

pub open spec fn spec_addr_regs_valid(addr: MemAddr) -> bool {
    if addr.rip_rel {
        true
    } else {
        let b_ok = match addr.base {
            None => true,
            Some(b) => b < 16u8,
        };
        let i_ok = match addr.index {
            None => true,
            Some((ix, sc)) => ix < 16u8 && (sc == 1u8 || sc == 2u8 || sc == 4u8 || sc == 8u8),
        };
        b_ok && i_ok
    }
}

pub open spec fn spec_obs_base(rip: u64, next_rip: u64) -> SpecObs {
    SpecObs {
        rip,
        next_rip,
        mem_read: None,
        mem_write: None,
        dyn_shift: None,
        var_time_operands: None,
        rep_active: None,
        port_io: None,
        sink_write: None,
    }
}

pub open spec fn spec_width_from_u8_obs(len: u8) -> Option<Width> {
    if len == 1u8 {
        Some(Width::W8)
    } else if len == 2u8 {
        Some(Width::W16)
    } else if len == 4u8 {
        Some(Width::W32)
    } else if len == 8u8 {
        Some(Width::W64)
    } else {
        None
    }
}

pub open spec fn spec_post_mem_word_concrete(mem: Map<u64, u8>, ea: u64, w: Width) -> u64 {
    let b0 = mem[ea];
    let b1 = if w.spec_bytes() >= 2 { mem[(ea + 1) as u64] } else { 0u8 };
    let b2 = if w.spec_bytes() >= 4 { mem[(ea + 2) as u64] } else { 0u8 };
    let b3 = if w.spec_bytes() >= 4 { mem[(ea + 3) as u64] } else { 0u8 };
    let b4 = if w.spec_bytes() >= 8 { mem[(ea + 4) as u64] } else { 0u8 };
    let b5 = if w.spec_bytes() >= 8 { mem[(ea + 5) as u64] } else { 0u8 };
    let b6 = if w.spec_bytes() >= 8 { mem[(ea + 6) as u64] } else { 0u8 };
    let b7 = if w.spec_bytes() >= 8 { mem[(ea + 7) as u64] } else { 0u8 };
    spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)
}

pub open spec fn spec_post_mem_word_rel(mem: Map<u64, SecByte>, ea: u64, w: Width) -> SecWord {
    let b0 = mem[ea];
    let b1 = if w.spec_bytes() >= 2 { mem[(ea + 1) as u64] } else { SecByte::Public(0) };
    let b2 = if w.spec_bytes() >= 4 { mem[(ea + 2) as u64] } else { SecByte::Public(0) };
    let b3 = if w.spec_bytes() >= 4 { mem[(ea + 3) as u64] } else { SecByte::Public(0) };
    let b4 = if w.spec_bytes() >= 8 { mem[(ea + 4) as u64] } else { SecByte::Public(0) };
    let b5 = if w.spec_bytes() >= 8 { mem[(ea + 5) as u64] } else { SecByte::Public(0) };
    let b6 = if w.spec_bytes() >= 8 { mem[(ea + 6) as u64] } else { SecByte::Public(0) };
    let b7 = if w.spec_bytes() >= 8 { mem[(ea + 7) as u64] } else { SecByte::Public(0) };
    SecWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] }
}

pub open spec fn spec_attach_sink_obs_concrete(
    mem_sink: Map<u64, bool>,
    post_mem: Map<u64, u8>,
    obs: SpecObs,
) -> SpecObs {
    match obs.mem_write {
        Some((ea, len)) => match spec_width_from_u8_obs(len) {
            Some(w) => SpecObs {
                sink_write: spec_sink_write_obs(mem_sink, ea, w, spec_post_mem_word_concrete(post_mem, ea, w)),
                ..obs
            },
            None => obs,
        },
        None => obs,
    }
}

pub open spec fn spec_attach_sink_obs_rel(
    mem_sink: Map<u64, bool>,
    post_mem: Map<u64, SecByte>,
    obs: SpecObs,
) -> SpecObs {
    match obs.mem_write {
        Some((ea, len)) => match spec_width_from_u8_obs(len) {
            Some(w) => SpecObs {
                sink_write: spec_sink_write_obs_rel(mem_sink, ea, w, spec_post_mem_word_rel(post_mem, ea, w)),
                ..obs
            },
            None => obs,
        },
        None => obs,
    }
}

/// CPL0 64-bit maskable interrupt delivery at `hlt` (`s.if_flag == true` and `ext.irq_deliver == true`):
/// aligns `RSP` to `old_rsp & !0xf`, pushes the 5-quadword (`40`-byte) x86-64 interrupt frame
/// `[fallthrough, KERNEL_CS_SEL, packed_rflags, old_rsp, KERNEL_SS_SEL]` at `frame_rsp = aligned_rsp - 40`,
/// clears `if_flag = false`, sets `RSP = frame_rsp` and `RIP = s.irq_handler_rip` (`uws_irq_eoi_isr`).
pub open spec fn spec_deliver_hlt_interrupt(
    s: SpecConcreteState,
    fallthrough: u64,
) -> Option<(SpecConcreteState, SpecObs)> {
    let old_rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
    let aligned_rsp = old_rsp & !0xfu64;
    if aligned_rsp < 40u64 {
        None
    } else {
        let frame_rsp = sub(aligned_rsp, 40u64);
        if (frame_rsp as int) + 40 > (u64::MAX as int) + 1
            || (exists|k: int| 0 <= k < 40 && !#[trigger] s.mem_writable[(frame_rsp + k) as u64])
            || (exists|k: int| 0 <= k < 40 && #[trigger] s.mem_sink[(frame_rsp + k) as u64])
        {
            None
        } else {
            let rflags = spec_pack_rflags(s.flags, true);
            let s0 = SpecConcreteState { mem: spec_write_mem_concrete(s, frame_rsp, Width::W64, fallthrough).unwrap(), ..s };
            let s1 = SpecConcreteState { mem: spec_write_mem_concrete(s0, (frame_rsp + 8) as u64, Width::W64, KERNEL_CS_SEL).unwrap(), ..s0 };
            let s2 = SpecConcreteState { mem: spec_write_mem_concrete(s1, (frame_rsp + 16) as u64, Width::W64, rflags).unwrap(), ..s1 };
            let s3 = SpecConcreteState { mem: spec_write_mem_concrete(s2, (frame_rsp + 24) as u64, Width::W64, old_rsp).unwrap(), ..s2 };
            let m4 = spec_write_mem_concrete(s3, (frame_rsp + 32) as u64, Width::W64, KERNEL_SS_SEL).unwrap();
            let s_out = SpecConcreteState {
                regs: spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, frame_rsp),
                if_flag: false,
                rip: s.irq_handler_rip,
                mem: m4,
                ..s
            };
            let obs = SpecObs {
                mem_write: Some((frame_rsp, 40u8)),
                ..spec_obs_base(s.rip, s.irq_handler_rip)
            };
            Some((s_out, obs))
        }
    }
}

// ============================================================================
// Concrete Machine Step (`eval_inst_spec`)
// ============================================================================

#[verifier::opaque]
pub open spec fn eval_mov_basic_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Nop | X86Inst::Lfence => Some((
            SpecConcreteState { rip: fallthrough, ..s },
            spec_obs_base(curr_rip, fallthrough),
        )),
        X86Inst::Cld => Some((
            SpecConcreteState { flags: ArchFlags { df: false, ..s.flags }, rip: fallthrough, ..s },
            spec_obs_base(curr_rip, fallthrough),
        )),
        X86Inst::Std => Some((
            SpecConcreteState { flags: ArchFlags { df: true, ..s.flags }, rip: fallthrough, ..s },
            spec_obs_base(curr_rip, fallthrough),
        )),
        X86Inst::Cli => Some((
            SpecConcreteState { if_flag: false, rip: fallthrough, ..s },
            spec_obs_base(curr_rip, fallthrough),
        )),
        X86Inst::Sti => Some((
            SpecConcreteState { if_flag: true, rip: fallthrough, ..s },
            spec_obs_base(curr_rip, fallthrough),
        )),
        X86Inst::Mov { width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                None
            } else {
                match (
                    spec_resolve_rm_concrete(s, dst, width, fallthrough),
                    spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough),
                ) {
                    (Some((loc, mw)), Some((val, mr))) => match spec_write_loc_concrete(s, loc, width, has_rex, val, s.flags, fallthrough) {
                        Some(s2) => Some((s2, SpecObs { mem_read: mr, mem_write: mw, ..spec_obs_base(curr_rip, fallthrough) })),
                        None => None,
                    },
                    _ => None,
                }
            }
        }
        X86Inst::Movzx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16u8 || src_width.spec_bytes() >= dst_width.spec_bytes() {
                None
            } else {
                match spec_resolve_rm_concrete(s, src, src_width, fallthrough) {
                    Some((loc, mr)) => match spec_read_loc_concrete(s, loc, src_width, src_has_rex) {
                        Some(val) => {
                            let zval = val & spec_width_mask(src_width);
                            Some((
                                SpecConcreteState {
                                    regs: spec_write_reg_concrete(s.regs, dst_reg, dst_width, true, zval),
                                    rip: fallthrough,
                                    ..s
                                },
                                SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                            ))
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_sext_lea_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Movsx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16u8 || src_width.spec_bytes() >= dst_width.spec_bytes() {
                None
            } else {
                match spec_resolve_rm_concrete(s, src, src_width, fallthrough) {
                    Some((loc, mr)) => match spec_read_loc_concrete(s, loc, src_width, src_has_rex) {
                        Some(val) => {
                            let sval = spec_sign_extend(val, src_width, dst_width);
                            Some((
                                SpecConcreteState {
                                    regs: spec_write_reg_concrete(s.regs, dst_reg, dst_width, true, sval),
                                    rip: fallthrough,
                                    ..s
                                },
                                SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                            ))
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Cdqe { width } => {
            let src_w = match width {
                Width::W16 => Width::W8,
                Width::W32 => Width::W16,
                Width::W64 => Width::W32,
                Width::W8 => Width::W8,
            };
            if width == Width::W8 {
                None
            } else {
                let val = spec_read_reg_concrete(s.regs, 0u8, src_w, true);
                let sval = spec_sign_extend(val, src_w, width);
                Some((
                    SpecConcreteState {
                        regs: spec_write_reg_concrete(s.regs, 0u8, width, true, sval),
                        rip: fallthrough,
                        ..s
                    },
                    spec_obs_base(curr_rip, fallthrough),
                ))
            }
        }
        X86Inst::Cqo { width } => {
            if width == Width::W8 {
                None
            } else {
                let val = spec_read_reg_concrete(s.regs, 0u8, width, true);
                let neg = (val & spec_width_sign_bit(width)) != 0u64;
                let fill = if neg { spec_width_mask(width) } else { 0u64 };
                Some((
                    SpecConcreteState {
                        regs: spec_write_reg_concrete(s.regs, 2u8, width, true, fill),
                        rip: fallthrough,
                        ..s
                    },
                    spec_obs_base(curr_rip, fallthrough),
                ))
            }
        }
        X86Inst::Lea { width, dst_reg, addr } => {
            if dst_reg >= 16u8 || (width != Width::W32 && width != Width::W64) {
                None
            } else {
                match spec_eval_addr_concrete(s, addr, fallthrough) {
                    Some(ea) => Some((
                        SpecConcreteState {
                            regs: spec_write_reg_concrete(s.regs, dst_reg, width, true, ea & spec_width_mask(width)),
                            rip: fallthrough,
                            ..s
                        },
                        spec_obs_base(curr_rip, fallthrough),
                    )),
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_alu_bin_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                None
            } else {
                match (
                    spec_resolve_rm_concrete(s, dst, width, fallthrough),
                    spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough),
                ) {
                    (Some((loc, dst_mem)), Some((vb, src_mem))) => match spec_read_loc_concrete(s, loc, width, has_rex) {
                        Some(va) => {
                            let mr = if dst_mem.is_some() { dst_mem } else { src_mem };
                            let is_cmp_test = bin_op == AluOp::Cmp || bin_op == AluOp::Test;
                            let is_logic = bin_op == AluOp::And || bin_op == AluOp::Or || bin_op == AluOp::Xor || bin_op == AluOp::Test;
                            let mw = if is_cmp_test { None } else { dst_mem };
                            let (res, f_raw) = spec_compute_alu(bin_op, width, va, vb, s.flags.cf, s.flags.df);
                            let f_out = if is_logic {
                                ArchFlags { af: ext.undef_flags.af, ..f_raw }
                            } else {
                                f_raw
                            };
                            if is_cmp_test {
                                Some((
                                    SpecConcreteState { flags: f_out, rip: fallthrough, ..s },
                                    SpecObs { mem_read: mr, mem_write: None, ..spec_obs_base(curr_rip, fallthrough) },
                                ))
                            } else {
                                match spec_write_loc_concrete(s, loc, width, has_rex, res, f_out, fallthrough) {
                                    Some(s2) => Some((
                                        s2,
                                        SpecObs { mem_read: mr, mem_write: mw, ..spec_obs_base(curr_rip, fallthrough) },
                                    )),
                                    None => None,
                                }
                            }
                        }
                        None => None,
                    },
                    _ => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_alu_unary_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluUnary { un_op, width, has_rex, dst } => {
            match spec_resolve_rm_concrete(s, dst, width, fallthrough) {
                Some((loc, dm)) => match spec_read_loc_concrete(s, loc, width, has_rex) {
                    Some(va) => {
                        let (res, f_out) = spec_compute_unary(un_op, width, va, s.flags);
                        match spec_write_loc_concrete(s, loc, width, has_rex, res, f_out, fallthrough) {
                            Some(s2) => Some((s2, SpecObs { mem_read: dm, mem_write: dm, ..spec_obs_base(curr_rip, fallthrough) })),
                            None => None,
                        }
                    }
                    None => None,
                },
                None => None,
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_shift_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Shift { sh_op, width, has_rex, dst, count } => {
            let (raw_c, dyn_sh) = match count {
                ShiftCount::Imm(c) => (c, None),
                ShiftCount::Cl => {
                    let cl = (spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8;
                    (cl, Some(cl & spec_shift_mask(width)))
                }
            };
            match spec_resolve_rm_concrete(s, dst, width, fallthrough) {
                Some((loc, dm)) => match spec_read_loc_concrete(s, loc, width, has_rex) {
                    Some(va) => {
                        let (res, f_raw) = spec_compute_shift(sh_op, width, va, raw_c, s.flags);
                        let cnt = (raw_c & spec_shift_mask(width)) as u64;
                        let bits = spec_width_bits(width);
                        let f_out = if cnt == 0u64 {
                            f_raw
                        } else if matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror) {
                            ArchFlags {
                                of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                                ..f_raw
                            }
                        } else {
                            ArchFlags {
                                cf: if cnt > bits { ext.undef_flags.cf } else { f_raw.cf },
                                af: ext.undef_flags.af,
                                of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                                ..f_raw
                            }
                        };
                        match spec_write_loc_concrete(s, loc, width, has_rex, res, f_out, fallthrough) {
                            Some(s2) => Some((
                                s2,
                                SpecObs { mem_read: dm, mem_write: dm, dyn_shift: dyn_sh, ..spec_obs_base(curr_rip, fallthrough) },
                            )),
                            None => None,
                        }
                    }
                    None => None,
                },
                None => None,
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_dshift_bt_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::DoubleShift { left, width, dst, src_reg, count } => {
            if src_reg >= 16u8 || width == Width::W8 {
                None
            } else {
                let (raw_c, dyn_sh) = match count {
                    ShiftCount::Imm(c) => (c, None),
                    ShiftCount::Cl => {
                        let cl = (spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8;
                        (cl, Some(cl & spec_shift_mask(width)))
                    }
                };
                let vs = spec_read_reg_concrete(s.regs, src_reg, width, true);
                match spec_resolve_rm_concrete(s, dst, width, fallthrough) {
                    Some((loc, dm)) => match spec_read_loc_concrete(s, loc, width, true) {
                        Some(vd) => {
                            let cnt = (raw_c & spec_shift_mask(width)) as u64;
                            let bits = spec_width_bits(width);
                            let (res, f_out) = if cnt == 0u64 {
                                spec_compute_double_shift(left, width, vd, vs, raw_c, s.flags)
                            } else if cnt > bits {
                                (
                                    ext.undef_val & spec_width_mask(width),
                                    ArchFlags {
                                        cf: ext.undef_flags.cf,
                                        pf: ext.undef_flags.pf,
                                        af: ext.undef_flags.af,
                                        zf: ext.undef_flags.zf,
                                        sf: ext.undef_flags.sf,
                                        of: ext.undef_flags.of,
                                        df: s.flags.df,
                                    },
                                )
                            } else {
                                let (r, f_raw) = spec_compute_double_shift(left, width, vd, vs, raw_c, s.flags);
                                (
                                    r,
                                    ArchFlags {
                                        af: ext.undef_flags.af,
                                        of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                                        ..f_raw
                                    },
                                )
                            };
                            match spec_write_loc_concrete(s, loc, width, true, res, f_out, fallthrough) {
                                Some(s2) => Some((
                                    s2,
                                    SpecObs { mem_read: dm, mem_write: dm, dyn_shift: dyn_sh, ..spec_obs_base(curr_rip, fallthrough) },
                                )),
                                None => None,
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::BitTest { set_bit, width, base, bit_off } => {
            if width == Width::W8 || (matches!(base, RegOrMem::Mem(_)) && !matches!(bit_off, Operand::Imm(_))) {
                None
            } else {
                match (
                    spec_resolve_rm_concrete(s, base, width, fallthrough),
                    spec_read_operand_concrete(s, bit_off, width, true, fallthrough),
                ) {
                    (Some((loc, dm)), Some((vb, None))) => match spec_read_loc_concrete(s, loc, width, true) {
                        Some(va) => {
                            let bits = spec_width_bits(width);
                            let bidx = vb & bits.wrapping_sub(1u64);
                            let cf = ((va >> bidx) & 1u64) != 0u64;
                            let f_out = ArchFlags {
                                cf,
                                pf: ext.undef_flags.pf,
                                af: ext.undef_flags.af,
                                zf: s.flags.zf,
                                sf: ext.undef_flags.sf,
                                of: ext.undef_flags.of,
                                df: s.flags.df,
                            };
                            if set_bit {
                                let res = (va | (1u64 << bidx)) & spec_width_mask(width);
                                match spec_write_loc_concrete(s, loc, width, true, res, f_out, fallthrough) {
                                    Some(s2) => Some((s2, SpecObs { mem_read: dm, mem_write: dm, ..spec_obs_base(curr_rip, fallthrough) })),
                                    None => None,
                                }
                            } else {
                                Some((
                                    SpecConcreteState { flags: f_out, rip: fallthrough, ..s },
                                    SpecObs { mem_read: dm, ..spec_obs_base(curr_rip, fallthrough) },
                                ))
                            }
                        }
                        None => None,
                    },
                    _ => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_bmi2_adx_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mulx { width, dst_hi, dst_lo, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_hi >= 16u8 || dst_lo >= 16u8 {
                None
            } else {
                match spec_resolve_rm_concrete(s, src, width, fallthrough) {
                    Some((loc, mr)) => match spec_read_loc_concrete(s, loc, width, true) {
                        Some(vb) => {
                            let va = spec_read_reg_concrete(s.regs, 2u8, width, true);
                            let (lo, hi, _ovf) = spec_compute_mul128(false, width, va, vb);
                            // Per Intel SDM: if dst_lo == dst_hi, dst_hi receives the high half.
                            let r1 = spec_write_reg_concrete(s.regs, dst_lo, width, true, lo);
                            let r2 = spec_write_reg_concrete(r1, dst_hi, width, true, hi);
                            Some((
                                SpecConcreteState { regs: r2, rip: fallthrough, ..s },
                                SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                            ))
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Adcx { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_concrete(s, src, width, fallthrough) {
                    Some((loc, mr)) => match spec_read_loc_concrete(s, loc, width, true) {
                        Some(vb) => {
                            let va = spec_read_reg_concrete(s.regs, dst_reg, width, true);
                            let (res, cf_out) = spec_compute_adcx_adox(va, vb, s.flags.cf, width);
                            let f_out = ArchFlags { cf: cf_out, ..s.flags };
                            Some((
                                SpecConcreteState {
                                    regs: spec_write_reg_concrete(s.regs, dst_reg, width, true, res),
                                    flags: f_out,
                                    rip: fallthrough,
                                    ..s
                                },
                                SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                            ))
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Adox { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_concrete(s, src, width, fallthrough) {
                    Some((loc, mr)) => match spec_read_loc_concrete(s, loc, width, true) {
                        Some(vb) => {
                            let va = spec_read_reg_concrete(s.regs, dst_reg, width, true);
                            let (res, of_out) = spec_compute_adcx_adox(va, vb, s.flags.of, width);
                            let f_out = ArchFlags { of: of_out, ..s.flags };
                            Some((
                                SpecConcreteState {
                                    regs: spec_write_reg_concrete(s.regs, dst_reg, width, true, res),
                                    flags: f_out,
                                    rip: fallthrough,
                                    ..s
                                },
                                SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                            ))
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_bmi2_adx_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mulx { width, dst_hi, dst_lo, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_hi >= 16u8 || dst_lo >= 16u8 {
                None
            } else {
                match spec_resolve_rm_ct(rel, src, width, fallthrough) {
                    Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, width, true) {
                        Some(sw_b) => {
                            let sw_a = spec_read_reg_rel(rel.regs, 2u8, width, true);
                            let (sw_lo, sw_hi) = match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width)) {
                                (Some(va), Some(vb)) => {
                                    let (lo, hi, _ovf) = spec_compute_mul128(false, width, va, vb);
                                    (spec_word_from_public(lo), spec_word_from_public(hi))
                                }
                                _ => (spec_word_secret(), spec_word_secret()),
                            };
                            let r1 = spec_write_reg_rel(rel.regs, dst_lo, width, true, sw_lo);
                            let r2 = spec_write_reg_rel(r1, dst_hi, width, true, sw_hi);
                            Some(SpecRelState { regs: r2, rip: fallthrough, ..rel })
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Adcx { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_ct(rel, src, width, fallthrough) {
                    Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, width, true) {
                        Some(sw_b) => {
                            let sw_a = spec_read_reg_rel(rel.regs, dst_reg, width, true);
                            match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width), rel.flags.cf) {
                                (Some(va), Some(vb), SecBit::Public(cf_in)) => {
                                    let (res, cf_out) = spec_compute_adcx_adox(va, vb, cf_in, width);
                                    Some(SpecRelState {
                                        regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_from_public(res)),
                                        flags: RelFlags { cf: SecBit::Public(cf_out), ..rel.flags },
                                        rip: fallthrough,
                                        ..rel
                                    })
                                }
                                _ => Some(SpecRelState {
                                    regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_secret()),
                                    flags: RelFlags { cf: SecBit::Secret, ..rel.flags },
                                    rip: fallthrough,
                                    ..rel
                                }),
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Adox { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_ct(rel, src, width, fallthrough) {
                    Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, width, true) {
                        Some(sw_b) => {
                            let sw_a = spec_read_reg_rel(rel.regs, dst_reg, width, true);
                            match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width), rel.flags.of) {
                                (Some(va), Some(vb), SecBit::Public(of_in)) => {
                                    let (res, of_out) = spec_compute_adcx_adox(va, vb, of_in, width);
                                    Some(SpecRelState {
                                        regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_from_public(res)),
                                        flags: RelFlags { of: SecBit::Public(of_out), ..rel.flags },
                                        rip: fallthrough,
                                        ..rel
                                    })
                                }
                                _ => Some(SpecRelState {
                                    regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_secret()),
                                    flags: RelFlags { of: SecBit::Secret, ..rel.flags },
                                    rip: fallthrough,
                                    ..rel
                                }),
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_bmi2_adx_obs_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mulx { width, src, .. }
        | X86Inst::Adcx { width, src, .. }
        | X86Inst::Adox { width, src, .. } => match spec_resolve_rm_ct(rel, src, width, fallthrough) {
            Some((_, mr)) => SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
            None => spec_obs_base(curr_rip, fallthrough),
        },
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn eval_mul_div_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mul { signed, width, form } => {
            match form {
                MulForm::OneOp { src } => match spec_resolve_rm_concrete(s, src, width, fallthrough) {
                    Some((loc, mr)) => match spec_read_loc_concrete(s, loc, width, true) {
                        Some(vb) => {
                            let va = spec_read_reg_concrete(s.regs, 0u8, width, true);
                            let (lo, hi, ovf) = spec_compute_mul128(signed, width, va, vb);
                            let f_out = ArchFlags {
                                cf: ovf,
                                pf: ext.undef_flags.pf,
                                af: ext.undef_flags.af,
                                zf: ext.undef_flags.zf,
                                sf: ext.undef_flags.sf,
                                of: ovf,
                                df: s.flags.df,
                            };
                            let regs_out = if width == Width::W8 {
                                spec_write_reg_concrete(s.regs, 0u8, Width::W16, true, lo)
                            } else {
                                let r1 = spec_write_reg_concrete(s.regs, 0u8, width, true, lo);
                                spec_write_reg_concrete(r1, 2u8, width, true, hi)
                            };
                            Some((
                                SpecConcreteState { regs: regs_out, flags: f_out, rip: fallthrough, ..s },
                                SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                            ))
                        }
                        None => None,
                    },
                    None => None,
                },
                MulForm::TwoOp { dst_reg, src } => if dst_reg >= 16u8 || width == Width::W8 || !signed {
                    None
                } else {
                    match spec_resolve_rm_concrete(s, src, width, fallthrough) {
                        Some((loc, mr)) => match spec_read_loc_concrete(s, loc, width, true) {
                            Some(vb) => {
                                let va = spec_read_reg_concrete(s.regs, dst_reg, width, true);
                                let (lo, _hi, ovf) = spec_compute_mul128(true, width, va, vb);
                                let f_out = ArchFlags {
                                    cf: ovf,
                                    pf: ext.undef_flags.pf,
                                    af: ext.undef_flags.af,
                                    zf: ext.undef_flags.zf,
                                    sf: ext.undef_flags.sf,
                                    of: ovf,
                                    df: s.flags.df,
                                };
                                Some((
                                    SpecConcreteState {
                                        regs: spec_write_reg_concrete(s.regs, dst_reg, width, true, lo),
                                        flags: f_out,
                                        rip: fallthrough,
                                        ..s
                                    },
                                    SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                                ))
                            }
                            None => None,
                        },
                        None => None,
                    }
                },
                MulForm::ThreeOp { dst_reg, src, imm } => if dst_reg >= 16u8 || width == Width::W8 || !signed {
                    None
                } else {
                    match spec_resolve_rm_concrete(s, src, width, fallthrough) {
                        Some((loc, mr)) => match spec_read_loc_concrete(s, loc, width, true) {
                            Some(va) => {
                                let (lo, _hi, ovf) = spec_compute_mul128(true, width, va, imm);
                                let f_out = ArchFlags {
                                    cf: ovf,
                                    pf: ext.undef_flags.pf,
                                    af: ext.undef_flags.af,
                                    zf: ext.undef_flags.zf,
                                    sf: ext.undef_flags.sf,
                                    of: ovf,
                                    df: s.flags.df,
                                };
                                Some((
                                    SpecConcreteState {
                                        regs: spec_write_reg_concrete(s.regs, dst_reg, width, true, lo),
                                        flags: f_out,
                                        rip: fallthrough,
                                        ..s
                                    },
                                    SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                                ))
                            }
                            None => None,
                        },
                        None => None,
                    }
                },
            }
        }
        X86Inst::Div { signed, width, src } => {
            match spec_resolve_rm_concrete(s, src, width, fallthrough) {
                Some((loc, mr)) => match spec_read_loc_concrete(s, loc, width, true) {
                    Some(div_v) => {
                        let mask = spec_width_mask(width);
                        let lo = if width == Width::W8 {
                            spec_read_reg_concrete(s.regs, 0u8, Width::W16, true)
                        } else {
                            spec_read_reg_concrete(s.regs, 0u8, width, true)
                        };
                        let hi = if width == Width::W8 {
                            0u64
                        } else {
                            spec_read_reg_concrete(s.regs, 2u8, width, true)
                        };
                        match spec_compute_div(signed, width, lo, hi, div_v) {
                            Some((q, r)) => {
                                let regs_out = if width == Width::W8 {
                                    spec_write_reg_concrete(s.regs, 0u8, Width::W16, true, (q & 0xffu64) | ((r & 0xffu64) << 8u64))
                                } else {
                                    let r1 = spec_write_reg_concrete(s.regs, 0u8, width, true, q);
                                    spec_write_reg_concrete(r1, 2u8, width, true, r)
                                };
                                let f_out = ArchFlags {
                                    cf: ext.undef_flags.cf,
                                    pf: ext.undef_flags.pf,
                                    af: ext.undef_flags.af,
                                    zf: ext.undef_flags.zf,
                                    sf: ext.undef_flags.sf,
                                    of: ext.undef_flags.of,
                                    df: s.flags.df,
                                };
                                Some((
                                    SpecConcreteState { regs: regs_out, flags: f_out, rip: fallthrough, ..s },
                                    SpecObs {
                                        mem_read: mr,
                                        var_time_operands: Some((lo, hi, div_v & mask)),
                                        ..spec_obs_base(curr_rip, fallthrough)
                                    },
                                ))
                            }
                            None => None,
                        }
                    }
                    None => None,
                },
                None => None,
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_misc_cond_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Bswap { width, reg } => {
            if reg >= 16u8 || (width != Width::W32 && width != Width::W64) {
                None
            } else {
                let v = spec_read_reg_concrete(s.regs, reg, width, true);
                let out_v = spec_bswap_concrete(width, v);
                Some((
                    SpecConcreteState {
                        regs: spec_write_reg_concrete(s.regs, reg, width, true, out_v),
                        rip: fallthrough,
                        ..s
                    },
                    spec_obs_base(curr_rip, fallthrough),
                ))
            }
        }
        X86Inst::Setcc { cc, has_rex, dst } => {
            match spec_resolve_rm_concrete(s, dst, Width::W8, fallthrough) {
                Some((loc, mw)) => {
                    let b: u64 = if spec_eval_cond(s.flags, cc) { 1u64 } else { 0u64 };
                    match spec_write_loc_concrete(s, loc, Width::W8, has_rex, b, s.flags, fallthrough) {
                        Some(s2) => Some((s2, SpecObs { mem_write: mw, ..spec_obs_base(curr_rip, fallthrough) })),
                        None => None,
                    }
                }
                None => None,
            }
        }
        X86Inst::Cmovcc { cc, width, dst_reg, src } => {
            if dst_reg >= 16u8 || width == Width::W8 {
                None
            } else {
                match spec_resolve_rm_concrete(s, src, width, fallthrough) {
                    Some((loc, mr)) => match spec_read_loc_concrete(s, loc, width, true) {
                        Some(vs) => {
                            let vd = spec_read_reg_concrete(s.regs, dst_reg, width, true);
                            let chosen = if spec_eval_cond(s.flags, cc) { vs } else { vd };
                            Some((
                                SpecConcreteState {
                                    regs: spec_write_reg_concrete(s.regs, dst_reg, width, true, chosen),
                                    rip: fallthrough,
                                    ..s
                                },
                                SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) },
                            ))
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_stack_branch_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { src_op } => {
            match spec_read_operand_concrete(s, src_op, Width::W64, true, fallthrough) {
                Some((val, mr)) => {
                    let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
                    let new_rsp = rsp.wrapping_sub(8u64);
                    match spec_write_mem_concrete(s, new_rsp, Width::W64, val) {
                        Some(m) => Some((
                            SpecConcreteState {
                                regs: spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, new_rsp),
                                rip: fallthrough,
                                mem: m,
                                ..s
                            },
                            SpecObs { mem_read: mr, mem_write: Some((new_rsp, 8u8)), ..spec_obs_base(curr_rip, fallthrough) },
                        )),
                        None => None,
                    }
                }
                None => None,
            }
        }
        X86Inst::Pop { dst_reg } => {
            if dst_reg >= 16u8 {
                None
            } else {
                let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
                match spec_read_mem_concrete(s, rsp, Width::W64) {
                    Some(val) => {
                        let new_rsp = rsp.wrapping_add(8u64);
                        let r1 = spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, new_rsp);
                        let r2 = spec_write_reg_concrete(r1, dst_reg, Width::W64, true, val);
                        Some((
                            SpecConcreteState { regs: r2, rip: fallthrough, ..s },
                            SpecObs { mem_read: Some((rsp, 8u8)), ..spec_obs_base(curr_rip, fallthrough) },
                        ))
                    }
                    None => None,
                }
            }
        }
        X86Inst::Leave => {
            let rbp = spec_read_reg_concrete(s.regs, 5u8, Width::W64, true);
            match spec_read_mem_concrete(s, rbp, Width::W64) {
                Some(saved_rbp) => {
                    let new_rsp = rbp.wrapping_add(8u64);
                    let r1 = spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, new_rsp);
                    let r2 = spec_write_reg_concrete(r1, 5u8, Width::W64, true, saved_rbp);
                    Some((
                        SpecConcreteState { regs: r2, rip: fallthrough, ..s },
                        SpecObs { mem_read: Some((rbp, 8u8)), ..spec_obs_base(curr_rip, fallthrough) },
                    ))
                }
                None => None,
            }
        }
        X86Inst::Jmp { target } => Some((
            SpecConcreteState { rip: target, ..s },
            spec_obs_base(curr_rip, target),
        )),
        X86Inst::Jcc { cc, target } => {
            let next = if spec_eval_cond(s.flags, cc) { target } else { fallthrough };
            Some((
                SpecConcreteState { rip: next, ..s },
                spec_obs_base(curr_rip, next),
            ))
        }
        X86Inst::Call { target } => {
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            let new_rsp = rsp.wrapping_sub(8u64);
            match spec_write_mem_concrete(s, new_rsp, Width::W64, fallthrough) {
                Some(m) => Some((
                    SpecConcreteState {
                        regs: spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, new_rsp),
                        rip: target,
                        mem: m,
                        ..s
                    },
                    SpecObs { mem_write: Some((new_rsp, 8u8)), ..spec_obs_base(curr_rip, target) },
                )),
                None => None,
            }
        }
        X86Inst::Ret => {
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            match spec_read_mem_concrete(s, rsp, Width::W64) {
                Some(ret_addr) => {
                    let new_rsp = rsp.wrapping_add(8u64);
                    Some((
                        SpecConcreteState {
                            regs: spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, new_rsp),
                            rip: ret_addr,
                            ..s
                        },
                        SpecObs { mem_read: Some((rsp, 8u8)), ..spec_obs_base(curr_rip, ret_addr) },
                    ))
                }
                None => None,
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_rep_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::RepMovs { width } => {
            let rcx = spec_read_reg_concrete(s.regs, 1u8, Width::W64, true);
            let df = s.flags.df;
            if rcx == 0u64 {
                Some((
                    SpecConcreteState { rip: fallthrough, ..s },
                    SpecObs { rep_active: Some((false, df)), ..spec_obs_base(curr_rip, fallthrough) },
                ))
            } else {
                let rsi = spec_read_reg_concrete(s.regs, 6u8, Width::W64, true);
                let rdi = spec_read_reg_concrete(s.regs, 7u8, Width::W64, true);
                let step = if df {
                    0u64.wrapping_sub(spec_width_u8(width) as u64)
                } else {
                    spec_width_u8(width) as u64
                };
                match spec_read_mem_concrete(s, rsi, width) {
                    Some(val) => match spec_write_mem_concrete(s, rdi, width, val) {
                        Some(m) => {
                            let r1 = spec_write_reg_concrete(s.regs, 6u8, Width::W64, true, rsi.wrapping_add(step));
                            let r2 = spec_write_reg_concrete(r1, 7u8, Width::W64, true, rdi.wrapping_add(step));
                            let r3 = spec_write_reg_concrete(r2, 1u8, Width::W64, true, rcx.wrapping_sub(1u64));
                            Some((
                                SpecConcreteState { regs: r3, rip: curr_rip, mem: m, ..s },
                                SpecObs {
                                    mem_read: Some((rsi, spec_width_u8(width))),
                                    mem_write: Some((rdi, spec_width_u8(width))),
                                    rep_active: Some((true, df)),
                                    ..spec_obs_base(curr_rip, curr_rip)
                                },
                            ))
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::RepStos { width } => {
            let rcx = spec_read_reg_concrete(s.regs, 1u8, Width::W64, true);
            let df = s.flags.df;
            if rcx == 0u64 {
                Some((
                    SpecConcreteState { rip: fallthrough, ..s },
                    SpecObs { rep_active: Some((false, df)), ..spec_obs_base(curr_rip, fallthrough) },
                ))
            } else {
                let rax = spec_read_reg_concrete(s.regs, 0u8, width, true);
                let rdi = spec_read_reg_concrete(s.regs, 7u8, Width::W64, true);
                let step = if df {
                    0u64.wrapping_sub(spec_width_u8(width) as u64)
                } else {
                    spec_width_u8(width) as u64
                };
                match spec_write_mem_concrete(s, rdi, width, rax) {
                    Some(m) => {
                        let r1 = spec_write_reg_concrete(s.regs, 7u8, Width::W64, true, rdi.wrapping_add(step));
                        let r2 = spec_write_reg_concrete(r1, 1u8, Width::W64, true, rcx.wrapping_sub(1u64));
                        Some((
                            SpecConcreteState { regs: r2, rip: curr_rip, mem: m, ..s },
                            SpecObs {
                                mem_write: Some((rdi, spec_width_u8(width))),
                                rep_active: Some((true, df)),
                                ..spec_obs_base(curr_rip, curr_rip)
                            },
                        ))
                    }
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_port_io_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::PortIn { width, port } => {
            if width == Width::W64 {
                None
            } else {
                let port_u16 = match port {
                    PortOperand::Imm(imm) => imm as u16,
                    PortOperand::Dx => (spec_read_reg_concrete(s.regs, 2u8, Width::W16, true) & 0xffffu64) as u16,
                };
                let in_val = (ext.port_in_val as u64) & spec_width_mask(width);
                let next_regs = spec_write_reg_concrete(s.regs, 0u8, width, true, in_val);
                Some((
                    SpecConcreteState { regs: next_regs, rip: fallthrough, ..s },
                    SpecObs {
                        port_io: Some(PortIoObs::In { port: port_u16, width }),
                        ..spec_obs_base(curr_rip, fallthrough)
                    },
                ))
            }
        }
        X86Inst::PortOut { width, port } => {
            if width == Width::W64 {
                None
            } else {
                let port_u16 = match port {
                    PortOperand::Imm(imm) => imm as u16,
                    PortOperand::Dx => (spec_read_reg_concrete(s.regs, 2u8, Width::W16, true) & 0xffffu64) as u16,
                };
                let out_val = (spec_read_reg_concrete(s.regs, 0u8, width, true) & spec_width_mask(width)) as u32;
                Some((
                    SpecConcreteState { rip: fallthrough, ..s },
                    SpecObs {
                        port_io: Some(PortIoObs::Out { port: port_u16, width, val: out_val }),
                        ..spec_obs_base(curr_rip, fallthrough)
                    },
                ))
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_hw_rng_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => {
            if width == Width::W8 || dst_reg >= 16u8 {
                None
            } else {
                let raw_val = if ext.rng_ok {
                    s.rng_tape[s.rng_pos] & spec_width_mask(width)
                } else {
                    0u64
                };
                let next_regs = spec_write_reg_concrete(s.regs, dst_reg, width, true, raw_val);
                let next_flags = ArchFlags {
                    cf: ext.rng_ok,
                    pf: false,
                    af: false,
                    zf: false,
                    sf: false,
                    of: false,
                    df: s.flags.df,
                };
                Some((
                    SpecConcreteState {
                        regs: next_regs,
                        flags: next_flags,
                        rip: fallthrough,
                        rng_pos: s.rng_pos + 1,
                        ..s
                    },
                    spec_obs_base(curr_rip, fallthrough),
                ))
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_cpuid_rdtsc_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Cpuid => {
            let leaf = (spec_read_reg_concrete(s.regs, 0u8, Width::W32, true) & 0xffff_ffffu64) as u32;
            let subleaf = if spec_cpuid_leaf_uses_ecx(leaf) {
                (spec_read_reg_concrete(s.regs, 1u8, Width::W32, true) & 0xffff_ffffu64) as u32
            } else {
                0u32
            };
            let r1 = spec_write_reg_concrete(s.regs, 0u8, Width::W32, true, ext.cpuid_out.0 as u64);
            let r2 = spec_write_reg_concrete(r1, 3u8, Width::W32, true, ext.cpuid_out.1 as u64);
            let r3 = spec_write_reg_concrete(r2, 1u8, Width::W32, true, ext.cpuid_out.2 as u64);
            let r4 = spec_write_reg_concrete(r3, 2u8, Width::W32, true, ext.cpuid_out.3 as u64);
            Some((
                SpecConcreteState { regs: r4, rip: fallthrough, ..s },
                SpecObs {
                    var_time_operands: Some((leaf as u64, subleaf as u64, 0u64)),
                    ..spec_obs_base(curr_rip, fallthrough)
                },
            ))
        }
        X86Inst::Rdtsc => {
            let lo = ext.rdtsc_val & 0xffff_ffffu64;
            let hi = (ext.rdtsc_val >> 32u64) & 0xffff_ffffu64;
            let r1 = spec_write_reg_concrete(s.regs, 0u8, Width::W32, true, lo);
            let r2 = spec_write_reg_concrete(r1, 2u8, Width::W32, true, hi);
            Some((
                SpecConcreteState { regs: r2, rip: fallthrough, ..s },
                spec_obs_base(curr_rip, fallthrough),
            ))
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_rmw_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Xchg { width, has_rex, reg, rm } => {
            if reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_concrete(s, rm, width, fallthrough) {
                    Some((loc, dm)) => match spec_read_loc_concrete(s, loc, width, has_rex) {
                        Some(v_rm) => {
                            let v_reg = spec_read_reg_concrete(s.regs, reg, width, has_rex);
                            match loc {
                                DstLoc::RegLoc(r2) => {
                                    let regs1 = spec_write_reg_concrete(s.regs, r2, width, has_rex, v_reg);
                                    let regs2 = spec_write_reg_concrete(regs1, reg, width, has_rex, v_rm);
                                    Some((
                                        SpecConcreteState { regs: regs2, rip: fallthrough, ..s },
                                        spec_obs_base(curr_rip, fallthrough),
                                    ))
                                }
                                DstLoc::MemLoc(_) => {
                                    let s_reg = SpecConcreteState {
                                        regs: spec_write_reg_concrete(s.regs, reg, width, has_rex, v_rm),
                                        ..s
                                    };
                                    match spec_write_loc_concrete(s_reg, loc, width, has_rex, v_reg, s.flags, fallthrough) {
                                        Some(s_post) => Some((
                                            s_post,
                                            SpecObs { mem_read: dm, mem_write: dm, ..spec_obs_base(curr_rip, fallthrough) },
                                        )),
                                        None => None,
                                    }
                                }
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Xadd { width, has_rex, dst, src_reg } => {
            if src_reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_concrete(s, dst, width, fallthrough) {
                    Some((loc, dm)) => match spec_read_loc_concrete(s, loc, width, has_rex) {
                        Some(vd) => {
                            let vs = spec_read_reg_concrete(s.regs, src_reg, width, has_rex);
                            let (sum, f_out) = spec_compute_alu(AluOp::Add, width, vd, vs, false, s.flags.df);
                            let s_src = SpecConcreteState {
                                regs: spec_write_reg_concrete(s.regs, src_reg, width, has_rex, vd),
                                ..s
                            };
                            match spec_write_loc_concrete(s_src, loc, width, has_rex, sum, f_out, fallthrough) {
                                Some(s_post) => Some((
                                    s_post,
                                    SpecObs { mem_read: dm, mem_write: dm, ..spec_obs_base(curr_rip, fallthrough) },
                                )),
                                None => None,
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Cmpxchg { width, has_rex, dst, src_reg } => {
            if src_reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_concrete(s, dst, width, fallthrough) {
                    Some((loc, dm)) => match spec_read_loc_concrete(s, loc, width, has_rex) {
                        Some(vd) => {
                            let vs = spec_read_reg_concrete(s.regs, src_reg, width, has_rex);
                            let v_acc = spec_read_reg_concrete(s.regs, 0u8, width, true);
                            let (_, f_out) = spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, s.flags.df);
                            let eq = f_out.zf;
                            match loc {
                                DstLoc::MemLoc(_) => {
                                    let regs_acc = if eq {
                                        s.regs
                                    } else {
                                        spec_write_reg_concrete(s.regs, 0u8, width, true, vd)
                                    };
                                    let s_acc = SpecConcreteState { regs: regs_acc, ..s };
                                    let wval = if eq { vs } else { vd };
                                    match spec_write_loc_concrete(s_acc, loc, width, has_rex, wval, f_out, fallthrough) {
                                        Some(s_post) => Some((
                                            s_post,
                                            SpecObs { mem_read: dm, mem_write: dm, ..spec_obs_base(curr_rip, fallthrough) },
                                        )),
                                        None => None,
                                    }
                                }
                                DstLoc::RegLoc(_) => {
                                    if eq {
                                        match spec_write_loc_concrete(s, loc, width, has_rex, vs, f_out, fallthrough) {
                                            Some(s_post) => Some((s_post, spec_obs_base(curr_rip, fallthrough))),
                                            None => None,
                                        }
                                    } else {
                                        // Real Intel/AMD x86-64 silicon and QEMU TCG do NOT write `dst` on
                                        // register-dst `CMPXCHG` mismatch (preserving upper 32 bits on W32);
                                        // only the accumulator (`r0`) is updated (zero-extending RAX on W32).
                                        let regs_acc = spec_write_reg_concrete(s.regs, 0u8, width, true, vd);
                                        let s_post = SpecConcreteState { regs: regs_acc, flags: f_out, rip: fallthrough, ..s };
                                        Some((s_post, spec_obs_base(curr_rip, fallthrough)))
                                    }
                                }
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_hlt_iret_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let curr_rip = s.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Hlt => {
            if !s.if_flag || !ext.irq_deliver {
                Some((s, spec_obs_base(curr_rip, curr_rip)))
            } else {
                spec_deliver_hlt_interrupt(s, fallthrough)
            }
        }
        X86Inst::Iretq => {
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            if (rsp as int) + 40 > (u64::MAX as int) + 1 {
                None
            } else {
                match (
                    spec_read_mem_concrete(s, rsp, Width::W64),
                    spec_read_mem_concrete(s, (rsp + 8) as u64, Width::W64),
                    spec_read_mem_concrete(s, (rsp + 16) as u64, Width::W64),
                    spec_read_mem_concrete(s, (rsp + 24) as u64, Width::W64),
                    spec_read_mem_concrete(s, (rsp + 32) as u64, Width::W64),
                ) {
                    (Some(new_rip), Some(new_cs), Some(new_rflags), Some(new_rsp), Some(new_ss)) => {
                        if new_cs != KERNEL_CS_SEL || new_ss != KERNEL_SS_SEL {
                            None
                        } else {
                            let (next_flags, next_if) = spec_unpack_rflags(new_rflags);
                            Some((
                                SpecConcreteState {
                                    regs: spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, new_rsp),
                                    flags: next_flags,
                                    if_flag: next_if,
                                    rip: new_rip,
                                    ..s
                                },
                                SpecObs {
                                    mem_read: Some((rsp, 40u8)),
                                    ..spec_obs_base(curr_rip, new_rip)
                                },
                            ))
                        }
                    }
                    _ => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_inst_raw_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } =>
            eval_mov_basic_spec(inst, inst_len, s),
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } =>
            eval_sext_lea_spec(inst, inst_len, s),
        X86Inst::AluBin { .. } =>
            eval_alu_bin_spec(inst, inst_len, spec_default_ext_input(), s),
        X86Inst::AluUnary { .. } =>
            eval_alu_unary_spec(inst, inst_len, s),
        X86Inst::Shift { .. } =>
            eval_shift_spec(inst, inst_len, spec_default_ext_input(), s),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } =>
            eval_dshift_bt_spec(inst, inst_len, spec_default_ext_input(), s),
        X86Inst::Mul { .. } | X86Inst::Div { .. } =>
            eval_mul_div_spec(inst, inst_len, spec_default_ext_input(), s),
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } =>
            eval_bmi2_adx_spec(inst, inst_len, s),
        X86Inst::Simd(si) =>
            crate::isa::simd::eval_simd_inst_spec(si, inst_len, s),
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } =>
            eval_misc_cond_spec(inst, inst_len, s),
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret =>
            eval_stack_branch_spec(inst, inst_len, s),
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } =>
            eval_rep_spec(inst, inst_len, s),
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } =>
            eval_port_io_spec(inst, inst_len, spec_default_ext_input(), s),
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } =>
            eval_hw_rng_spec(inst, inst_len, spec_default_ext_input(), s),
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } =>
            eval_rmw_spec(inst, inst_len, s),
        X86Inst::Cpuid | X86Inst::Rdtsc =>
            eval_cpuid_rdtsc_spec(inst, inst_len, spec_default_ext_input(), s),
        X86Inst::Hlt | X86Inst::Iretq =>
            eval_hlt_iret_spec(inst, inst_len, spec_default_ext_input(), s),
        X86Inst::Ud2 => None,
    }
}

#[verifier::opaque]
pub open spec fn eval_inst_ext_spec(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    let raw = match inst {
        X86Inst::AluBin { .. } => eval_alu_bin_spec(inst, inst_len, ext, s),
        X86Inst::Shift { .. } => eval_shift_spec(inst, inst_len, ext, s),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => eval_dshift_bt_spec(inst, inst_len, ext, s),
        X86Inst::Mul { .. } | X86Inst::Div { .. } => eval_mul_div_spec(inst, inst_len, ext, s),
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } => eval_port_io_spec(inst, inst_len, ext, s),
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => eval_hw_rng_spec(inst, inst_len, ext, s),
        X86Inst::Cpuid | X86Inst::Rdtsc => eval_cpuid_rdtsc_spec(inst, inst_len, ext, s),
        X86Inst::Hlt | X86Inst::Iretq => eval_hlt_iret_spec(inst, inst_len, ext, s),
        _ => eval_inst_raw_spec(inst, inst_len, s),
    };
    match raw {
        Some((s_post, obs)) => Some((s_post, spec_attach_sink_obs_concrete(s.mem_sink, s_post.mem, obs))),
        None => None,
    }
}

pub open spec fn eval_inst_spec(
    inst: X86Inst,
    inst_len: u64,
    s: SpecConcreteState,
) -> Option<(SpecConcreteState, SpecObs)> {
    eval_inst_ext_spec(inst, inst_len, spec_default_ext_input(), s)
}

// ============================================================================
// Relational Constant-Time Step (`spec_step_inst_ct`)
// ============================================================================

#[verifier::opaque]
pub open spec fn spec_step_mov_basic_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Nop | X86Inst::Lfence => Some(SpecRelState { rip: fallthrough, ..rel }),
        X86Inst::Cld => Some(SpecRelState {
            flags: RelFlags { df: SecBit::Public(false), ..rel.flags },
            rip: fallthrough,
            ..rel
        }),
        X86Inst::Std => Some(SpecRelState {
            flags: RelFlags { df: SecBit::Public(true), ..rel.flags },
            rip: fallthrough,
            ..rel
        }),
        X86Inst::Cli => Some(SpecRelState {
            if_flag: SecBit::Public(false),
            rip: fallthrough,
            ..rel
        }),
        X86Inst::Sti => Some(SpecRelState {
            if_flag: SecBit::Public(true),
            rip: fallthrough,
            ..rel
        }),
        X86Inst::Mov { width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                None
            } else {
                match (
                    spec_resolve_rm_ct(rel, dst, width, fallthrough),
                    spec_read_operand_ct(rel, src_op, width, has_rex, fallthrough),
                ) {
                    (Some((loc, _mw)), Some((sw, _mr))) =>
                        spec_write_loc_ct(rel, loc, width, has_rex, sw, rel.flags, fallthrough),
                    _ => None,
                }
            }
        }
        X86Inst::Movzx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16u8 || src_width.spec_bytes() >= dst_width.spec_bytes() {
                None
            } else {
                match spec_resolve_rm_ct(rel, src, src_width, fallthrough) {
                    Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, src_width, src_has_rex) {
                        Some(sw) => {
                            let zsw = spec_zero_extend_rel(sw, src_width);
                            Some(SpecRelState {
                                regs: spec_write_reg_rel(rel.regs, dst_reg, dst_width, true, zsw),
                                rip: fallthrough,
                                ..rel
                            })
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_sext_lea_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Movsx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16u8 || src_width.spec_bytes() >= dst_width.spec_bytes() {
                None
            } else {
                match spec_resolve_rm_ct(rel, src, src_width, fallthrough) {
                    Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, src_width, src_has_rex) {
                        Some(sw) => {
                            let out_sw = match spec_word_to_public(sw, src_width) {
                                Some(v) => spec_word_from_public(spec_sign_extend(v, src_width, dst_width)),
                                None => spec_word_secret(),
                            };
                            Some(SpecRelState {
                                regs: spec_write_reg_rel(rel.regs, dst_reg, dst_width, true, out_sw),
                                rip: fallthrough,
                                ..rel
                            })
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Cdqe { width } => {
            let src_w = match width {
                Width::W16 => Width::W8,
                Width::W32 => Width::W16,
                Width::W64 => Width::W32,
                Width::W8 => Width::W8,
            };
            if width == Width::W8 {
                None
            } else {
                let sw = spec_read_reg_rel(rel.regs, 0u8, src_w, true);
                let out_sw = match spec_word_to_public(sw, src_w) {
                    Some(v) => spec_word_from_public(spec_sign_extend(v, src_w, width)),
                    None => spec_word_secret(),
                };
                Some(SpecRelState {
                    regs: spec_write_reg_rel(rel.regs, 0u8, width, true, out_sw),
                    rip: fallthrough,
                    ..rel
                })
            }
        }
        X86Inst::Cqo { width } => {
            if width == Width::W8 {
                None
            } else {
                let sw = spec_read_reg_rel(rel.regs, 0u8, width, true);
                let out_sw = match spec_word_to_public(sw, width) {
                    Some(v) => {
                        let neg = (v & spec_width_sign_bit(width)) != 0u64;
                        spec_word_from_public(if neg { spec_width_mask(width) } else { 0u64 })
                    }
                    None => spec_word_secret(),
                };
                Some(SpecRelState {
                    regs: spec_write_reg_rel(rel.regs, 2u8, width, true, out_sw),
                    rip: fallthrough,
                    ..rel
                })
            }
        }
        X86Inst::Lea { width, dst_reg, addr } => {
            if dst_reg >= 16u8 || (width != Width::W32 && width != Width::W64) || !spec_addr_regs_valid(addr) {
                None
            } else {
                let out_sw = match spec_eval_addr_ct(rel, addr, fallthrough) {
                    Some(ea) => spec_word_from_public(ea & spec_width_mask(width)),
                    None => spec_word_secret(),
                };
                Some(SpecRelState {
                    regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, out_sw),
                    rip: fallthrough,
                    ..rel
                })
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_alu_bin_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                None
            } else {
                match (
                    spec_resolve_rm_ct(rel, dst, width, fallthrough),
                    spec_read_operand_ct(rel, src_op, width, has_rex, fallthrough),
                ) {
                    (Some((loc, _dm)), Some((sw_b, _sm))) => match spec_read_loc_ct(rel, loc, width, has_rex) {
                        Some(sw_a) => {
                            let is_cmp_test = bin_op == AluOp::Cmp || bin_op == AluOp::Test;
                            let self_clear = (bin_op == AluOp::Xor || bin_op == AluOp::Sub || bin_op == AluOp::Cmp)
                                && match (dst, src_op) {
                                    (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                                    _ => false,
                                };
                            if self_clear {
                                let rf = RelFlags {
                                    cf: SecBit::Public(false),
                                    pf: SecBit::Public(true),
                                    af: if bin_op == AluOp::Xor { SecBit::Secret } else { SecBit::Public(false) },
                                    zf: SecBit::Public(true),
                                    sf: SecBit::Public(false),
                                    of: SecBit::Public(false),
                                    df: rel.flags.df,
                                };
                                if is_cmp_test {
                                    Some(SpecRelState { flags: rf, rip: fallthrough, ..rel })
                                } else {
                                    spec_write_loc_ct(rel, loc, width, has_rex, spec_word_from_public(0u64), rf, fallthrough)
                                }
                            } else {
                                let need_cf = bin_op == AluOp::Adc || bin_op == AluOp::Sbb;
                                let is_logic = bin_op == AluOp::And || bin_op == AluOp::Or || bin_op == AluOp::Xor || bin_op == AluOp::Test;
                                let cf_pub: Option<bool> = if need_cf {
                                    match rel.flags.cf {
                                        SecBit::Public(b) => Some(b),
                                        SecBit::Secret => None,
                                    }
                                } else {
                                    Some(false)
                                };
                                match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width), cf_pub) {
                                    (Some(va), Some(vb), Some(cf_b)) => {
                                        let (res, f_out) = spec_compute_alu(bin_op, width, va, vb, cf_b, false);
                                        let rf = RelFlags {
                                            cf: SecBit::Public(f_out.cf),
                                            pf: SecBit::Public(f_out.pf),
                                            af: if is_logic { SecBit::Secret } else { SecBit::Public(f_out.af) },
                                            zf: SecBit::Public(f_out.zf),
                                            sf: SecBit::Public(f_out.sf),
                                            of: SecBit::Public(f_out.of),
                                            df: rel.flags.df,
                                        };
                                        if is_cmp_test {
                                            Some(SpecRelState { flags: rf, rip: fallthrough, ..rel })
                                        } else {
                                            spec_write_loc_ct(rel, loc, width, has_rex, spec_word_from_public(res), rf, fallthrough)
                                        }
                                    }
                                    _ => {
                                        if bin_op == AluOp::And {
                                            let rf = spec_flags_taint_logic(rel.flags.df);
                                            spec_write_loc_ct(rel, loc, width, has_rex, spec_and_sec_word(sw_a, sw_b), rf, fallthrough)
                                        } else if bin_op == AluOp::Or {
                                            let rf = spec_flags_taint_logic(rel.flags.df);
                                            spec_write_loc_ct(rel, loc, width, has_rex, spec_or_sec_word(sw_a, sw_b), rf, fallthrough)
                                        } else if bin_op == AluOp::Xor || bin_op == AluOp::Test {
                                            let rf = spec_flags_taint_logic(rel.flags.df);
                                            if is_cmp_test {
                                                Some(SpecRelState { flags: rf, rip: fallthrough, ..rel })
                                            } else {
                                                spec_write_loc_ct(rel, loc, width, has_rex, spec_word_secret(), rf, fallthrough)
                                            }
                                        } else {
                                            let rf = spec_flags_taint_arith(rel.flags.df);
                                            if is_cmp_test {
                                                Some(SpecRelState { flags: rf, rip: fallthrough, ..rel })
                                            } else {
                                                spec_write_loc_ct(rel, loc, width, has_rex, spec_word_secret(), rf, fallthrough)
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        None => None,
                    },
                    _ => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_alu_unary_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluUnary { un_op, width, has_rex, dst } => {
            match spec_resolve_rm_ct(rel, dst, width, fallthrough) {
                Some((loc, _dm)) => match spec_read_loc_ct(rel, loc, width, has_rex) {
                    Some(sw_a) => {
                        match spec_word_to_public(sw_a, width) {
                            Some(va) => {
                                let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
                                let (res, f_out) = spec_compute_unary(un_op, width, va, dummy_f);
                                let rf = match un_op {
                                    UnaryOp::Not => rel.flags,
                                    UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                                        cf: rel.flags.cf,
                                        pf: SecBit::Public(f_out.pf),
                                        af: SecBit::Public(f_out.af),
                                        zf: SecBit::Public(f_out.zf),
                                        sf: SecBit::Public(f_out.sf),
                                        of: SecBit::Public(f_out.of),
                                        df: rel.flags.df,
                                    },
                                    UnaryOp::Neg => RelFlags {
                                        cf: SecBit::Public(f_out.cf),
                                        pf: SecBit::Public(f_out.pf),
                                        af: SecBit::Public(f_out.af),
                                        zf: SecBit::Public(f_out.zf),
                                        sf: SecBit::Public(f_out.sf),
                                        of: SecBit::Public(f_out.of),
                                        df: rel.flags.df,
                                    },
                                };
                                spec_write_loc_ct(rel, loc, width, has_rex, spec_word_from_public(res), rf, fallthrough)
                            }
                            None => {
                                let rf = match un_op {
                                    UnaryOp::Not => rel.flags,
                                    UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                                        cf: rel.flags.cf,
                                        pf: SecBit::Secret,
                                        af: SecBit::Secret,
                                        zf: SecBit::Secret,
                                        sf: SecBit::Secret,
                                        of: SecBit::Secret,
                                        df: rel.flags.df,
                                    },
                                    UnaryOp::Neg => spec_flags_taint_arith(rel.flags.df),
                                };
                                spec_write_loc_ct(rel, loc, width, has_rex, spec_word_secret(), rf, fallthrough)
                            }
                        }
                    }
                    None => None,
                },
                None => None,
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_shift_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Shift { sh_op, width, has_rex, dst, count } => {
            let raw_c_opt: Option<u8> = match count {
                ShiftCount::Imm(c) => Some(c),
                ShiftCount::Cl => match spec_read_reg_rel(rel.regs, 1u8, Width::W8, true).bytes[0] {
                    SecByte::Public(c) => Some(c),
                    _ => None,
                },
            };
            match raw_c_opt {
                None => None,
                Some(raw_c) => match spec_resolve_rm_ct(rel, dst, width, fallthrough) {
                    Some((loc, _dm)) => match spec_read_loc_ct(rel, loc, width, has_rex) {
                        Some(sw_a) => {
                            let masked = raw_c & spec_shift_mask(width);
                            let cnt = masked as u64;
                            let bits = spec_width_bits(width);
                            if masked == 0u8 {
                                spec_write_loc_ct(rel, loc, width, has_rex, sw_a, rel.flags, fallthrough)
                            } else {
                                match spec_word_to_public(sw_a, width) {
                                    Some(va) => {
                                        let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
                                        let (res, f_out) = spec_compute_shift(sh_op, width, va, raw_c, dummy_f);
                                        let rf = match sh_op {
                                            ShiftOp::Rol | ShiftOp::Ror => RelFlags {
                                                cf: if cnt < bits { SecBit::Public(f_out.cf) } else { SecBit::Secret },
                                                of: if cnt == 1u64 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                                                ..rel.flags
                                            },
                                            _ => if cnt >= bits {
                                                spec_flags_taint_arith(rel.flags.df)
                                            } else {
                                                RelFlags {
                                                    cf: SecBit::Public(f_out.cf),
                                                    pf: SecBit::Public(f_out.pf),
                                                    af: SecBit::Secret,
                                                    zf: SecBit::Public(f_out.zf),
                                                    sf: SecBit::Public(f_out.sf),
                                                    of: if cnt == 1u64 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                                                    df: rel.flags.df,
                                                }
                                            },
                                        };
                                        spec_write_loc_ct(rel, loc, width, has_rex, spec_word_from_public(res), rf, fallthrough)
                                    }
                                    None => {
                                        let rf = match sh_op {
                                            ShiftOp::Rol | ShiftOp::Ror => RelFlags {
                                                cf: SecBit::Secret,
                                                of: SecBit::Secret,
                                                ..rel.flags
                                            },
                                            _ => spec_flags_taint_arith(rel.flags.df),
                                        };
                                        spec_write_loc_ct(rel, loc, width, has_rex, spec_word_secret(), rf, fallthrough)
                                    }
                                }
                            }
                        }
                        None => None,
                    },
                    None => None,
                },
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_dshift_bt_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::DoubleShift { left, width, dst, src_reg, count } => {
            if src_reg >= 16u8 || width == Width::W8 {
                None
            } else {
                let raw_c_opt: Option<u8> = match count {
                    ShiftCount::Imm(c) => Some(c),
                    ShiftCount::Cl => match spec_read_reg_rel(rel.regs, 1u8, Width::W8, true).bytes[0] {
                        SecByte::Public(c) => Some(c),
                        _ => None,
                    },
                };
                match raw_c_opt {
                    None => None,
                    Some(raw_c) => {
                        let sw_s = spec_read_reg_rel(rel.regs, src_reg, width, true);
                        match spec_resolve_rm_ct(rel, dst, width, fallthrough) {
                            Some((loc, _dm)) => match spec_read_loc_ct(rel, loc, width, true) {
                                Some(sw_d) => {
                                    let cnt = (raw_c & spec_shift_mask(width)) as u64;
                                    let bits = spec_width_bits(width);
                                    if cnt == 0u64 {
                                        spec_write_loc_ct(rel, loc, width, true, sw_d, rel.flags, fallthrough)
                                    } else if cnt > bits {
                                        spec_write_loc_ct(rel, loc, width, true, spec_word_secret(), spec_flags_taint_arith(rel.flags.df), fallthrough)
                                    } else {
                                        match (spec_word_to_public(sw_d, width), spec_word_to_public(sw_s, width)) {
                                            (Some(vd), Some(vs)) => {
                                                let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
                                                let (res, f_out) = spec_compute_double_shift(left, width, vd, vs, raw_c, dummy_f);
                                                let rf = if cnt == bits {
                                                    spec_flags_taint_arith(rel.flags.df)
                                                } else {
                                                    RelFlags {
                                                        cf: SecBit::Public(f_out.cf),
                                                        pf: SecBit::Public(f_out.pf),
                                                        af: SecBit::Secret,
                                                        zf: SecBit::Public(f_out.zf),
                                                        sf: SecBit::Public(f_out.sf),
                                                        of: if cnt == 1u64 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                                                        df: rel.flags.df,
                                                    }
                                                };
                                                spec_write_loc_ct(rel, loc, width, true, spec_word_from_public(res), rf, fallthrough)
                                            }
                                            _ => {
                                                let rf = spec_flags_taint_arith(rel.flags.df);
                                                spec_write_loc_ct(rel, loc, width, true, spec_word_secret(), rf, fallthrough)
                                            }
                                        }
                                    }
                                }
                                None => None,
                            },
                            None => None,
                        }
                    }
                }
            }
        }
        X86Inst::BitTest { set_bit, width, base, bit_off } => {
            if width == Width::W8 || (matches!(base, RegOrMem::Mem(_)) && !matches!(bit_off, Operand::Imm(_))) {
                None
            } else {
                match (
                    spec_resolve_rm_ct(rel, base, width, fallthrough),
                    spec_read_operand_ct(rel, bit_off, width, true, fallthrough),
                ) {
                    (Some((loc, _dm)), Some((sw_b, None))) => match spec_read_loc_ct(rel, loc, width, true) {
                        Some(sw_a) => {
                            match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width)) {
                                (Some(va), Some(vb)) => {
                                    let bits = spec_width_bits(width);
                                    let bidx = vb & bits.wrapping_sub(1u64);
                                    let cf = ((va >> bidx) & 1u64) != 0u64;
                                    let rf = RelFlags {
                                        cf: SecBit::Public(cf),
                                        pf: SecBit::Secret,
                                        af: SecBit::Secret,
                                        zf: rel.flags.zf,
                                        sf: SecBit::Secret,
                                        of: SecBit::Secret,
                                        df: rel.flags.df,
                                    };
                                    if set_bit {
                                        let res = (va | (1u64 << bidx)) & spec_width_mask(width);
                                        spec_write_loc_ct(rel, loc, width, true, spec_word_from_public(res), rf, fallthrough)
                                    } else {
                                        Some(SpecRelState { flags: rf, rip: fallthrough, ..rel })
                                    }
                                }
                                _ => {
                                    let rf = RelFlags {
                                        cf: SecBit::Secret,
                                        pf: SecBit::Secret,
                                        af: SecBit::Secret,
                                        zf: rel.flags.zf,
                                        sf: SecBit::Secret,
                                        of: SecBit::Secret,
                                        df: rel.flags.df,
                                    };
                                    if set_bit {
                                        spec_write_loc_ct(rel, loc, width, true, spec_word_secret(), rf, fallthrough)
                                    } else {
                                        Some(SpecRelState { flags: rf, rip: fallthrough, ..rel })
                                    }
                                }
                            }
                        }
                        None => None,
                    },
                    _ => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_mul_div_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mul { signed, width, form } => {
            match form {
                MulForm::OneOp { src } => match spec_resolve_rm_ct(rel, src, width, fallthrough) {
                    Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, width, true) {
                        Some(sw_b) => {
                            let sw_a = spec_read_reg_rel(rel.regs, 0u8, width, true);
                            match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width)) {
                                (Some(va), Some(vb)) => {
                                    let (lo, hi, ovf) = spec_compute_mul128(signed, width, va, vb);
                                    let rf = RelFlags {
                                        cf: SecBit::Public(ovf),
                                        pf: SecBit::Secret,
                                        af: SecBit::Secret,
                                        zf: SecBit::Secret,
                                        sf: SecBit::Secret,
                                        of: SecBit::Public(ovf),
                                        df: rel.flags.df,
                                    };
                                    let regs_out = if width == Width::W8 {
                                        spec_write_reg_rel(rel.regs, 0u8, Width::W16, true, spec_word_from_public(lo))
                                    } else {
                                        let r1 = spec_write_reg_rel(rel.regs, 0u8, width, true, spec_word_from_public(lo));
                                        spec_write_reg_rel(r1, 2u8, width, true, spec_word_from_public(hi))
                                    };
                                    Some(SpecRelState { regs: regs_out, flags: rf, rip: fallthrough, ..rel })
                                }
                                _ => {
                                    let rf = spec_flags_taint_arith(rel.flags.df);
                                    let regs_out = if width == Width::W8 {
                                        spec_write_reg_rel(rel.regs, 0u8, Width::W16, true, spec_word_secret())
                                    } else {
                                        let r1 = spec_write_reg_rel(rel.regs, 0u8, width, true, spec_word_secret());
                                        spec_write_reg_rel(r1, 2u8, width, true, spec_word_secret())
                                    };
                                    Some(SpecRelState { regs: regs_out, flags: rf, rip: fallthrough, ..rel })
                                }
                            }
                        }
                        None => None,
                    },
                    None => None,
                },
                MulForm::TwoOp { dst_reg, src } => if dst_reg >= 16u8 || width == Width::W8 || !signed {
                    None
                } else {
                    match spec_resolve_rm_ct(rel, src, width, fallthrough) {
                        Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, width, true) {
                            Some(sw_b) => {
                                let sw_a = spec_read_reg_rel(rel.regs, dst_reg, width, true);
                                match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width)) {
                                    (Some(va), Some(vb)) => {
                                        let (lo, _hi, ovf) = spec_compute_mul128(true, width, va, vb);
                                        let rf = RelFlags {
                                            cf: SecBit::Public(ovf),
                                            pf: SecBit::Secret,
                                            af: SecBit::Secret,
                                            zf: SecBit::Secret,
                                            sf: SecBit::Secret,
                                            of: SecBit::Public(ovf),
                                            df: rel.flags.df,
                                        };
                                        Some(SpecRelState {
                                            regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_from_public(lo)),
                                            flags: rf,
                                            rip: fallthrough,
                                            ..rel
                                        })
                                    }
                                    _ => {
                                        let rf = spec_flags_taint_arith(rel.flags.df);
                                        Some(SpecRelState {
                                            regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_secret()),
                                            flags: rf,
                                            rip: fallthrough,
                                            ..rel
                                        })
                                    }
                                }
                            }
                            None => None,
                        },
                        None => None,
                    }
                },
                MulForm::ThreeOp { dst_reg, src, imm } => if dst_reg >= 16u8 || width == Width::W8 || !signed {
                    None
                } else {
                    match spec_resolve_rm_ct(rel, src, width, fallthrough) {
                        Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, width, true) {
                            Some(sw_a) => {
                                match spec_word_to_public(sw_a, width) {
                                    Some(va) => {
                                        let (lo, _hi, ovf) = spec_compute_mul128(true, width, va, imm);
                                        let rf = RelFlags {
                                            cf: SecBit::Public(ovf),
                                            pf: SecBit::Secret,
                                            af: SecBit::Secret,
                                            zf: SecBit::Secret,
                                            sf: SecBit::Secret,
                                            of: SecBit::Public(ovf),
                                            df: rel.flags.df,
                                        };
                                        Some(SpecRelState {
                                            regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_from_public(lo)),
                                            flags: rf,
                                            rip: fallthrough,
                                            ..rel
                                        })
                                    }
                                    None => {
                                        let rf = spec_flags_taint_arith(rel.flags.df);
                                        Some(SpecRelState {
                                            regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_secret()),
                                            flags: rf,
                                            rip: fallthrough,
                                            ..rel
                                        })
                                    }
                                }
                            }
                            None => None,
                        },
                        None => None,
                    }
                },
            }
        }
        X86Inst::Div { signed, width, src } => {
            match spec_resolve_rm_ct(rel, src, width, fallthrough) {
                Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, width, true) {
                    Some(sw_div) => {
                        let lo_opt = if width == Width::W8 {
                            spec_word_to_public(spec_read_reg_rel(rel.regs, 0u8, Width::W16, true), Width::W16)
                        } else {
                            spec_word_to_public(spec_read_reg_rel(rel.regs, 0u8, width, true), width)
                        };
                        let hi_opt = if width == Width::W8 {
                            Some(0u64)
                        } else {
                            spec_word_to_public(spec_read_reg_rel(rel.regs, 2u8, width, true), width)
                        };
                        match (lo_opt, hi_opt, spec_word_to_public(sw_div, width)) {
                            (Some(lo), Some(hi), Some(div_v)) => match spec_compute_div(signed, width, lo, hi, div_v) {
                                Some((q, r)) => {
                                    let regs_out = if width == Width::W8 {
                                        spec_write_reg_rel(rel.regs, 0u8, Width::W16, true, spec_word_from_public((q & 0xffu64) | ((r & 0xffu64) << 8u64)))
                                    } else {
                                        let r1 = spec_write_reg_rel(rel.regs, 0u8, width, true, spec_word_from_public(q));
                                        spec_write_reg_rel(r1, 2u8, width, true, spec_word_from_public(r))
                                    };
                                    let rf = spec_flags_taint_arith(rel.flags.df);
                                    Some(SpecRelState { regs: regs_out, flags: rf, rip: fallthrough, ..rel })
                                }
                                None => None,
                            },
                            _ => None,
                        }
                    }
                    None => None,
                },
                None => None,
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_misc_cond_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Bswap { width, reg } => {
            if reg >= 16u8 || (width != Width::W32 && width != Width::W64) {
                None
            } else {
                let sw = spec_read_reg_rel(rel.regs, reg, width, true);
                let out_sw = spec_bswap_rel(width, sw);
                Some(SpecRelState {
                    regs: spec_write_reg_rel(rel.regs, reg, width, true, out_sw),
                    rip: fallthrough,
                    ..rel
                })
            }
        }
        X86Inst::Setcc { cc, has_rex, dst } => {
            match spec_resolve_rm_ct(rel, dst, Width::W8, fallthrough) {
                Some((loc, _mw)) => {
                    let b0 = match spec_eval_cond_ct(rel.flags, cc) {
                        SecBit::Public(b) => SecByte::Public(if b { 1u8 } else { 0u8 }),
                        SecBit::Secret => SecByte::Secret,
                    };
                    let sw = SecWord {
                        bytes: [
                            b0, SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
                            SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
                        ],
                    };
                    spec_write_loc_ct(rel, loc, Width::W8, has_rex, sw, rel.flags, fallthrough)
                }
                None => None,
            }
        }
        X86Inst::Cmovcc { cc, width, dst_reg, src } => {
            if dst_reg >= 16u8 || width == Width::W8 {
                None
            } else {
                match spec_resolve_rm_ct(rel, src, width, fallthrough) {
                    Some((loc, _mr)) => match spec_read_loc_ct(rel, loc, width, true) {
                        Some(sw_s) => {
                            let sw_d = spec_read_reg_rel(rel.regs, dst_reg, width, true);
                            let out_sw = match spec_eval_cond_ct(rel.flags, cc) {
                                SecBit::Public(true) => sw_s,
                                SecBit::Public(false) => sw_d,
                                SecBit::Secret => spec_cmov_merge_word(sw_d, sw_s),
                            };
                            Some(SpecRelState {
                                regs: spec_write_reg_rel(rel.regs, dst_reg, width, true, out_sw),
                                rip: fallthrough,
                                ..rel
                            })
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_stack_branch_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { src_op } => {
            match (
                spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64),
                spec_read_operand_ct(rel, src_op, Width::W64, true, fallthrough),
            ) {
                (Some(rsp), Some((sw, _mr))) => {
                    let new_rsp = rsp.wrapping_sub(8u64);
                    match spec_write_mem_rel(rel, new_rsp, Width::W64, sw) {
                        Some(m) => Some(SpecRelState {
                            regs: spec_write_reg_rel(rel.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp)),
                            rip: fallthrough,
                            mem: m,
                            ..rel
                        }),
                        None => None,
                    }
                }
                _ => None,
            }
        }
        X86Inst::Pop { dst_reg } => {
            if dst_reg >= 16u8 {
                None
            } else {
                match spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64) {
                    Some(rsp) => match spec_read_mem_rel(rel, rsp, Width::W64) {
                        Some(sw) => {
                            let new_rsp = rsp.wrapping_add(8u64);
                            let r1 = spec_write_reg_rel(rel.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp));
                            let r2 = spec_write_reg_rel(r1, dst_reg, Width::W64, true, sw);
                            Some(SpecRelState { regs: r2, rip: fallthrough, ..rel })
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Leave => {
            match spec_word_to_public(spec_read_reg_rel(rel.regs, 5u8, Width::W64, true), Width::W64) {
                Some(rbp) => match spec_read_mem_rel(rel, rbp, Width::W64) {
                    Some(sw_rbp) => {
                        let new_rsp = rbp.wrapping_add(8u64);
                        let r1 = spec_write_reg_rel(rel.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp));
                        let r2 = spec_write_reg_rel(r1, 5u8, Width::W64, true, sw_rbp);
                        Some(SpecRelState { regs: r2, rip: fallthrough, ..rel })
                    }
                    None => None,
                },
                None => None,
            }
        }
        X86Inst::Jmp { target } => Some(SpecRelState { rip: target, ..rel }),
        X86Inst::Jcc { cc, target } => {
            match spec_eval_cond_ct(rel.flags, cc) {
                SecBit::Public(true) => Some(SpecRelState { rip: target, ..rel }),
                SecBit::Public(false) => Some(SpecRelState { rip: fallthrough, ..rel }),
                SecBit::Secret => None,
            }
        }
        X86Inst::Call { target } => {
            match spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64) {
                Some(rsp) => {
                    let new_rsp = rsp.wrapping_sub(8u64);
                    match spec_write_mem_rel(rel, new_rsp, Width::W64, spec_word_from_public(fallthrough)) {
                        Some(m) => Some(SpecRelState {
                            regs: spec_write_reg_rel(rel.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp)),
                            rip: target,
                            mem: m,
                            ..rel
                        }),
                        None => None,
                    }
                }
                None => None,
            }
        }
        X86Inst::Ret => {
            match spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64) {
                Some(rsp) => match spec_read_mem_rel(rel, rsp, Width::W64) {
                    Some(ret_sw) => match spec_word_to_public(ret_sw, Width::W64) {
                        Some(ret_addr) => {
                            let new_rsp = rsp.wrapping_add(8u64);
                            Some(SpecRelState {
                                regs: spec_write_reg_rel(rel.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp)),
                                rip: ret_addr,
                                ..rel
                            })
                        }
                        None => None,
                    },
                    None => None,
                },
                None => None,
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_rep_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::RepMovs { width } => {
            match (
                spec_word_to_public(spec_read_reg_rel(rel.regs, 1u8, Width::W64, true), Width::W64),
                rel.flags.df,
            ) {
                (Some(rcx), SecBit::Public(df)) => {
                    if rcx == 0u64 {
                        Some(SpecRelState { rip: fallthrough, ..rel })
                    } else {
                        match (
                            spec_word_to_public(spec_read_reg_rel(rel.regs, 6u8, Width::W64, true), Width::W64),
                            spec_word_to_public(spec_read_reg_rel(rel.regs, 7u8, Width::W64, true), Width::W64),
                        ) {
                            (Some(rsi), Some(rdi)) => {
                                let step = if df {
                                    0u64.wrapping_sub(spec_width_u8(width) as u64)
                                } else {
                                    spec_width_u8(width) as u64
                                };
                                match spec_read_mem_rel(rel, rsi, width) {
                                    Some(sw) => match spec_write_mem_rel(rel, rdi, width, sw) {
                                        Some(m) => {
                                            let r1 = spec_write_reg_rel(rel.regs, 6u8, Width::W64, true, spec_word_from_public(rsi.wrapping_add(step)));
                                            let r2 = spec_write_reg_rel(r1, 7u8, Width::W64, true, spec_word_from_public(rdi.wrapping_add(step)));
                                            let r3 = spec_write_reg_rel(r2, 1u8, Width::W64, true, spec_word_from_public(rcx.wrapping_sub(1u64)));
                                            Some(SpecRelState { regs: r3, rip: curr_rip, mem: m, ..rel })
                                        }
                                        None => None,
                                    },
                                    None => None,
                                }
                            }
                            _ => None,
                        }
                    }
                }
                _ => None,
            }
        }
        X86Inst::RepStos { width } => {
            match (
                spec_word_to_public(spec_read_reg_rel(rel.regs, 1u8, Width::W64, true), Width::W64),
                rel.flags.df,
            ) {
                (Some(rcx), SecBit::Public(df)) => {
                    if rcx == 0u64 {
                        Some(SpecRelState { rip: fallthrough, ..rel })
                    } else {
                        match spec_word_to_public(spec_read_reg_rel(rel.regs, 7u8, Width::W64, true), Width::W64) {
                            Some(rdi) => {
                                let step = if df {
                                    0u64.wrapping_sub(spec_width_u8(width) as u64)
                                } else {
                                    spec_width_u8(width) as u64
                                };
                                let sw_rax = spec_read_reg_rel(rel.regs, 0u8, width, true);
                                match spec_write_mem_rel(rel, rdi, width, sw_rax) {
                                    Some(m) => {
                                        let r1 = spec_write_reg_rel(rel.regs, 7u8, Width::W64, true, spec_word_from_public(rdi.wrapping_add(step)));
                                        let r2 = spec_write_reg_rel(r1, 1u8, Width::W64, true, spec_word_from_public(rcx.wrapping_sub(1u64)));
                                        Some(SpecRelState { regs: r2, rip: curr_rip, mem: m, ..rel })
                                    }
                                    None => None,
                                }
                            }
                            None => None,
                        }
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_port_out_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::PortOut { width, port } => {
            if width == Width::W64 {
                None
            } else {
                let port_ok = match port {
                    PortOperand::Imm(_) => true,
                    PortOperand::Dx => spec_word_to_public(spec_read_reg_rel(rel.regs, 2u8, Width::W16, true), Width::W16).is_some(),
                };
                if !port_ok {
                    None
                } else {
                    match spec_word_to_public(spec_read_reg_rel(rel.regs, 0u8, width, true), width) {
                        Some(_) => Some(SpecRelState { rip: fallthrough, ..rel }),
                        None => None,
                    }
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_port_in_ext_ct(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::PortIn { width, port } => {
            if width == Width::W64 {
                None
            } else {
                let port_ok = match port {
                    PortOperand::Imm(_) => true,
                    PortOperand::Dx => spec_word_to_public(spec_read_reg_rel(rel.regs, 2u8, Width::W16, true), Width::W16).is_some(),
                };
                if !port_ok {
                    None
                } else {
                    let in_val = (ext.port_in_val as u64) & spec_width_mask(width);
                    let next_regs = spec_write_reg_rel(rel.regs, 0u8, width, true, spec_word_from_public(in_val));
                    Some(SpecRelState { regs: next_regs, rip: fallthrough, ..rel })
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_rmw_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Xchg { width, has_rex, reg, rm } => {
            if reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_ct(rel, rm, width, fallthrough) {
                    Some((loc, _)) => match spec_read_loc_ct(rel, loc, width, has_rex) {
                        Some(sw_rm) => {
                            let sw_reg = spec_read_reg_rel(rel.regs, reg, width, has_rex);
                            match loc {
                                DstLoc::RegLoc(r2) => {
                                    let regs1 = spec_write_reg_rel(rel.regs, r2, width, has_rex, sw_reg);
                                    let regs2 = spec_write_reg_rel(regs1, reg, width, has_rex, sw_rm);
                                    Some(SpecRelState { regs: regs2, rip: fallthrough, ..rel })
                                }
                                DstLoc::MemLoc(_) => {
                                    let rel_reg = SpecRelState {
                                        regs: spec_write_reg_rel(rel.regs, reg, width, has_rex, sw_rm),
                                        ..rel
                                    };
                                    spec_write_loc_ct(rel_reg, loc, width, has_rex, sw_reg, rel.flags, fallthrough)
                                }
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Xadd { width, has_rex, dst, src_reg } => {
            if src_reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_ct(rel, dst, width, fallthrough) {
                    Some((loc, _)) => match spec_read_loc_ct(rel, loc, width, has_rex) {
                        Some(sw_d) => {
                            let sw_s = spec_read_reg_rel(rel.regs, src_reg, width, has_rex);
                            let (sw_sum, rf_out) = match (
                                spec_word_to_public(sw_d, width),
                                spec_word_to_public(sw_s, width),
                            ) {
                                (Some(vd), Some(vs)) => {
                                    let (sum, f_out) = spec_compute_alu(AluOp::Add, width, vd, vs, false, false);
                                    (
                                        spec_word_from_public(sum),
                                        RelFlags {
                                            cf: SecBit::Public(f_out.cf),
                                            pf: SecBit::Public(f_out.pf),
                                            af: SecBit::Public(f_out.af),
                                            zf: SecBit::Public(f_out.zf),
                                            sf: SecBit::Public(f_out.sf),
                                            of: SecBit::Public(f_out.of),
                                            df: rel.flags.df,
                                        },
                                    )
                                }
                                _ => (
                                    spec_word_secret(),
                                    RelFlags {
                                        cf: SecBit::Secret,
                                        pf: SecBit::Secret,
                                        af: SecBit::Secret,
                                        zf: SecBit::Secret,
                                        sf: SecBit::Secret,
                                        of: SecBit::Secret,
                                        df: rel.flags.df,
                                    },
                                ),
                            };
                            let rel_src = SpecRelState {
                                regs: spec_write_reg_rel(rel.regs, src_reg, width, has_rex, sw_d),
                                ..rel
                            };
                            spec_write_loc_ct(rel_src, loc, width, has_rex, sw_sum, rf_out, fallthrough)
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        X86Inst::Cmpxchg { width, has_rex, dst, src_reg } => {
            if src_reg >= 16u8 {
                None
            } else {
                match spec_resolve_rm_ct(rel, dst, width, fallthrough) {
                    Some((loc, _)) => match spec_read_loc_ct(rel, loc, width, has_rex) {
                        Some(sw_d) => {
                            let sw_s = spec_read_reg_rel(rel.regs, src_reg, width, has_rex);
                            let sw_acc = spec_read_reg_rel(rel.regs, 0u8, width, true);
                            match (
                                spec_word_to_public(sw_acc, width),
                                spec_word_to_public(sw_d, width),
                            ) {
                                (Some(v_acc), Some(vd)) => {
                                    let (_, f_out) = spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, false);
                                    let eq = f_out.zf;
                                    let rf_out = RelFlags {
                                        cf: SecBit::Public(f_out.cf),
                                        pf: SecBit::Public(f_out.pf),
                                        af: SecBit::Public(f_out.af),
                                        zf: SecBit::Public(f_out.zf),
                                        sf: SecBit::Public(f_out.sf),
                                        of: SecBit::Public(f_out.of),
                                        df: rel.flags.df,
                                    };
                                    match loc {
                                        DstLoc::MemLoc(_) => {
                                            let regs_acc = if eq {
                                                rel.regs
                                            } else {
                                                spec_write_reg_rel(rel.regs, 0u8, width, true, sw_d)
                                            };
                                            let rel_acc = SpecRelState { regs: regs_acc, ..rel };
                                            let sw_w = if eq { sw_s } else { sw_d };
                                            spec_write_loc_ct(rel_acc, loc, width, has_rex, sw_w, rf_out, fallthrough)
                                        }
                                        DstLoc::RegLoc(_) => {
                                            if eq {
                                                spec_write_loc_ct(rel, loc, width, has_rex, sw_s, rf_out, fallthrough)
                                            } else {
                                                let regs_acc = spec_write_reg_rel(rel.regs, 0u8, width, true, sw_d);
                                                Some(SpecRelState { regs: regs_acc, flags: rf_out, rip: fallthrough, ..rel })
                                            }
                                        }
                                    }
                                }
                                _ => None,
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_iret_ct(
    rel: SpecRelState,
) -> Option<SpecRelState> {
    match spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64) {
        Some(rsp) => {
            if (rsp as int) + 40 > (u64::MAX as int) + 1 {
                None
            } else {
                match (
                    spec_read_mem_rel(rel, rsp, Width::W64),
                    spec_read_mem_rel(rel, (rsp + 8) as u64, Width::W64),
                    spec_read_mem_rel(rel, (rsp + 16) as u64, Width::W64),
                    spec_read_mem_rel(rel, (rsp + 24) as u64, Width::W64),
                    spec_read_mem_rel(rel, (rsp + 32) as u64, Width::W64),
                ) {
                    (Some(sw_rip), Some(sw_cs), Some(sw_rflags), Some(sw_rsp), Some(sw_ss)) => {
                        match (
                            spec_word_to_public(sw_rip, Width::W64),
                            spec_word_to_public(sw_cs, Width::W64),
                            spec_word_to_public(sw_rsp, Width::W64),
                            spec_word_to_public(sw_ss, Width::W64),
                        ) {
                            (Some(new_rip), Some(new_cs), Some(new_rsp), Some(new_ss)) => {
                                if new_cs != KERNEL_CS_SEL || new_ss != KERNEL_SS_SEL {
                                    None
                                } else {
                                    let (next_flags, next_if) = match spec_word_to_public(sw_rflags, Width::W64) {
                                        Some(pub_rf) => {
                                            let (af, aif) = spec_unpack_rflags(pub_rf);
                                            (
                                                RelFlags {
                                                    cf: SecBit::Public(af.cf),
                                                    pf: SecBit::Public(af.pf),
                                                    af: SecBit::Public(af.af),
                                                    zf: SecBit::Public(af.zf),
                                                    sf: SecBit::Public(af.sf),
                                                    of: SecBit::Public(af.of),
                                                    df: SecBit::Public(af.df),
                                                },
                                                SecBit::Public(aif),
                                            )
                                        }
                                        None => (
                                            RelFlags {
                                                cf: SecBit::Secret,
                                                pf: SecBit::Secret,
                                                af: SecBit::Secret,
                                                zf: SecBit::Secret,
                                                sf: SecBit::Secret,
                                                of: SecBit::Secret,
                                                df: SecBit::Secret,
                                            },
                                            SecBit::Secret,
                                        ),
                                    };
                                    Some(SpecRelState {
                                        regs: spec_write_reg_rel(rel.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp)),
                                        flags: next_flags,
                                        if_flag: next_if,
                                        rip: new_rip,
                                        ..rel
                                    })
                                }
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
        }
        None => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_inst_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } =>
            spec_step_mov_basic_ct(inst, inst_len, rel),
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } =>
            spec_step_sext_lea_ct(inst, inst_len, rel),
        X86Inst::AluBin { .. } =>
            spec_step_alu_bin_ct(inst, inst_len, rel),
        X86Inst::AluUnary { .. } =>
            spec_step_alu_unary_ct(inst, inst_len, rel),
        X86Inst::Shift { .. } =>
            spec_step_shift_ct(inst, inst_len, rel),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } =>
            spec_step_dshift_bt_ct(inst, inst_len, rel),
        X86Inst::Mul { .. } | X86Inst::Div { .. } =>
            spec_step_mul_div_ct(inst, inst_len, rel),
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } =>
            spec_step_bmi2_adx_ct(inst, inst_len, rel),
        X86Inst::Simd(si) =>
            crate::isa::simd::spec_step_simd_ct(si, inst_len, rel),
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } =>
            spec_step_misc_cond_ct(inst, inst_len, rel),
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret =>
            spec_step_stack_branch_ct(inst, inst_len, rel),
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } =>
            spec_step_rep_ct(inst, inst_len, rel),
        X86Inst::PortOut { .. } =>
            spec_step_port_out_ct(inst, inst_len, rel),
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } =>
            spec_step_rmw_ct(inst, inst_len, rel),
        X86Inst::Iretq =>
            spec_step_iret_ct(rel),
        X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }
        | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2 =>
            None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_cpuid_rdtsc_ext_ct(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Cpuid => {
            match spec_word_to_public(spec_read_reg_rel(rel.regs, 0u8, Width::W32, true), Width::W32) {
                Some(eax_u64) => {
                    let leaf = (eax_u64 & 0xffff_ffffu64) as u32;
                    let ecx_ok = if spec_cpuid_leaf_uses_ecx(leaf) {
                        spec_word_to_public(spec_read_reg_rel(rel.regs, 1u8, Width::W32, true), Width::W32).is_some()
                    } else {
                        true
                    };
                    if !ecx_ok {
                        None
                    } else {
                        let r1 = spec_write_reg_rel(rel.regs, 0u8, Width::W32, true, spec_word_from_public(ext.cpuid_out.0 as u64));
                        let r2 = spec_write_reg_rel(r1, 3u8, Width::W32, true, spec_word_from_public(ext.cpuid_out.1 as u64));
                        let r3 = spec_write_reg_rel(r2, 1u8, Width::W32, true, spec_word_from_public(ext.cpuid_out.2 as u64));
                        let r4 = spec_write_reg_rel(r3, 2u8, Width::W32, true, spec_word_from_public(ext.cpuid_out.3 as u64));
                        Some(SpecRelState { regs: r4, rip: fallthrough, ..rel })
                    }
                }
                None => None,
            }
        }
        X86Inst::Rdtsc => {
            let lo = ext.rdtsc_val & 0xffff_ffffu64;
            let hi = (ext.rdtsc_val >> 32u64) & 0xffff_ffffu64;
            let r1 = spec_write_reg_rel(rel.regs, 0u8, Width::W32, true, spec_word_from_public(lo));
            let r2 = spec_write_reg_rel(r1, 2u8, Width::W32, true, spec_word_from_public(hi));
            Some(SpecRelState { regs: r2, rip: fallthrough, ..rel })
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_hw_rng_ext_ct(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => {
            if width == Width::W8 || dst_reg >= 16u8 {
                None
            } else {
                let next_regs = spec_write_reg_rel(rel.regs, dst_reg, width, true, spec_word_secret());
                let next_flags = RelFlags {
                    cf: SecBit::Public(ext.rng_ok),
                    pf: SecBit::Public(false),
                    af: SecBit::Public(false),
                    zf: SecBit::Public(false),
                    sf: SecBit::Public(false),
                    of: SecBit::Public(false),
                    df: rel.flags.df,
                };
                Some(SpecRelState {
                    regs: next_regs,
                    flags: next_flags,
                    rip: fallthrough,
                    ..rel
                })
            }
        }
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_hlt_ext_ct(
    inst_len: u64,
    ext: ExtStepInput,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match rel.if_flag {
        SecBit::Secret => None,
        SecBit::Public(false) => Some(rel),
        SecBit::Public(true) => {
            if !ext.irq_deliver {
                Some(rel)
            } else {
                match (
                    rel.irq_handler_rip,
                    spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64),
                ) {
                    (Some(h_rip), Some(old_rsp)) => {
                        let aligned_rsp = old_rsp & !0xfu64;
                        if aligned_rsp < 40u64 {
                            None
                        } else {
                            let frame_rsp = sub(aligned_rsp, 40u64);
                            if (frame_rsp as int) + 40 > (u64::MAX as int) + 1
                                || (exists|k: int| 0 <= k < 40 && !#[trigger] rel.mem_writable[(frame_rsp + k) as u64])
                                || (exists|k: int| 0 <= k < 40 && #[trigger] rel.mem_sink[(frame_rsp + k) as u64])
                            {
                                None
                            } else {
                                let r0 = SpecRelState { mem: spec_write_mem_rel(rel, frame_rsp, Width::W64, spec_word_from_public(fallthrough)).unwrap(), ..rel };
                                let r1 = SpecRelState { mem: spec_write_mem_rel(r0, (frame_rsp + 8) as u64, Width::W64, spec_word_from_public(KERNEL_CS_SEL)).unwrap(), ..r0 };
                                let r2 = SpecRelState { mem: spec_write_mem_rel(r1, (frame_rsp + 16) as u64, Width::W64, spec_word_secret()).unwrap(), ..r1 };
                                let r3 = SpecRelState { mem: spec_write_mem_rel(r2, (frame_rsp + 24) as u64, Width::W64, spec_word_from_public(old_rsp)).unwrap(), ..r2 };
                                let m4 = spec_write_mem_rel(r3, (frame_rsp + 32) as u64, Width::W64, spec_word_from_public(KERNEL_SS_SEL)).unwrap();
                                Some(SpecRelState {
                                    regs: spec_write_reg_rel(rel.regs, 4u8, Width::W64, true, spec_word_from_public(frame_rsp)),
                                    if_flag: SecBit::Public(false),
                                    rip: h_rip,
                                    mem: m4,
                                    ..rel
                                })
                            }
                        }
                    }
                    _ => None,
                }
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_step_inst_ext_ct(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel: SpecRelState,
) -> Option<SpecRelState> {
    match inst {
        X86Inst::PortIn { .. } => spec_step_port_in_ext_ct(inst, inst_len, ext, rel),
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => spec_step_hw_rng_ext_ct(inst, inst_len, ext, rel),
        X86Inst::Cpuid | X86Inst::Rdtsc => spec_step_cpuid_rdtsc_ext_ct(inst, inst_len, ext, rel),
        X86Inst::Hlt => spec_step_hlt_ext_ct(inst_len, ext, rel),
        _ => spec_step_inst_ct(inst, inst_len, rel),
    }
}

// ============================================================================
// Modular Soundness Lemmas
// ============================================================================

pub proof fn lemma_resolve_and_read_sound(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    rm: RegOrMem,
    w: Width,
    has_rex: bool,
    fallthrough: u64,
)
    requires
        rel_matches(rel, env, s),
        spec_resolve_rm_ct(rel, rm, w, fallthrough).is_some(),
    ensures
        spec_resolve_rm_concrete(s, rm, w, fallthrough) == spec_resolve_rm_ct(rel, rm, w, fallthrough),
        ({
            let (loc, _) = spec_resolve_rm_ct(rel, rm, w, fallthrough).unwrap();
            spec_read_loc_ct(rel, loc, w, has_rex).is_some() ==> (
                spec_read_loc_concrete(s, loc, w, has_rex).is_some()
                && spec_word_matches_concrete(
                    spec_read_loc_ct(rel, loc, w, has_rex).unwrap(),
                    env,
                    spec_read_loc_concrete(s, loc, w, has_rex).unwrap(),
                    w,
                )
                && (spec_word_to_public(spec_read_loc_ct(rel, loc, w, has_rex).unwrap(), w).is_some()
                    ==> spec_read_loc_concrete(s, loc, w, has_rex)
                        == spec_word_to_public(spec_read_loc_ct(rel, loc, w, has_rex).unwrap(), w))
            )
        }),
{
    match rm {
        RegOrMem::Reg(r) => {
            lemma_read_reg_rel_sound(rel, env, s, r, w, has_rex);
        }
        RegOrMem::Mem(addr) => {
            let ea = spec_eval_addr_ct(rel, addr, fallthrough).unwrap();
            lemma_eval_addr_ct_sound(rel, env, s, addr, fallthrough, ea);
            if let Some(sw) = spec_read_mem_rel(rel, ea, w) {
                lemma_read_mem_rel_sound(rel, env, s, ea, w, sw);
            }
        }
    }
}

pub proof fn lemma_read_operand_sound(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    op: Operand,
    w: Width,
    has_rex: bool,
    fallthrough: u64,
)
    requires
        rel_matches(rel, env, s),
        spec_read_operand_ct(rel, op, w, has_rex, fallthrough).is_some(),
    ensures
        ({
            let (sw, mr) = spec_read_operand_ct(rel, op, w, has_rex, fallthrough).unwrap();
            spec_read_operand_concrete(s, op, w, has_rex, fallthrough).is_some()
            && spec_read_operand_concrete(s, op, w, has_rex, fallthrough).unwrap().1 == mr
            && spec_word_matches_concrete(
                sw,
                env,
                spec_read_operand_concrete(s, op, w, has_rex, fallthrough).unwrap().0,
                w,
            )
            && (spec_word_to_public(sw, w).is_some()
                ==> spec_read_operand_concrete(s, op, w, has_rex, fallthrough).unwrap().0
                    == spec_word_to_public(sw, w).unwrap())
        }),
{
    match op {
        Operand::Imm(imm) => {
            reveal(spec_word_to_public);
            let mask = spec_width_mask(w);
            let mv = imm & mask;
            let b0 = spec_extract_byte(mv, 0);
            let b1 = spec_extract_byte(mv, 1);
            let b2 = spec_extract_byte(mv, 2);
            let b3 = spec_extract_byte(mv, 3);
            let b4 = spec_extract_byte(mv, 4);
            let b5 = spec_extract_byte(mv, 5);
            let b6 = spec_extract_byte(mv, 6);
            let b7 = spec_extract_byte(mv, 7);
            match w {
                Width::W8 => {
                    assert(spec_pack_u64(b0, 0, 0, 0, 0, 0, 0, 0) == mv) by (bit_vector)
                        requires mv == (imm & 0xffu64), b0 == ((mv & 0xffu64) as u8);
                }
                Width::W16 => {
                    assert(spec_pack_u64(b0, b1, 0, 0, 0, 0, 0, 0) == mv) by (bit_vector)
                        requires mv == (imm & 0xffffu64), b0 == ((mv & 0xffu64) as u8), b1 == (((mv >> 8u64) & 0xffu64) as u8);
                }
                Width::W32 => {
                    assert(spec_pack_u64(b0, b1, b2, b3, 0, 0, 0, 0) == mv) by (bit_vector)
                        requires
                            mv == (imm & 0xffff_ffffu64),
                            b0 == ((mv & 0xffu64) as u8),
                            b1 == (((mv >> 8u64) & 0xffu64) as u8),
                            b2 == (((mv >> 16u64) & 0xffu64) as u8),
                            b3 == (((mv >> 24u64) & 0xffu64) as u8);
                }
                Width::W64 => {
                    assert(spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) == mv) by (bit_vector)
                        requires
                            mv == (imm & 0xffff_ffff_ffff_ffffu64),
                            b0 == ((mv & 0xffu64) as u8),
                            b1 == (((mv >> 8u64) & 0xffu64) as u8),
                            b2 == (((mv >> 16u64) & 0xffu64) as u8),
                            b3 == (((mv >> 24u64) & 0xffu64) as u8),
                            b4 == (((mv >> 32u64) & 0xffu64) as u8),
                            b5 == (((mv >> 40u64) & 0xffu64) as u8),
                            b6 == (((mv >> 48u64) & 0xffu64) as u8),
                            b7 == (((mv >> 56u64) & 0xffu64) as u8);
                }
            }
        }
        Operand::Reg(r) => {
            lemma_read_reg_rel_sound(rel, env, s, r, w, has_rex);
        }
        Operand::Mem(addr) => {
            let ea = spec_eval_addr_ct(rel, addr, fallthrough).unwrap();
            lemma_eval_addr_ct_sound(rel, env, s, addr, fallthrough, ea);
            let sw = spec_read_mem_rel(rel, ea, w).unwrap();
            lemma_read_mem_rel_sound(rel, env, s, ea, w, sw);
        }
    }
}

pub proof fn lemma_attach_sink_write_mem_sound(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    ea: u64,
    w: Width,
    sw: SecWord,
    val: u64,
    m_rel: Map<u64, SecByte>,
)
    requires
        rel_matches(rel, env, s),
        spec_word_matches_concrete(sw, env, val, w),
        spec_write_mem_rel(rel, ea, w, sw) == Some(m_rel),
    ensures
        spec_write_mem_concrete(s, ea, w, val).is_some(),
        forall|a: u64| #[trigger] rel.mem_readable[a] ==> sec_byte_matches(
            m_rel[a],
            env,
            spec_write_mem_concrete(s, ea, w, val).unwrap()[a],
        ),
        forall|raw_obs: SpecObs|
            raw_obs.mem_write == Some((ea, spec_width_u8(w)))
            ==> #[trigger] spec_attach_sink_obs_concrete(
                s.mem_sink,
                spec_write_mem_concrete(s, ea, w, val).unwrap(),
                raw_obs,
            ) == spec_attach_sink_obs_rel(rel.mem_sink, m_rel, raw_obs),
{
    lemma_write_mem_rel_sound(rel, env, s, ea, w, sw, val, m_rel);
    let m_con = spec_write_mem_concrete(s, ea, w, val).unwrap();
    reveal(spec_write_mem_concrete);
    reveal(spec_write_mem_rel);
    reveal(spec_sink_write_obs);
    reveal(spec_sink_write_obs_rel);
    assert(spec_mem_range_ok(rel.mem_writable, ea, w));
    let b0 = m_con[ea];
    let b1 = if w.spec_bytes() >= 2 { m_con[(ea + 1) as u64] } else { 0u8 };
    let b2 = if w.spec_bytes() >= 4 { m_con[(ea + 2) as u64] } else { 0u8 };
    let b3 = if w.spec_bytes() >= 4 { m_con[(ea + 3) as u64] } else { 0u8 };
    let b4 = if w.spec_bytes() >= 8 { m_con[(ea + 4) as u64] } else { 0u8 };
    let b5 = if w.spec_bytes() >= 8 { m_con[(ea + 5) as u64] } else { 0u8 };
    let b6 = if w.spec_bytes() >= 8 { m_con[(ea + 6) as u64] } else { 0u8 };
    let b7 = if w.spec_bytes() >= 8 { m_con[(ea + 7) as u64] } else { 0u8 };
    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
    assert(spec_width_from_u8_obs(spec_width_u8(w)) == Some(w));
    assert(m_con[ea] == spec_extract_byte(val, 0));
    assert(m_rel[ea] == sw.bytes[0]);
    if w.spec_bytes() >= 2 {
        assert(m_con[(ea + 1) as u64] == spec_extract_byte(val, 1));
        assert(m_rel[(ea + 1) as u64] == sw.bytes[1]);
    }
    if w.spec_bytes() >= 4 {
        assert(m_con[(ea + 2) as u64] == spec_extract_byte(val, 2));
        assert(m_rel[(ea + 2) as u64] == sw.bytes[2]);
        assert(m_con[(ea + 3) as u64] == spec_extract_byte(val, 3));
        assert(m_rel[(ea + 3) as u64] == sw.bytes[3]);
    }
    if w.spec_bytes() >= 8 {
        assert(m_con[(ea + 4) as u64] == spec_extract_byte(val, 4));
        assert(m_rel[(ea + 4) as u64] == sw.bytes[4]);
        assert(m_con[(ea + 5) as u64] == spec_extract_byte(val, 5));
        assert(m_rel[(ea + 5) as u64] == sw.bytes[5]);
        assert(m_con[(ea + 6) as u64] == spec_extract_byte(val, 6));
        assert(m_rel[(ea + 6) as u64] == sw.bytes[6]);
        assert(m_con[(ea + 7) as u64] == spec_extract_byte(val, 7));
        assert(m_rel[(ea + 7) as u64] == sw.bytes[7]);
    }
}

pub proof fn lemma_write_loc_sound(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
    sw: SecWord,
    val: u64,
    rf: RelFlags,
    cf: ArchFlags,
    next_rip: u64,
    rel_post: SpecRelState,
)
    requires
        rel_matches(rel, env, s),
        spec_word_matches_concrete(sw, env, val, w),
        flags_match(rf, cf),
        spec_write_loc_ct(rel, loc, w, has_rex, sw, rf, next_rip) == Some(rel_post),
    ensures
        spec_write_loc_concrete(s, loc, w, has_rex, val, cf, next_rip).is_some(),
        rel_matches(rel_post, env, spec_write_loc_concrete(s, loc, w, has_rex, val, cf, next_rip).unwrap()),
        forall|raw_obs: SpecObs|
            raw_obs.mem_write == (match loc { DstLoc::RegLoc(_) => None, DstLoc::MemLoc(ea) => Some((ea, spec_width_u8(w))) })
            ==> #[trigger] spec_attach_sink_obs_concrete(
                s.mem_sink,
                spec_write_loc_concrete(s, loc, w, has_rex, val, cf, next_rip).unwrap().mem,
                raw_obs,
            ) == spec_attach_sink_obs_rel(rel.mem_sink, rel_post.mem, raw_obs),
{
    reveal(spec_write_loc_concrete);
    reveal(spec_write_loc_ct);
    match loc {
        DstLoc::RegLoc(r) => {
            lemma_write_reg_rel_sound(rel.regs, env, s.regs, r, w, has_rex, sw, val);
        }
        DstLoc::MemLoc(ea) => {
            let m = spec_write_mem_rel(rel, ea, w, sw).unwrap();
            lemma_attach_sink_write_mem_sound(rel, env, s, ea, w, sw, val, m);
        }
    }
}

pub proof fn lemma_word_from_public_matches(val: u64, env: Seq<u8>, w: Width)
    ensures
        spec_word_matches_concrete(spec_word_from_public(val), env, val, w),
{
}

pub proof fn lemma_word_secret_matches(val: u64, env: Seq<u8>, w: Width)
    ensures
        spec_word_matches_concrete(spec_word_secret(), env, val, w),
{
}

/// Single-Concrete-Run Refinement Lemma:
/// Whenever `spec_step_inst_ct` accepts `(inst, inst_len, rel_pre)` yielding `rel_post`,
/// there exists a deterministic leakage event `obs` (computed purely from `rel_pre`,
/// independent of secret inputs!) such that **every** concrete `x86_64` state `s`
/// matching `rel_pre` steps to `Some((s_next, obs))` with `rel_matches(rel_post, env, s_next)`.
#[verifier::opaque]
pub open spec fn spec_step_mov_basic_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mov { width, has_rex, dst, src_op } => {
            let (_, mw) = spec_resolve_rm_ct(rel, dst, width, fallthrough).unwrap();
            let (_, mr) = spec_read_operand_ct(rel, src_op, width, has_rex, fallthrough).unwrap();
            SpecObs { mem_read: mr, mem_write: mw, ..spec_obs_base(curr_rip, fallthrough) }
        }
        X86Inst::Movzx { src_width, src, .. } => {
            let (_, mr) = spec_resolve_rm_ct(rel, src, src_width, fallthrough).unwrap();
            SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_sext_lea_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Movsx { src_width, src, .. } => {
            let (_, mr) = spec_resolve_rm_ct(rel, src, src_width, fallthrough).unwrap();
            SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_alu_bin_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
            let (_, dm) = spec_resolve_rm_ct(rel, dst, width, fallthrough).unwrap();
            let (_, sm) = spec_read_operand_ct(rel, src_op, width, has_rex, fallthrough).unwrap();
            let mr = if dm.is_some() { dm } else { sm };
            let is_cmp_test = bin_op == AluOp::Cmp || bin_op == AluOp::Test;
            let mw = if is_cmp_test { None } else { dm };
            SpecObs { mem_read: mr, mem_write: mw, ..spec_obs_base(curr_rip, fallthrough) }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_alu_unary_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::AluUnary { width, dst, .. } => {
            let (_, dm) = spec_resolve_rm_ct(rel, dst, width, fallthrough).unwrap();
            SpecObs { mem_read: dm, mem_write: dm, ..spec_obs_base(curr_rip, fallthrough) }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_shift_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Shift { width, dst, count, .. } => {
            let (_, dm) = spec_resolve_rm_ct(rel, dst, width, fallthrough).unwrap();
            let dyn_sh = match count {
                ShiftCount::Imm(_) => None,
                ShiftCount::Cl => match spec_read_reg_rel(rel.regs, 1u8, Width::W8, true).bytes[0] {
                    SecByte::Public(c) => Some(c & spec_shift_mask(width)),
                    _ => None,
                },
            };
            SpecObs { mem_read: dm, mem_write: dm, dyn_shift: dyn_sh, ..spec_obs_base(curr_rip, fallthrough) }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_dshift_bt_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::DoubleShift { width, dst, count, .. } => {
            let (_, dm) = spec_resolve_rm_ct(rel, dst, width, fallthrough).unwrap();
            let dyn_sh = match count {
                ShiftCount::Imm(_) => None,
                ShiftCount::Cl => match spec_read_reg_rel(rel.regs, 1u8, Width::W8, true).bytes[0] {
                    SecByte::Public(c) => Some(c & spec_shift_mask(width)),
                    _ => None,
                },
            };
            SpecObs { mem_read: dm, mem_write: dm, dyn_shift: dyn_sh, ..spec_obs_base(curr_rip, fallthrough) }
        }
        X86Inst::BitTest { set_bit, width, base, .. } => {
            let (_, dm) = spec_resolve_rm_ct(rel, base, width, fallthrough).unwrap();
            let mw = if set_bit { dm } else { None };
            SpecObs { mem_read: dm, mem_write: mw, ..spec_obs_base(curr_rip, fallthrough) }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_mul_div_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mul { width, form, .. } => {
            let src = match form {
                MulForm::OneOp { src } => src,
                MulForm::TwoOp { src, .. } => src,
                MulForm::ThreeOp { src, .. } => src,
            };
            let (_, mr) = spec_resolve_rm_ct(rel, src, width, fallthrough).unwrap();
            SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) }
        }
        X86Inst::Div { width, src, .. } => {
            let (loc, mr) = spec_resolve_rm_ct(rel, src, width, fallthrough).unwrap();
            let sw_div = spec_read_loc_ct(rel, loc, width, true).unwrap();
            let div_v = spec_word_to_public(sw_div, width).unwrap();
            let lo = if width == Width::W8 {
                spec_word_to_public(spec_read_reg_rel(rel.regs, 0u8, Width::W16, true), Width::W16).unwrap()
            } else {
                spec_word_to_public(spec_read_reg_rel(rel.regs, 0u8, width, true), width).unwrap()
            };
            let hi = if width == Width::W8 {
                0u64
            } else {
                spec_word_to_public(spec_read_reg_rel(rel.regs, 2u8, width, true), width).unwrap()
            };
            SpecObs {
                mem_read: mr,
                var_time_operands: Some((lo, hi, div_v & spec_width_mask(width))),
                ..spec_obs_base(curr_rip, fallthrough)
            }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_misc_cond_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Setcc { dst, .. } => {
            let (_, mw) = spec_resolve_rm_ct(rel, dst, Width::W8, fallthrough).unwrap();
            SpecObs { mem_write: mw, ..spec_obs_base(curr_rip, fallthrough) }
        }
        X86Inst::Cmovcc { width, src, .. } => {
            let (_, mr) = spec_resolve_rm_ct(rel, src, width, fallthrough).unwrap();
            SpecObs { mem_read: mr, ..spec_obs_base(curr_rip, fallthrough) }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_stack_branch_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { src_op } => {
            let rsp = spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            let (_, mr) = spec_read_operand_ct(rel, src_op, Width::W64, true, fallthrough).unwrap();
            SpecObs { mem_read: mr, mem_write: Some((rsp.wrapping_sub(8u64), 8u8)), ..spec_obs_base(curr_rip, fallthrough) }
        }
        X86Inst::Pop { .. } => {
            let rsp = spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            SpecObs { mem_read: Some((rsp, 8u8)), ..spec_obs_base(curr_rip, fallthrough) }
        }
        X86Inst::Leave => {
            let rbp = spec_word_to_public(spec_read_reg_rel(rel.regs, 5u8, Width::W64, true), Width::W64).unwrap();
            SpecObs { mem_read: Some((rbp, 8u8)), ..spec_obs_base(curr_rip, fallthrough) }
        }
        X86Inst::Jmp { target } => spec_obs_base(curr_rip, target),
        X86Inst::Jcc { cc, target } => {
            let next = match spec_eval_cond_ct(rel.flags, cc) {
                SecBit::Public(true) => target,
                _ => fallthrough,
            };
            spec_obs_base(curr_rip, next)
        }
        X86Inst::Call { target } => {
            let rsp = spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            SpecObs { mem_write: Some((rsp.wrapping_sub(8u64), 8u8)), ..spec_obs_base(curr_rip, target) }
        }
        X86Inst::Ret => {
            let rsp = spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            let ret_sw = spec_read_mem_rel(rel, rsp, Width::W64).unwrap();
            let ret_addr = spec_word_to_public(ret_sw, Width::W64).unwrap();
            SpecObs { mem_read: Some((rsp, 8u8)), ..spec_obs_base(curr_rip, ret_addr) }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_rep_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::RepMovs { width } => {
            let rcx = spec_word_to_public(spec_read_reg_rel(rel.regs, 1u8, Width::W64, true), Width::W64).unwrap();
            let df = match rel.flags.df { SecBit::Public(b) => b, _ => false };
            if rcx == 0u64 {
                SpecObs { rep_active: Some((false, df)), ..spec_obs_base(curr_rip, fallthrough) }
            } else {
                let rsi = spec_word_to_public(spec_read_reg_rel(rel.regs, 6u8, Width::W64, true), Width::W64).unwrap();
                let rdi = spec_word_to_public(spec_read_reg_rel(rel.regs, 7u8, Width::W64, true), Width::W64).unwrap();
                SpecObs {
                    mem_read: Some((rsi, spec_width_u8(width))),
                    mem_write: Some((rdi, spec_width_u8(width))),
                    rep_active: Some((true, df)),
                    ..spec_obs_base(curr_rip, curr_rip)
                }
            }
        }
        X86Inst::RepStos { width } => {
            let rcx = spec_word_to_public(spec_read_reg_rel(rel.regs, 1u8, Width::W64, true), Width::W64).unwrap();
            let df = match rel.flags.df { SecBit::Public(b) => b, _ => false };
            if rcx == 0u64 {
                SpecObs { rep_active: Some((false, df)), ..spec_obs_base(curr_rip, fallthrough) }
            } else {
                let rdi = spec_word_to_public(spec_read_reg_rel(rel.regs, 7u8, Width::W64, true), Width::W64).unwrap();
                SpecObs {
                    mem_write: Some((rdi, spec_width_u8(width))),
                    rep_active: Some((true, df)),
                    ..spec_obs_base(curr_rip, curr_rip)
                }
            }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_port_io_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::PortIn { width, port } => {
            let port_u16 = match port {
                PortOperand::Imm(imm) => imm as u16,
                PortOperand::Dx => (spec_word_to_public(spec_read_reg_rel(rel.regs, 2u8, Width::W16, true), Width::W16).unwrap() & 0xffffu64) as u16,
            };
            SpecObs {
                port_io: Some(PortIoObs::In { port: port_u16, width }),
                ..spec_obs_base(curr_rip, fallthrough)
            }
        }
        X86Inst::PortOut { width, port } => {
            let port_u16 = match port {
                PortOperand::Imm(imm) => imm as u16,
                PortOperand::Dx => (spec_word_to_public(spec_read_reg_rel(rel.regs, 2u8, Width::W16, true), Width::W16).unwrap() & 0xffffu64) as u16,
            };
            let out_val = (spec_word_to_public(spec_read_reg_rel(rel.regs, 0u8, width, true), width).unwrap() & spec_width_mask(width)) as u32;
            SpecObs {
                port_io: Some(PortIoObs::Out { port: port_u16, width, val: out_val }),
                ..spec_obs_base(curr_rip, fallthrough)
            }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_cpuid_rdtsc_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Cpuid => {
            let leaf = (spec_word_to_public(spec_read_reg_rel(rel.regs, 0u8, Width::W32, true), Width::W32).unwrap() & 0xffff_ffffu64) as u32;
            let subleaf = if spec_cpuid_leaf_uses_ecx(leaf) {
                (spec_word_to_public(spec_read_reg_rel(rel.regs, 1u8, Width::W32, true), Width::W32).unwrap() & 0xffff_ffffu64) as u32
            } else {
                0u32
            };
            SpecObs {
                var_time_operands: Some((leaf as u64, subleaf as u64, 0u64)),
                ..spec_obs_base(curr_rip, fallthrough)
            }
        }
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_rmw_obs_ct(inst: X86Inst, inst_len: u64, rel: SpecRelState) -> SpecObs {
    let curr_rip = rel.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Xchg { width, rm, .. } => match spec_resolve_rm_ct(rel, rm, width, fallthrough) {
            Some((_, dm)) => SpecObs { mem_read: dm, mem_write: dm, ..spec_obs_base(curr_rip, fallthrough) },
            None => spec_obs_base(curr_rip, fallthrough),
        },
        X86Inst::Xadd { width, dst, .. } | X86Inst::Cmpxchg { width, dst, .. } =>
            match spec_resolve_rm_ct(rel, dst, width, fallthrough) {
                Some((_, dm)) => SpecObs { mem_read: dm, mem_write: dm, ..spec_obs_base(curr_rip, fallthrough) },
                None => spec_obs_base(curr_rip, fallthrough),
            },
        _ => spec_obs_base(curr_rip, fallthrough),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_iret_obs_ct(rel: SpecRelState) -> SpecObs {
    let rsp = spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64).unwrap();
    let new_rip = spec_word_to_public(spec_read_mem_rel(rel, rsp, Width::W64).unwrap(), Width::W64).unwrap();
    SpecObs {
        mem_read: Some((rsp, 40u8)),
        ..spec_obs_base(rel.rip, new_rip)
    }
}

#[verifier::opaque]
pub open spec fn spec_step_hlt_obs_ext_ct(
    inst_len: u64,
    ext: ExtStepInput,
    rel: SpecRelState,
) -> SpecObs {
    let curr_rip = rel.rip;
    match rel.if_flag {
        SecBit::Public(true) => {
            if !ext.irq_deliver {
                spec_obs_base(curr_rip, curr_rip)
            } else {
                let h_rip = rel.irq_handler_rip.unwrap();
                let old_rsp = spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64).unwrap();
                let frame_rsp = sub(old_rsp & !0xfu64, 40u64);
                SpecObs {
                    mem_write: Some((frame_rsp, 40u8)),
                    ..spec_obs_base(curr_rip, h_rip)
                }
            }
        }
        _ => spec_obs_base(curr_rip, curr_rip),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_obs_raw_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> SpecObs {
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } =>
            spec_step_mov_basic_obs_ct(inst, inst_len, rel),
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } =>
            spec_step_sext_lea_obs_ct(inst, inst_len, rel),
        X86Inst::AluBin { .. } =>
            spec_step_alu_bin_obs_ct(inst, inst_len, rel),
        X86Inst::AluUnary { .. } =>
            spec_step_alu_unary_obs_ct(inst, inst_len, rel),
        X86Inst::Shift { .. } =>
            spec_step_shift_obs_ct(inst, inst_len, rel),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } =>
            spec_step_dshift_bt_obs_ct(inst, inst_len, rel),
        X86Inst::Mul { .. } | X86Inst::Div { .. } =>
            spec_step_mul_div_obs_ct(inst, inst_len, rel),
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } =>
            spec_step_bmi2_adx_obs_ct(inst, inst_len, rel),
        X86Inst::Simd(si) =>
            crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel),
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } =>
            spec_step_misc_cond_obs_ct(inst, inst_len, rel),
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret =>
            spec_step_stack_branch_obs_ct(inst, inst_len, rel),
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } =>
            spec_step_rep_obs_ct(inst, inst_len, rel),
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } =>
            spec_step_port_io_obs_ct(inst, inst_len, rel),
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } =>
            spec_obs_base(rel.rip, rel.rip.wrapping_add(inst_len)),
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } =>
            spec_step_rmw_obs_ct(inst, inst_len, rel),
        X86Inst::Cpuid | X86Inst::Rdtsc =>
            spec_step_cpuid_rdtsc_obs_ct(inst, inst_len, rel),
        X86Inst::Iretq =>
            spec_step_iret_obs_ct(rel),
        X86Inst::Hlt | X86Inst::Ud2 =>
            spec_obs_base(rel.rip, rel.rip),
    }
}

#[verifier::opaque]
pub open spec fn spec_step_obs_ct(
    inst: X86Inst,
    inst_len: u64,
    rel: SpecRelState,
) -> SpecObs {
    let raw = spec_step_obs_raw_ct(inst, inst_len, rel);
    match spec_step_inst_ct(inst, inst_len, rel) {
        Some(rel_post) => spec_attach_sink_obs_rel(rel.mem_sink, rel_post.mem, raw),
        None => raw,
    }
}

#[verifier::opaque]
pub open spec fn spec_step_obs_ext_ct(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel: SpecRelState,
) -> SpecObs {
    let raw = match inst {
        X86Inst::Hlt => spec_step_hlt_obs_ext_ct(inst_len, ext, rel),
        _ => spec_step_obs_raw_ct(inst, inst_len, rel),
    };
    match spec_step_inst_ext_ct(inst, inst_len, ext, rel) {
        Some(rel_post) => spec_attach_sink_obs_rel(rel.mem_sink, rel_post.mem, raw),
        None => raw,
    }
}

pub proof fn lemma_write_mem_concrete_frame(s: SpecConcreteState, ea: u64, w: Width, val: u64)
    requires
        spec_write_mem_concrete(s, ea, w, val).is_some(),
    ensures
        (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1,
        forall|a: u64| !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()) ==>
            #[trigger] spec_write_mem_concrete(s, ea, w, val).unwrap()[a] == s.mem[a],
{
    reveal(spec_write_mem_concrete);
    assert(spec_mem_range_ok(s.mem_writable, ea, w));
    let m = spec_write_mem_concrete(s, ea, w, val).unwrap();
    assert forall|a: u64| !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()) implies
        #[trigger] m[a] == s.mem[a]
    by {
        assert(a != ea);
        if w.spec_bytes() >= 2 { assert(a != ((ea + 1) as u64)); }
        if w.spec_bytes() >= 4 {
            assert(a != ((ea + 2) as u64));
            assert(a != ((ea + 3) as u64));
        }
        if w.spec_bytes() >= 8 {
            assert(a != ((ea + 4) as u64));
            assert(a != ((ea + 5) as u64));
            assert(a != ((ea + 6) as u64));
            assert(a != ((ea + 7) as u64));
        }
    };
}

pub proof fn lemma_write_loc_concrete_frame(
    s: SpecConcreteState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
    val: u64,
    f_out: ArchFlags,
    next_rip: u64,
)
    requires
        spec_write_loc_concrete(s, loc, w, has_rex, val, f_out, next_rip).is_some(),
    ensures
        ({
            let s2 = spec_write_loc_concrete(s, loc, w, has_rex, val, f_out, next_rip).unwrap();
            match loc {
                DstLoc::RegLoc(_) => s2.mem == s.mem,
                DstLoc::MemLoc(ea) =>
                    (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((ea as int) <= (a as int) && (a as int) < (ea as int) + w.spec_bytes()) ==>
                        #[trigger] s2.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(spec_write_loc_concrete);
    if let DstLoc::MemLoc(ea) = loc {
        lemma_write_mem_concrete_frame(s, ea, w, val);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
proof fn lemma_eval_rmw_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            match obs.mem_write {
                None => s_next.mem == s.mem,
                Some((w_addr, w_len)) =>
                    (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                        #[trigger] s_next.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    let fallthrough = s.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Xchg { width, has_rex, reg, rm } => {
            let (loc, _) = spec_resolve_rm_concrete(s, rm, width, fallthrough).unwrap();
            let v_rm = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
            let v_reg = spec_read_reg_concrete(s.regs, reg, width, has_rex);
            if let DstLoc::MemLoc(_) = loc {
                let s_reg = SpecConcreteState {
                    regs: spec_write_reg_concrete(s.regs, reg, width, has_rex, v_rm),
                    ..s
                };
                reveal(spec_resolve_rm_concrete);
                lemma_write_loc_concrete_frame(s_reg, loc, width, has_rex, v_reg, s.flags, fallthrough);
            }
        }
        X86Inst::Xadd { width, has_rex, dst, src_reg } => {
            let (loc, _) = spec_resolve_rm_concrete(s, dst, width, fallthrough).unwrap();
            let vd = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
            let vs = spec_read_reg_concrete(s.regs, src_reg, width, has_rex);
            let (sum, f_out) = spec_compute_alu(AluOp::Add, width, vd, vs, false, s.flags.df);
            let s_src = SpecConcreteState {
                regs: spec_write_reg_concrete(s.regs, src_reg, width, has_rex, vd),
                ..s
            };
            reveal(spec_resolve_rm_concrete);
            lemma_write_loc_concrete_frame(s_src, loc, width, has_rex, sum, f_out, fallthrough);
        }
        X86Inst::Cmpxchg { width, has_rex, dst, src_reg } => {
            let (loc, _) = spec_resolve_rm_concrete(s, dst, width, fallthrough).unwrap();
            let vd = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
            let vs = spec_read_reg_concrete(s.regs, src_reg, width, has_rex);
            let v_acc = spec_read_reg_concrete(s.regs, 0u8, width, true);
            let (_, f_out) = spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, s.flags.df);
            let eq = f_out.zf;
            reveal(spec_resolve_rm_concrete);
            match loc {
                DstLoc::MemLoc(_) => {
                    let regs_acc = if eq {
                        s.regs
                    } else {
                        spec_write_reg_concrete(s.regs, 0u8, width, true, vd)
                    };
                    let s_acc = SpecConcreteState { regs: regs_acc, ..s };
                    let wval = if eq { vs } else { vd };
                    lemma_write_loc_concrete_frame(s_acc, loc, width, has_rex, wval, f_out, fallthrough);
                }
                DstLoc::RegLoc(_) => {
                    if eq {
                        lemma_write_loc_concrete_frame(s, loc, width, has_rex, vs, f_out, fallthrough);
                    }
                }
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_eval_shifts_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            match obs.mem_write {
                None => s_next.mem == s.mem,
                Some((w_addr, w_len)) =>
                    (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                        #[trigger] s_next.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    let fallthrough = s.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Shift { sh_op, width, has_rex, dst, count } => {
            reveal(eval_shift_spec);
            let raw_c = match count {
                ShiftCount::Imm(c) => c,
                ShiftCount::Cl => (spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8,
            };
            let (loc, _) = spec_resolve_rm_concrete(s, dst, width, fallthrough).unwrap();
            let va = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
            let (res, f_raw) = spec_compute_shift(sh_op, width, va, raw_c, s.flags);
            let cnt = (raw_c & spec_shift_mask(width)) as u64;
            let bits = spec_width_bits(width);
            let f_out = if cnt == 0u64 {
                f_raw
            } else if matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror) {
                ArchFlags { of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of }, ..f_raw }
            } else {
                ArchFlags {
                    cf: if cnt > bits { ext.undef_flags.cf } else { f_raw.cf },
                    af: ext.undef_flags.af,
                    of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                    ..f_raw
                }
            };
            reveal(spec_resolve_rm_concrete);
            lemma_write_loc_concrete_frame(s, loc, width, has_rex, res, f_out, fallthrough);
        }
        X86Inst::DoubleShift { left, width, dst, src_reg, count } => {
            reveal(eval_dshift_bt_spec);
            let raw_c = match count {
                ShiftCount::Imm(c) => c,
                ShiftCount::Cl => (spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8,
            };
            let vs = spec_read_reg_concrete(s.regs, src_reg, width, true);
            let (loc, _) = spec_resolve_rm_concrete(s, dst, width, fallthrough).unwrap();
            let vd = spec_read_loc_concrete(s, loc, width, true).unwrap();
            let cnt = (raw_c & spec_shift_mask(width)) as u64;
            let bits = spec_width_bits(width);
            let (res, f_out) = if cnt == 0u64 {
                spec_compute_double_shift(left, width, vd, vs, raw_c, s.flags)
            } else if cnt > bits {
                (
                    ext.undef_val & spec_width_mask(width),
                    ArchFlags {
                        cf: ext.undef_flags.cf,
                        pf: ext.undef_flags.pf,
                        af: ext.undef_flags.af,
                        zf: ext.undef_flags.zf,
                        sf: ext.undef_flags.sf,
                        of: ext.undef_flags.of,
                        df: s.flags.df,
                    },
                )
            } else {
                let (r, f_raw) = spec_compute_double_shift(left, width, vd, vs, raw_c, s.flags);
                (
                    r,
                    ArchFlags {
                        af: ext.undef_flags.af,
                        of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                        ..f_raw
                    },
                )
            };
            reveal(spec_resolve_rm_concrete);
            lemma_write_loc_concrete_frame(s, loc, width, true, res, f_out, fallthrough);
        }
        X86Inst::BitTest { set_bit, width, base, bit_off } => {
            reveal(eval_dshift_bt_spec);
            if set_bit {
                let (loc, _) = spec_resolve_rm_concrete(s, base, width, fallthrough).unwrap();
                let (vb, _) = spec_read_operand_concrete(s, bit_off, width, true, fallthrough).unwrap();
                let va = spec_read_loc_concrete(s, loc, width, true).unwrap();
                let bits = spec_width_bits(width);
                let bidx = vb & bits.wrapping_sub(1u64);
                let cf = ((va >> bidx) & 1u64) != 0u64;
                let f_out = ArchFlags {
                    cf,
                    pf: ext.undef_flags.pf,
                    af: ext.undef_flags.af,
                    zf: s.flags.zf,
                    sf: ext.undef_flags.sf,
                    of: ext.undef_flags.of,
                    df: s.flags.df,
                };
                let res = (va | (1u64 << bidx)) & spec_width_mask(width);
                reveal(spec_resolve_rm_concrete);
                lemma_write_loc_concrete_frame(s, loc, width, true, res, f_out, fallthrough);
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
proof fn lemma_eval_stack_rep_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(
            inst,
            X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
            | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }
        ),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            match obs.mem_write {
                None => s_next.mem == s.mem,
                Some((w_addr, w_len)) =>
                    (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                        #[trigger] s_next.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    let fallthrough = s.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { src_op } => {
            reveal(eval_stack_branch_spec);
            let (val, _) = spec_read_operand_concrete(s, src_op, Width::W64, true, fallthrough).unwrap();
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            lemma_write_mem_concrete_frame(s, rsp.wrapping_sub(8u64), Width::W64, val);
        }
        X86Inst::Pop { .. } | X86Inst::Leave | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Ret => {
            reveal(eval_stack_branch_spec);
        }
        X86Inst::Call { .. } => {
            reveal(eval_stack_branch_spec);
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            lemma_write_mem_concrete_frame(s, rsp.wrapping_sub(8u64), Width::W64, fallthrough);
        }
        X86Inst::RepMovs { width } => {
            reveal(eval_rep_spec);
            let rcx = spec_read_reg_concrete(s.regs, 1u8, Width::W64, true);
            if rcx != 0u64 {
                let rsi = spec_read_reg_concrete(s.regs, 6u8, Width::W64, true);
                let rdi = spec_read_reg_concrete(s.regs, 7u8, Width::W64, true);
                let val = spec_read_mem_concrete(s, rsi, width).unwrap();
                lemma_write_mem_concrete_frame(s, rdi, width, val);
            }
        }
        X86Inst::RepStos { width } => {
            reveal(eval_rep_spec);
            let rcx = spec_read_reg_concrete(s.regs, 1u8, Width::W64, true);
            if rcx != 0u64 {
                let rax = spec_read_reg_concrete(s.regs, 0u8, width, true);
                let rdi = spec_read_reg_concrete(s.regs, 7u8, Width::W64, true);
                lemma_write_mem_concrete_frame(s, rdi, width, rax);
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
proof fn lemma_eval_hlt_iret_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Hlt | X86Inst::Iretq),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            match obs.mem_write {
                None => s_next.mem == s.mem,
                Some((w_addr, w_len)) =>
                    (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                        #[trigger] s_next.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_hlt_iret_spec);
    let fallthrough = s.rip.wrapping_add(inst_len);
    if let X86Inst::Hlt = inst {
        if s.if_flag && ext.irq_deliver {
            let old_rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            let aligned_rsp = old_rsp & !0xfu64;
            let frame_rsp = sub(aligned_rsp, 40u64);
            let rflags = spec_pack_rflags(s.flags, true);
            assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[(frame_rsp + k) as u64] by {};
            assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[((frame_rsp + 8) as u64 + k) as u64] by {
                assert(((frame_rsp + 8) as u64 + k) as u64 == (frame_rsp + (8 + k)) as u64);
                assert(s.mem_writable[(frame_rsp + (8 + k)) as u64]);
            };
            assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[((frame_rsp + 16) as u64 + k) as u64] by {
                assert(((frame_rsp + 16) as u64 + k) as u64 == (frame_rsp + (16 + k)) as u64);
                assert(s.mem_writable[(frame_rsp + (16 + k)) as u64]);
            };
            assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[((frame_rsp + 24) as u64 + k) as u64] by {
                assert(((frame_rsp + 24) as u64 + k) as u64 == (frame_rsp + (24 + k)) as u64);
                assert(s.mem_writable[(frame_rsp + (24 + k)) as u64]);
            };
            assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[((frame_rsp + 32) as u64 + k) as u64] by {
                assert(((frame_rsp + 32) as u64 + k) as u64 == (frame_rsp + (32 + k)) as u64);
                assert(s.mem_writable[(frame_rsp + (32 + k)) as u64]);
            };
            reveal(spec_write_mem_concrete);
            let s0 = SpecConcreteState { mem: spec_write_mem_concrete(s, frame_rsp, Width::W64, fallthrough).unwrap(), ..s };
            let s1 = SpecConcreteState { mem: spec_write_mem_concrete(s0, (frame_rsp + 8) as u64, Width::W64, KERNEL_CS_SEL).unwrap(), ..s0 };
            let s2 = SpecConcreteState { mem: spec_write_mem_concrete(s1, (frame_rsp + 16) as u64, Width::W64, rflags).unwrap(), ..s1 };
            let s3 = SpecConcreteState { mem: spec_write_mem_concrete(s2, (frame_rsp + 24) as u64, Width::W64, old_rsp).unwrap(), ..s2 };
            lemma_write_mem_concrete_frame(s, frame_rsp, Width::W64, fallthrough);
            lemma_write_mem_concrete_frame(s0, (frame_rsp + 8) as u64, Width::W64, KERNEL_CS_SEL);
            lemma_write_mem_concrete_frame(s1, (frame_rsp + 16) as u64, Width::W64, rflags);
            lemma_write_mem_concrete_frame(s2, (frame_rsp + 24) as u64, Width::W64, old_rsp);
            lemma_write_mem_concrete_frame(s3, (frame_rsp + 32) as u64, Width::W64, KERNEL_SS_SEL);
        }
    }
}

/// Concrete Memory-Write Frame Lemma:
/// Whenever `eval_inst_ext_spec(inst, inst_len, ext, s) == Some((s_next, obs))`,
/// if `obs.mem_write == None`, `s_next.mem == s.mem`; if `obs.mem_write == Some((w_addr, w_len))`,
/// `(w_addr as int) + (w_len as int) <= u64::MAX + 1` and `s_next.mem[a] == s.mem[a]` for every
/// address `a` outside `[w_addr, w_addr + w_len)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_simd_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        matches!(inst, X86Inst::Simd(_)),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            match obs.mem_write {
                None => s_next.mem == s.mem,
                Some((w_addr, w_len)) =>
                    (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                        #[trigger] s_next.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(crate::isa::simd::eval_simd_inst_spec);
    if let X86Inst::Simd(si) = inst {
        use crate::isa::simd::SimdInst;
        match si {
            SimdInst::VmovdquStore { .. } | SimdInst::VmovdqaStore { .. } | SimdInst::Vextracti128 { dst_is_mem: true, .. } => {
                let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
                let (w_addr, w_len) = obs.mem_write.unwrap();
                assert forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) implies
                    #[trigger] s_next.mem[a] == s.mem[a]
                by {
                    lemma_all_u64_set_contains(a);
                };
            }
            SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. } | SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. } => {
                reveal(spec_write_mem_concrete);
            }
            _ => {}
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_eval_alu_bin_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        matches!(inst, X86Inst::AluBin { .. }),
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            match obs.mem_write {
                None => s_next.mem == s.mem,
                Some((w_addr, w_len)) =>
                    (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                        #[trigger] s_next.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_alu_bin_spec);
    let fallthrough = s.rip.wrapping_add(inst_len);
    if let X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } = inst {
        let is_cmp_test = bin_op == AluOp::Cmp || bin_op == AluOp::Test;
        if !is_cmp_test {
            let (loc, _) = spec_resolve_rm_concrete(s, dst, width, fallthrough).unwrap();
            let (vb, _) = spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough).unwrap();
            let va = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
            let (res, f_raw) = spec_compute_alu(bin_op, width, va, vb, s.flags.cf, s.flags.df);
            let is_logic = bin_op == AluOp::And || bin_op == AluOp::Or || bin_op == AluOp::Xor || bin_op == AluOp::Test;
            let f_out = if is_logic { ArchFlags { af: ext.undef_flags.af, ..f_raw } } else { f_raw };
            reveal(spec_resolve_rm_concrete);
            lemma_write_loc_concrete_frame(s, loc, width, has_rex, res, f_out, fallthrough);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_mov_unary_misc_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        matches!(
            inst,
            X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. }
            | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. }
            | X86Inst::AluUnary { .. }
            | X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. }
            | X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }
            | X86Inst::Ud2
        ),
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            match obs.mem_write {
                None => s_next.mem == s.mem,
                Some((w_addr, w_len)) =>
                    (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                        #[trigger] s_next.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    let fallthrough = s.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            reveal(eval_mov_basic_spec);
            if let X86Inst::Mov { width, has_rex, dst, src_op } = inst {
                let (loc, _) = spec_resolve_rm_concrete(s, dst, width, fallthrough).unwrap();
                let (val, _) = spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough).unwrap();
                reveal(spec_resolve_rm_concrete);
                lemma_write_loc_concrete_frame(s, loc, width, has_rex, val, s.flags, fallthrough);
            }
        }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            reveal(eval_sext_lea_spec);
        }
        X86Inst::AluUnary { un_op, width, has_rex, dst } => {
            reveal(eval_alu_unary_spec);
            let (loc, _) = spec_resolve_rm_concrete(s, dst, width, fallthrough).unwrap();
            let va = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
            let (res, f_out) = spec_compute_unary(un_op, width, va, s.flags);
            reveal(spec_resolve_rm_concrete);
            lemma_write_loc_concrete_frame(s, loc, width, has_rex, res, f_out, fallthrough);
        }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => {
            reveal(eval_bmi2_adx_spec);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            reveal(eval_misc_cond_spec);
            if let X86Inst::Setcc { cc, has_rex, dst } = inst {
                let (loc, _) = spec_resolve_rm_concrete(s, dst, Width::W8, fallthrough).unwrap();
                let b: u64 = if spec_eval_cond(s.flags, cc) { 1u64 } else { 0u64 };
                reveal(spec_resolve_rm_concrete);
                lemma_write_loc_concrete_frame(s, loc, Width::W8, has_rex, b, s.flags, fallthrough);
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_eval_inst_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
    ensures
        ({
            let (s_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            match obs.mem_write {
                None => s_next.mem == s.mem,
                Some((w_addr, w_len)) =>
                    (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                    && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                        #[trigger] s_next.mem[a] == s.mem[a]),
            }
        }),
{
    reveal(eval_inst_ext_spec);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. }
        | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. }
        | X86Inst::AluUnary { .. }
        | X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. }
        | X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }
        | X86Inst::Ud2 => {
            lemma_eval_mov_unary_misc_mem_write_frame(inst, inst_len, ext, s);
        }
        X86Inst::AluBin { .. } => {
            lemma_eval_alu_bin_mem_write_frame(inst, inst_len, ext, s);
        }
        X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            lemma_eval_shifts_mem_write_frame(inst, inst_len, ext, s);
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => {
            reveal(eval_mul_div_spec);
        }
        X86Inst::Simd(_) => {
            lemma_eval_simd_mem_write_frame(inst, inst_len, ext, s);
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
        | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => {
            lemma_eval_stack_rep_mem_write_frame(inst, inst_len, ext, s);
        }
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } => {
            reveal(eval_port_io_spec);
        }
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => {
            reveal(eval_hw_rng_spec);
        }
        X86Inst::Cpuid | X86Inst::Rdtsc => {
            reveal(eval_cpuid_rdtsc_spec);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            lemma_eval_rmw_mem_write_frame(inst, inst_len, ext, s);
        }
        X86Inst::Hlt | X86Inst::Iretq => {
            lemma_eval_hlt_iret_mem_write_frame(inst, inst_len, ext, s);
        }
    }
}


// ============================================================================
// Pure ISA Memory-Write Classification & Frame / Locality Lemmas
// ============================================================================

pub open spec fn spec_inst_writes_mem(inst: X86Inst) -> bool {
    match inst {
        X86Inst::Mov { dst: RegOrMem::Mem(_), .. }
        | X86Inst::AluUnary { dst: RegOrMem::Mem(_), .. }
        | X86Inst::Shift { dst: RegOrMem::Mem(_), .. }
        | X86Inst::DoubleShift { dst: RegOrMem::Mem(_), .. }
        | X86Inst::BitTest { set_bit: true, base: RegOrMem::Mem(_), .. }
        | X86Inst::Setcc { dst: RegOrMem::Mem(_), .. }
        | X86Inst::Push { .. }
        | X86Inst::RepMovs { .. }
        | X86Inst::RepStos { .. }
        | X86Inst::Call { .. }
        | X86Inst::Xchg { rm: RegOrMem::Mem(_), .. }
        | X86Inst::Xadd { dst: RegOrMem::Mem(_), .. }
        | X86Inst::Cmpxchg { dst: RegOrMem::Mem(_), .. } => true,
        X86Inst::AluBin { bin_op, dst: RegOrMem::Mem(_), .. } =>
            bin_op != AluOp::Cmp && bin_op != AluOp::Test,
        X86Inst::Simd(si) => matches!(
            si,
            crate::isa::simd::SimdInst::VmovdquStore { .. }
                | crate::isa::simd::SimdInst::VmovdqaStore { .. }
                | crate::isa::simd::SimdInst::Vextracti128 { dst_is_mem: true, .. }
                | crate::isa::simd::SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. }
                | crate::isa::simd::SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. }
        ),
        _ => false,
    }
}

/// Exec mirror of [`spec_inst_writes_mem`].
pub fn inst_writes_mem_exec(inst: X86Inst) -> (b: bool)
    ensures
        b == spec_inst_writes_mem(inst),
{
    match inst {
        X86Inst::Mov { dst: RegOrMem::Mem(_), .. }
        | X86Inst::AluUnary { dst: RegOrMem::Mem(_), .. }
        | X86Inst::Shift { dst: RegOrMem::Mem(_), .. }
        | X86Inst::DoubleShift { dst: RegOrMem::Mem(_), .. }
        | X86Inst::BitTest { set_bit: true, base: RegOrMem::Mem(_), .. }
        | X86Inst::Setcc { dst: RegOrMem::Mem(_), .. }
        | X86Inst::Push { .. }
        | X86Inst::RepMovs { .. }
        | X86Inst::RepStos { .. }
        | X86Inst::Call { .. }
        | X86Inst::Xchg { rm: RegOrMem::Mem(_), .. }
        | X86Inst::Xadd { dst: RegOrMem::Mem(_), .. }
        | X86Inst::Cmpxchg { dst: RegOrMem::Mem(_), .. } => true,
        X86Inst::AluBin { bin_op, dst: RegOrMem::Mem(_), .. } =>
            !matches!(bin_op, AluOp::Cmp | AluOp::Test),
        X86Inst::Simd(si) => matches!(
            si,
            crate::isa::simd::SimdInst::VmovdquStore { .. }
                | crate::isa::simd::SimdInst::VmovdqaStore { .. }
                | crate::isa::simd::SimdInst::Vextracti128 { dst_is_mem: true, .. }
                | crate::isa::simd::SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. }
                | crate::isa::simd::SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. }
        ),
        _ => false,
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_step_ct_mem_write_frame_alu(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
)
    requires
        spec_step_inst_ct(inst, inst_len, rel_pre).is_some(),
        match inst {
            X86Inst::AluBin { .. } | X86Inst::AluUnary { .. } => true,
            _ => false,
        },
    ensures
        ({
            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
            let raw_obs = spec_step_obs_raw_ct(inst, inst_len, rel_pre);
            let obs = spec_step_obs_ct(inst, inst_len, rel_pre);
            obs.mem_write == raw_obs.mem_write
                && match raw_obs.mem_write {
                    None => rel_step.mem == rel_pre.mem,
                    Some((w_addr, w_len)) =>
                        (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                        && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                            #[trigger] rel_step.mem[a] == rel_pre.mem[a]),
                }
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_write_loc_ct);
    reveal(spec_write_mem_rel);
    reveal(spec_read_mem_rel);
    match inst {
        X86Inst::AluBin { .. } => {
            reveal(spec_step_alu_bin_ct);
            reveal(spec_step_alu_bin_obs_ct);
        }
        X86Inst::AluUnary { .. } => {
            reveal(spec_step_alu_unary_ct);
            reveal(spec_step_alu_unary_obs_ct);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_step_ct_mem_write_frame_shift(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
)
    requires
        spec_step_inst_ct(inst, inst_len, rel_pre).is_some(),
        match inst {
            X86Inst::Shift { .. }
            | X86Inst::DoubleShift { .. }
            | X86Inst::BitTest { .. } => true,
            _ => false,
        },
    ensures
        ({
            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
            let raw_obs = spec_step_obs_raw_ct(inst, inst_len, rel_pre);
            let obs = spec_step_obs_ct(inst, inst_len, rel_pre);
            obs.mem_write == raw_obs.mem_write
                && match raw_obs.mem_write {
                    None => rel_step.mem == rel_pre.mem,
                    Some((w_addr, w_len)) =>
                        (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                        && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                            #[trigger] rel_step.mem[a] == rel_pre.mem[a]),
                }
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_write_loc_ct);
    reveal(spec_write_mem_rel);
    reveal(spec_read_mem_rel);
    match inst {
        X86Inst::Shift { .. } => {
            reveal(spec_step_shift_ct);
            reveal(spec_step_shift_obs_ct);
        }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            reveal(spec_step_dshift_bt_ct);
            reveal(spec_step_dshift_bt_obs_ct);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_step_ct_mem_write_frame_stack_rep_rmw(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
)
    requires
        spec_step_inst_ct(inst, inst_len, rel_pre).is_some(),
        match inst {
            X86Inst::Push { .. }
            | X86Inst::Pop { .. }
            | X86Inst::Leave
            | X86Inst::Jmp { .. }
            | X86Inst::Jcc { .. }
            | X86Inst::Call { .. }
            | X86Inst::Ret
            | X86Inst::RepMovs { .. }
            | X86Inst::RepStos { .. }
            | X86Inst::Iretq
            | X86Inst::Xchg { .. }
            | X86Inst::Xadd { .. }
            | X86Inst::Cmpxchg { .. } => true,
            _ => false,
        },
    ensures
        ({
            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
            let raw_obs = spec_step_obs_raw_ct(inst, inst_len, rel_pre);
            let obs = spec_step_obs_ct(inst, inst_len, rel_pre);
            obs.mem_write == raw_obs.mem_write
                && match raw_obs.mem_write {
                    None => rel_step.mem == rel_pre.mem,
                    Some((w_addr, w_len)) =>
                        (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                        && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                            #[trigger] rel_step.mem[a] == rel_pre.mem[a]),
                }
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_write_loc_ct);
    reveal(spec_write_mem_rel);
    reveal(spec_read_mem_rel);
    match inst {
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            reveal(spec_step_stack_branch_ct);
            reveal(spec_step_stack_branch_obs_ct);
        }
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => {
            reveal(spec_step_rep_ct);
            reveal(spec_step_rep_obs_ct);
        }
        X86Inst::Iretq => {
            reveal(spec_step_iret_ct);
            reveal(spec_step_iret_obs_ct);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            reveal(spec_step_rmw_ct);
            reveal(spec_step_rmw_obs_ct);
        }
        _ => {}
    }
}

/// Relates `spec_step_inst_ct` memory updates to `spec_step_obs_ct` (`mem_write`), proving:
/// - `mem_write == None` implies `rel_step.mem == rel_pre.mem`;
/// - `mem_write == Some((w_ea, w_u8))` implies `rel_step.mem[a] == rel_pre.mem[a]` outside `[w_ea, w_ea + w_u8)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_step_ct_mem_write_frame_simd(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
)
    requires
        spec_step_inst_ct(inst, inst_len, rel_pre).is_some(),
        matches!(inst, X86Inst::Simd(_)),
    ensures
        ({
            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
            let raw_obs = spec_step_obs_raw_ct(inst, inst_len, rel_pre);
            let obs = spec_step_obs_ct(inst, inst_len, rel_pre);
            obs.mem_write == raw_obs.mem_write
                && match raw_obs.mem_write {
                    None => rel_step.mem == rel_pre.mem,
                    Some((w_addr, w_len)) =>
                        (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                        && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                            #[trigger] rel_step.mem[a] == rel_pre.mem[a]),
                }
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(crate::isa::simd::spec_step_simd_ct);
    reveal(crate::isa::simd::spec_step_simd_obs_ct);
    if let X86Inst::Simd(si) = inst {
        use crate::isa::simd::SimdInst;
        match si {
            SimdInst::VmovdquStore { .. } | SimdInst::VmovdqaStore { .. } | SimdInst::Vextracti128 { dst_is_mem: true, .. } => {
                let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                let raw_obs = spec_step_obs_raw_ct(inst, inst_len, rel_pre);
                let (w_addr, w_len) = raw_obs.mem_write.unwrap();
                assert forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) implies
                    #[trigger] rel_step.mem[a] == rel_pre.mem[a]
                by {
                    lemma_all_u64_set_contains(a);
                };
            }
            SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(_), .. } | SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(_), .. } => {
                reveal(spec_write_mem_rel);
            }
            _ => {}
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub proof fn lemma_step_ct_mem_write_frame(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
)
    requires
        spec_step_inst_ct(inst, inst_len, rel_pre).is_some(),
    ensures
        ({
            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
            let raw_obs = spec_step_obs_raw_ct(inst, inst_len, rel_pre);
            let obs = spec_step_obs_ct(inst, inst_len, rel_pre);
            obs.mem_write == raw_obs.mem_write
                && match raw_obs.mem_write {
                    None => rel_step.mem == rel_pre.mem,
                    Some((w_addr, w_len)) =>
                        (w_addr as int) + (w_len as int) <= (u64::MAX as int) + 1
                        && (forall|a: u64| !((w_addr as int) <= (a as int) && (a as int) < (w_addr as int) + (w_len as int)) ==>
                            #[trigger] rel_step.mem[a] == rel_pre.mem[a]),
                }
        }),
{
    match inst {
        X86Inst::AluBin { .. } | X86Inst::AluUnary { .. } => {
            lemma_step_ct_mem_write_frame_alu(inst, inst_len, rel_pre);
        }
        X86Inst::Shift { .. }
        | X86Inst::DoubleShift { .. }
        | X86Inst::BitTest { .. } => {
            lemma_step_ct_mem_write_frame_shift(inst, inst_len, rel_pre);
        }
        X86Inst::Push { .. }
        | X86Inst::Pop { .. }
        | X86Inst::Leave
        | X86Inst::Jmp { .. }
        | X86Inst::Jcc { .. }
        | X86Inst::Call { .. }
        | X86Inst::Ret
        | X86Inst::RepMovs { .. }
        | X86Inst::RepStos { .. }
        | X86Inst::Iretq
        | X86Inst::Xchg { .. }
        | X86Inst::Xadd { .. }
        | X86Inst::Cmpxchg { .. } => {
            lemma_step_ct_mem_write_frame_stack_rep_rmw(inst, inst_len, rel_pre);
        }
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            reveal(spec_step_inst_ct);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_write_loc_ct);
            reveal(spec_write_mem_rel);
            reveal(spec_read_mem_rel);
            reveal(spec_step_mov_basic_ct);
            reveal(spec_step_mov_basic_obs_ct);
        }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            reveal(spec_step_inst_ct);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_read_mem_rel);
            reveal(spec_step_sext_lea_ct);
            reveal(spec_step_sext_lea_obs_ct);
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => {
            reveal(spec_step_inst_ct);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_read_mem_rel);
            reveal(spec_step_mul_div_ct);
            reveal(spec_step_mul_div_obs_ct);
        }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => {
            reveal(spec_step_inst_ct);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_read_mem_rel);
            reveal(spec_step_bmi2_adx_ct);
            reveal(spec_step_bmi2_adx_obs_ct);
        }
        X86Inst::Simd(_) => {
            lemma_step_ct_mem_write_frame_simd(inst, inst_len, rel_pre);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            reveal(spec_step_inst_ct);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_write_loc_ct);
            reveal(spec_write_mem_rel);
            reveal(spec_read_mem_rel);
            reveal(spec_step_misc_cond_ct);
            reveal(spec_step_misc_cond_obs_ct);
        }
        X86Inst::PortOut { .. } => {
            reveal(spec_step_inst_ct);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_port_out_ct);
            reveal(spec_step_port_io_obs_ct);
        }
        _ => {
            reveal(spec_step_inst_ct);
        }
    }
}

proof fn lemma_read_mem_concrete_local(
    s_a: SpecConcreteState,
    s_b: SpecConcreteState,
    ea: u64,
    w_ld: Width,
)
    requires
        s_a.mem_readable == s_b.mem_readable,
        (ea as int) + w_ld.spec_bytes() <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < w_ld.spec_bytes() ==>
            #[trigger] s_a.mem[(ea + k) as u64] == s_b.mem[(ea + k) as u64],
    ensures
        spec_read_mem_concrete(s_a, ea, w_ld) == spec_read_mem_concrete(s_b, ea, w_ld),
{
    reveal(spec_read_mem_concrete);
    assert((ea + 0) as u64 == ea);
    assert(s_a.mem[ea] == s_b.mem[ea]);
    if w_ld.spec_bytes() >= 2 {
        assert(s_a.mem[(ea + 1) as u64] == s_b.mem[(ea + 1) as u64]);
    }
    if w_ld.spec_bytes() >= 4 {
        assert(s_a.mem[(ea + 2) as u64] == s_b.mem[(ea + 2) as u64]);
        assert(s_a.mem[(ea + 3) as u64] == s_b.mem[(ea + 3) as u64]);
    }
    if w_ld.spec_bytes() >= 8 {
        assert(s_a.mem[(ea + 4) as u64] == s_b.mem[(ea + 4) as u64]);
        assert(s_a.mem[(ea + 5) as u64] == s_b.mem[(ea + 5) as u64]);
        assert(s_a.mem[(ea + 6) as u64] == s_b.mem[(ea + 6) as u64]);
        assert(s_a.mem[(ea + 7) as u64] == s_b.mem[(ea + 7) as u64]);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_eval_pure_read_local_mem_mov_alu(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_a: SpecConcreteState,
    s_b: SpecConcreteState,
    w_ld: Width,
    ea: u64,
)
    requires
        !spec_inst_writes_mem(inst),
        s_a.regs == s_b.regs,
        s_a.flags == s_b.flags,
        s_a.if_flag == s_b.if_flag,
        s_a.rip == s_b.rip,
        s_a.irq_handler_rip == s_b.irq_handler_rip,
        s_a.mem_readable == s_b.mem_readable,
        s_a.mem_writable == s_b.mem_writable,
        s_a.mem_sink == s_b.mem_sink,
        s_a.mem_dma == s_b.mem_dma,
        (ea as int) + w_ld.spec_bytes() <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < w_ld.spec_bytes() ==>
            #[trigger] s_a.mem[(ea + k) as u64] == s_b.mem[(ea + k) as u64],
        ({
            let fallthrough = s_a.rip.wrapping_add(inst_len);
            match inst {
                X86Inst::Mov { width, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(addr), .. } =>
                    dr < 16u8 && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::Movzx { src_width, dst_width, dst_reg, src: RegOrMem::Mem(addr), .. }
                | X86Inst::Movsx { src_width, dst_width, dst_reg, src: RegOrMem::Mem(addr), .. } =>
                    dst_reg < 16u8 && src_width.spec_bytes() < dst_width.spec_bytes()
                    && w_ld == src_width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::AluBin { width, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(addr), .. } =>
                    dr < 16u8 && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::AluBin { bin_op, width, dst: RegOrMem::Mem(addr), src_op, .. } =>
                    (bin_op == AluOp::Cmp || bin_op == AluOp::Test)
                    && !matches!(src_op, Operand::Mem(_))
                    && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                _ => false,
            }
        }),
        eval_inst_ext_spec(inst, inst_len, ext, s_b).is_some(),
    ensures
        ({
            let (sb_next, ob_b) = eval_inst_ext_spec(inst, inst_len, ext, s_b).unwrap();
            eval_inst_ext_spec(inst, inst_len, ext, s_a).is_some()
            && ({
                let (sa_next, ob_a) = eval_inst_ext_spec(inst, inst_len, ext, s_a).unwrap();
                ob_a == ob_b
                    && sa_next.regs == sb_next.regs
                    && sa_next.flags == sb_next.flags
                    && sa_next.if_flag == sb_next.if_flag
                    && sa_next.rip == sb_next.rip
                    && sa_next.irq_handler_rip == sb_next.irq_handler_rip
                    && sa_next.mem == s_a.mem
                    && sa_next.mem_readable == s_a.mem_readable
                    && sa_next.mem_writable == s_a.mem_writable
                    && sa_next.mem_sink == s_a.mem_sink
                    && sa_next.mem_dma == s_a.mem_dma
            })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_write_loc_concrete);
    lemma_read_mem_concrete_local(s_a, s_b, ea, w_ld);
    match inst {
        X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            reveal(eval_mov_basic_spec);
        }
        X86Inst::Movsx { .. } => {
            reveal(eval_sext_lea_spec);
        }
        X86Inst::AluBin { .. } => {
            reveal(eval_alu_bin_spec);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_eval_pure_read_local_mem_other(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_a: SpecConcreteState,
    s_b: SpecConcreteState,
    w_ld: Width,
    ea: u64,
)
    requires
        !spec_inst_writes_mem(inst),
        s_a.regs == s_b.regs,
        s_a.flags == s_b.flags,
        s_a.if_flag == s_b.if_flag,
        s_a.rip == s_b.rip,
        s_a.irq_handler_rip == s_b.irq_handler_rip,
        s_a.mem_readable == s_b.mem_readable,
        s_a.mem_writable == s_b.mem_writable,
        s_a.mem_sink == s_b.mem_sink,
        s_a.mem_dma == s_b.mem_dma,
        (ea as int) + w_ld.spec_bytes() <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < w_ld.spec_bytes() ==>
            #[trigger] s_a.mem[(ea + k) as u64] == s_b.mem[(ea + k) as u64],
        ({
            let fallthrough = s_a.rip.wrapping_add(inst_len);
            match inst {
                X86Inst::Cmovcc { width, dst_reg, src: RegOrMem::Mem(addr), .. } =>
                    dst_reg < 16u8 && width != Width::W8
                    && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::Mul { width, form, .. } => {
                    let addr_opt = match form {
                        MulForm::OneOp { src: RegOrMem::Mem(a) }
                        | MulForm::TwoOp { src: RegOrMem::Mem(a), .. }
                        | MulForm::ThreeOp { src: RegOrMem::Mem(a), .. } => Some(a),
                        _ => None,
                    };
                    addr_opt.is_some() && w_ld == width
                        && spec_eval_addr_concrete(s_a, addr_opt.unwrap(), fallthrough) == Some(ea)
                }
                X86Inst::Pop { dst_reg } =>
                    dst_reg < 16u8 && w_ld == Width::W64
                    && spec_read_reg_concrete(s_a.regs, 4u8, Width::W64, true) == ea,
                X86Inst::Leave =>
                    w_ld == Width::W64
                    && spec_read_reg_concrete(s_a.regs, 5u8, Width::W64, true) == ea,
                X86Inst::BitTest { set_bit: false, width, base: RegOrMem::Mem(addr), bit_off, .. } =>
                    !matches!(bit_off, Operand::Mem(_))
                    && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                _ => false,
            }
        }),
        eval_inst_ext_spec(inst, inst_len, ext, s_b).is_some(),
    ensures
        ({
            let (sb_next, ob_b) = eval_inst_ext_spec(inst, inst_len, ext, s_b).unwrap();
            eval_inst_ext_spec(inst, inst_len, ext, s_a).is_some()
            && ({
                let (sa_next, ob_a) = eval_inst_ext_spec(inst, inst_len, ext, s_a).unwrap();
                ob_a == ob_b
                    && sa_next.regs == sb_next.regs
                    && sa_next.flags == sb_next.flags
                    && sa_next.if_flag == sb_next.if_flag
                    && sa_next.rip == sb_next.rip
                    && sa_next.irq_handler_rip == sb_next.irq_handler_rip
                    && sa_next.mem == s_a.mem
                    && sa_next.mem_readable == s_a.mem_readable
                    && sa_next.mem_writable == s_a.mem_writable
                    && sa_next.mem_sink == s_a.mem_sink
                    && sa_next.mem_dma == s_a.mem_dma
            })
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    lemma_read_mem_concrete_local(s_a, s_b, ea, w_ld);
    match inst {
        X86Inst::BitTest { .. } => {
            reveal(eval_dshift_bt_spec);
        }
        X86Inst::Mul { .. } => {
            reveal(eval_mul_div_spec);
        }
        X86Inst::Cmovcc { .. } => {
            reveal(eval_misc_cond_spec);
        }
        X86Inst::Pop { .. } | X86Inst::Leave => {
            reveal(eval_stack_branch_spec);
        }
        _ => {}
    }
}

/// Branch B locality lemma: when `s_a` and `s_b` agree on all fields except `mem`, AND agree on
/// `mem` over the single read slice `[ea, ea + w_ld.spec_bytes())`, any pure-read instruction in
/// `pub_load_mem_cert` behaves identically on `s_a` and `s_b`, emits `obs_a == obs_b`, and leaves `mem` unchanged.
#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub proof fn lemma_eval_pure_read_local_mem(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_a: SpecConcreteState,
    s_b: SpecConcreteState,
    w_ld: Width,
    ea: u64,
)
    requires
        !spec_inst_writes_mem(inst),
        s_a.regs == s_b.regs,
        s_a.flags == s_b.flags,
        s_a.if_flag == s_b.if_flag,
        s_a.rip == s_b.rip,
        s_a.irq_handler_rip == s_b.irq_handler_rip,
        s_a.mem_readable == s_b.mem_readable,
        s_a.mem_writable == s_b.mem_writable,
        s_a.mem_sink == s_b.mem_sink,
        s_a.mem_dma == s_b.mem_dma,
        (ea as int) + w_ld.spec_bytes() <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < w_ld.spec_bytes() ==>
            #[trigger] s_a.mem[(ea + k) as u64] == s_b.mem[(ea + k) as u64],
        ({
            let fallthrough = s_a.rip.wrapping_add(inst_len);
            match inst {
                X86Inst::Mov { width, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(addr), .. } =>
                    dr < 16u8 && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::Movzx { src_width, dst_width, dst_reg, src: RegOrMem::Mem(addr), .. }
                | X86Inst::Movsx { src_width, dst_width, dst_reg, src: RegOrMem::Mem(addr), .. } =>
                    dst_reg < 16u8 && src_width.spec_bytes() < dst_width.spec_bytes()
                    && w_ld == src_width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::AluBin { width, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(addr), .. } =>
                    dr < 16u8 && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::AluBin { bin_op, width, dst: RegOrMem::Mem(addr), src_op, .. } =>
                    (bin_op == AluOp::Cmp || bin_op == AluOp::Test)
                    && !matches!(src_op, Operand::Mem(_))
                    && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::Cmovcc { width, dst_reg, src: RegOrMem::Mem(addr), .. } =>
                    dst_reg < 16u8 && width != Width::W8
                    && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                X86Inst::Mul { width, form, .. } => {
                    let addr_opt = match form {
                        MulForm::OneOp { src: RegOrMem::Mem(a) }
                        | MulForm::TwoOp { src: RegOrMem::Mem(a), .. }
                        | MulForm::ThreeOp { src: RegOrMem::Mem(a), .. } => Some(a),
                        _ => None,
                    };
                    addr_opt.is_some() && w_ld == width
                        && spec_eval_addr_concrete(s_a, addr_opt.unwrap(), fallthrough) == Some(ea)
                }
                X86Inst::Pop { dst_reg } =>
                    dst_reg < 16u8 && w_ld == Width::W64
                    && spec_read_reg_concrete(s_a.regs, 4u8, Width::W64, true) == ea,
                X86Inst::Leave =>
                    w_ld == Width::W64
                    && spec_read_reg_concrete(s_a.regs, 5u8, Width::W64, true) == ea,
                X86Inst::BitTest { set_bit: false, width, base: RegOrMem::Mem(addr), bit_off, .. } =>
                    !matches!(bit_off, Operand::Mem(_))
                    && w_ld == width && spec_eval_addr_concrete(s_a, addr, fallthrough) == Some(ea),
                _ => false,
            }
        }),
        eval_inst_ext_spec(inst, inst_len, ext, s_b).is_some(),
    ensures
        ({
            let (sb_next, ob_b) = eval_inst_ext_spec(inst, inst_len, ext, s_b).unwrap();
            eval_inst_ext_spec(inst, inst_len, ext, s_a).is_some()
            && ({
                let (sa_next, ob_a) = eval_inst_ext_spec(inst, inst_len, ext, s_a).unwrap();
                ob_a == ob_b
                    && sa_next.regs == sb_next.regs
                    && sa_next.flags == sb_next.flags
                    && sa_next.if_flag == sb_next.if_flag
                    && sa_next.rip == sb_next.rip
                    && sa_next.irq_handler_rip == sb_next.irq_handler_rip
                    && sa_next.mem == s_a.mem
                    && sa_next.mem_readable == s_a.mem_readable
                    && sa_next.mem_writable == s_a.mem_writable
                    && sa_next.mem_sink == s_a.mem_sink
                    && sa_next.mem_dma == s_a.mem_dma
            })
        }),
{
    match inst {
        X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. } | X86Inst::AluBin { .. } => {
            lemma_eval_pure_read_local_mem_mov_alu(inst, inst_len, ext, s_a, s_b, w_ld, ea);
        }
        _ => {
            lemma_eval_pure_read_local_mem_other(inst, inst_len, ext, s_a, s_b, w_ld, ea);
        }
    }
}

/// Concrete x86-64 hardware check (verified on real Intel Comet Lake silicon & QEMU TCG):
/// on mismatch (`ZF = 0`), `cmpxchg ecx, edx` loads `EAX <- ECX` (zero-extending `RAX[63:32]`)
/// and leaves `RCX` (`dst`) unmodified (preserving `RCX[63:32]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
pub proof fn lemma_cmpxchg_w32_reg_mismatch_preserves_dst_upper(s: SpecConcreteState, inst_len: u64)
    requires
        s.regs.len() == 128,
        s.regs[0] == 0x11u8, s.regs[1] == 0x11u8, s.regs[2] == 0x11u8, s.regs[3] == 0x11u8,
        s.regs[8] == 0x22u8, s.regs[9] == 0x22u8, s.regs[10] == 0x22u8, s.regs[11] == 0x22u8,
        s.regs[12] == 0xefu8, s.regs[13] == 0xbeu8, s.regs[14] == 0xadu8, s.regs[15] == 0xdeu8,
    ensures
        ({
            let inst32 = X86Inst::Cmpxchg {
                width: Width::W32,
                has_rex: true,
                dst: RegOrMem::Reg(1u8),
                src_reg: 2u8,
            };
            let res32 = eval_inst_spec(inst32, inst_len, s);
            res32.is_some()
                && !res32.unwrap().0.flags.zf
                && spec_read_reg_concrete(res32.unwrap().0.regs, 0u8, Width::W64, true) == 0x2222_2222u64
                && spec_read_reg_concrete(res32.unwrap().0.regs, 1u8, Width::W64, true) == 0xdead_beef_2222_2222u64
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    reveal(spec_compute_alu);
    reveal(spec_resolve_rm_concrete);
    reveal(spec_write_loc_concrete);
    reveal(spec_read_reg_concrete);
    reveal(spec_write_reg_concrete);
    assert(spec_pack_u64(0x11u8, 0x11u8, 0x11u8, 0x11u8, 0u8, 0u8, 0u8, 0u8) == 0x1111_1111u64) by (bit_vector);
    assert(spec_pack_u64(0x22u8, 0x22u8, 0x22u8, 0x22u8, 0u8, 0u8, 0u8, 0u8) == 0x2222_2222u64) by (bit_vector);
    assert(spec_pack_u64(0x22u8, 0x22u8, 0x22u8, 0x22u8, 0xefu8, 0xbeu8, 0xadu8, 0xdeu8) == 0xdead_beef_2222_2222u64) by (bit_vector);
    assert(spec_extract_byte(0x2222_2222u64, 0) == 0x22u8) by (bit_vector);
    assert(spec_extract_byte(0x2222_2222u64, 1) == 0x22u8) by (bit_vector);
    assert(spec_extract_byte(0x2222_2222u64, 2) == 0x22u8) by (bit_vector);
    assert(spec_extract_byte(0x2222_2222u64, 3) == 0x22u8) by (bit_vector);
    assert((0x1111_1111u64 & 0xffff_ffffu64) == 0x1111_1111u64) by (bit_vector);
    assert((0x2222_2222u64 & 0xffff_ffffu64) == 0x2222_2222u64) by (bit_vector);
    assert(((0x1111_1111u64.wrapping_sub(0x2222_2222u64)) & 0xffff_ffffu64) != 0u64) by (bit_vector);
    assert(spec_read_reg_concrete(s.regs, 0u8, Width::W32, true) == 0x1111_1111u64);
    assert(spec_read_reg_concrete(s.regs, 1u8, Width::W32, true) == 0x2222_2222u64);
    let (_, f_out) = spec_compute_alu(AluOp::Cmp, Width::W32, 0x1111_1111u64, 0x2222_2222u64, false, s.flags.df);
    assert(!f_out.zf);
    let regs_post = spec_write_reg_concrete(s.regs, 0u8, Width::W32, true, 0x2222_2222u64);
    assert(regs_post[0] == 0x22u8 && regs_post[1] == 0x22u8 && regs_post[2] == 0x22u8 && regs_post[3] == 0x22u8);
    assert(regs_post[4] == 0u8 && regs_post[5] == 0u8 && regs_post[6] == 0u8 && regs_post[7] == 0u8);
    assert(regs_post[8] == 0x22u8 && regs_post[9] == 0x22u8 && regs_post[10] == 0x22u8 && regs_post[11] == 0x22u8);
    assert(regs_post[12] == 0xefu8 && regs_post[13] == 0xbeu8 && regs_post[14] == 0xadu8 && regs_post[15] == 0xdeu8);
    assert(spec_read_reg_concrete(regs_post, 0u8, Width::W64, true) == 0x2222_2222u64);
    assert(spec_read_reg_concrete(regs_post, 1u8, Width::W64, true) == 0xdead_beef_2222_2222u64);
}

/// Concrete Intel SDM Vol. 2A check: on mismatch (`ZF = 0`), `W8` register-dst
/// `cmpxchg` preserves untouched upper bytes of `dst`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
pub proof fn lemma_cmpxchg_w8_reg_mismatch_preserves_upper(s: SpecConcreteState, inst_len: u64)
    requires
        s.regs.len() == 128,
        s.regs[0] == 0x11u8,
        s.regs[8] == 0x22u8,
        s.regs[12] == 0xefu8, s.regs[13] == 0xbeu8, s.regs[14] == 0xadu8, s.regs[15] == 0xdeu8,
    ensures
        ({
            let inst8 = X86Inst::Cmpxchg {
                width: Width::W8,
                has_rex: true,
                dst: RegOrMem::Reg(1u8),
                src_reg: 2u8,
            };
            let res8 = eval_inst_spec(inst8, inst_len, s);
            res8.is_some()
                && !res8.unwrap().0.flags.zf
                && spec_read_reg_concrete(res8.unwrap().0.regs, 0u8, Width::W8, true) == 0x22u64
                && res8.unwrap().0.regs[12] == 0xefu8
                && res8.unwrap().0.regs[13] == 0xbeu8
                && res8.unwrap().0.regs[14] == 0xadu8
                && res8.unwrap().0.regs[15] == 0xdeu8
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    reveal(spec_compute_alu);
    reveal(spec_resolve_rm_concrete);
    reveal(spec_write_loc_concrete);
    reveal(spec_read_reg_concrete);
    reveal(spec_write_reg_concrete);
    assert(spec_pack_u64(0x11u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == 0x11u64) by (bit_vector);
    assert(spec_pack_u64(0x22u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == 0x22u64) by (bit_vector);
    assert((0x11u64 & 0xffu64) == 0x11u64) by (bit_vector);
    assert((0x22u64 & 0xffu64) == 0x22u64) by (bit_vector);
    assert(((0x11u64.wrapping_sub(0x22u64)) & 0xffu64) != 0u64) by (bit_vector);
    assert(spec_extract_byte(0x22u64, 0) == 0x22u8) by (bit_vector);
}

/// Concrete Intel SDM Vol. 2A check: on mismatch (`ZF = 0`), `W16` register-dst
/// `cmpxchg` preserves untouched upper bytes of `dst`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
pub proof fn lemma_cmpxchg_w16_reg_mismatch_preserves_upper(s: SpecConcreteState, inst_len: u64)
    requires
        s.regs.len() == 128,
        s.regs[0] == 0x11u8, s.regs[1] == 0x11u8,
        s.regs[8] == 0x22u8, s.regs[9] == 0x22u8,
        s.regs[12] == 0xefu8, s.regs[13] == 0xbeu8, s.regs[14] == 0xadu8, s.regs[15] == 0xdeu8,
    ensures
        ({
            let inst16 = X86Inst::Cmpxchg {
                width: Width::W16,
                has_rex: true,
                dst: RegOrMem::Reg(1u8),
                src_reg: 2u8,
            };
            let res16 = eval_inst_spec(inst16, inst_len, s);
            res16.is_some()
                && !res16.unwrap().0.flags.zf
                && spec_read_reg_concrete(res16.unwrap().0.regs, 0u8, Width::W16, true) == 0x2222u64
                && res16.unwrap().0.regs[12] == 0xefu8
                && res16.unwrap().0.regs[13] == 0xbeu8
                && res16.unwrap().0.regs[14] == 0xadu8
                && res16.unwrap().0.regs[15] == 0xdeu8
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    reveal(spec_compute_alu);
    reveal(spec_resolve_rm_concrete);
    reveal(spec_write_loc_concrete);
    reveal(spec_read_reg_concrete);
    reveal(spec_write_reg_concrete);
    assert(spec_pack_u64(0x11u8, 0x11u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == 0x1111u64) by (bit_vector);
    assert(spec_pack_u64(0x22u8, 0x22u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == 0x2222u64) by (bit_vector);
    assert((0x1111u64 & 0xffffu64) == 0x1111u64) by (bit_vector);
    assert((0x2222u64 & 0xffffu64) == 0x2222u64) by (bit_vector);
    assert(((0x1111u64.wrapping_sub(0x2222u64)) & 0xffffu64) != 0u64) by (bit_vector);
    assert(spec_extract_byte(0x2222u64, 0) == 0x22u8) by (bit_vector);
    assert(spec_extract_byte(0x2222u64, 1) == 0x22u8) by (bit_vector);
}

/// Concrete Intel SDM Vol. 2A check: on mismatch (`ZF = 0`), `W64` register-dst
/// `cmpxchg` preserves `dst` and loads `RAX <- dst`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
pub proof fn lemma_cmpxchg_w64_reg_mismatch_preserves_dst(s: SpecConcreteState, inst_len: u64)
    requires
        s.regs.len() == 128,
        s.regs[0] == 0x11u8,
        s.regs[8] == 0x22u8,
        s.regs[12] == 0xefu8, s.regs[13] == 0xbeu8, s.regs[14] == 0xadu8, s.regs[15] == 0xdeu8,
    ensures
        ({
            let inst64 = X86Inst::Cmpxchg {
                width: Width::W64,
                has_rex: true,
                dst: RegOrMem::Reg(1u8),
                src_reg: 2u8,
            };
            let res64 = eval_inst_spec(inst64, inst_len, s);
            res64.is_some()
                && !res64.unwrap().0.flags.zf
                && spec_read_reg_concrete(res64.unwrap().0.regs, 0u8, Width::W64, true)
                    == spec_read_reg_concrete(s.regs, 1u8, Width::W64, true)
                && res64.unwrap().0.regs[12] == 0xefu8
                && res64.unwrap().0.regs[13] == 0xbeu8
                && res64.unwrap().0.regs[14] == 0xadu8
                && res64.unwrap().0.regs[15] == 0xdeu8
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    reveal(spec_compute_alu);
    reveal(spec_resolve_rm_concrete);
    reveal(spec_write_loc_concrete);
    reveal(spec_read_reg_concrete);
    reveal(spec_write_reg_concrete);
    let r1 = s.regs[1]; let r2 = s.regs[2]; let r3 = s.regs[3];
    let r4 = s.regs[4]; let r5 = s.regs[5]; let r6 = s.regs[6]; let r7 = s.regs[7];
    let r9 = s.regs[9]; let r10 = s.regs[10]; let r11 = s.regs[11];
    let a64 = spec_read_reg_concrete(s.regs, 0u8, Width::W64, true);
    let v64 = spec_read_reg_concrete(s.regs, 1u8, Width::W64, true);
    assert((a64 & 0xffff_ffff_ffff_ffffu64) == a64) by (bit_vector);
    assert((v64 & 0xffff_ffff_ffff_ffffu64) == v64) by (bit_vector);
    assert((a64 & 0xffu64) == 0x11u64) by (bit_vector) requires
        a64 == spec_pack_u64(0x11u8, r1, r2, r3, r4, r5, r6, r7);
    assert((v64 & 0xffu64) == 0x22u64) by (bit_vector) requires
        v64 == spec_pack_u64(0x22u8, r9, r10, r11, 0xefu8, 0xbeu8, 0xadu8, 0xdeu8);
    assert((a64.wrapping_sub(v64) & 0xffff_ffff_ffff_ffffu64) != 0u64) by (bit_vector) requires
        (a64 & 0xffu64) != (v64 & 0xffu64);
    assert(spec_extract_byte(v64, 4) == 0xefu8
        && spec_extract_byte(v64, 5) == 0xbeu8
        && spec_extract_byte(v64, 6) == 0xadu8
        && spec_extract_byte(v64, 7) == 0xdeu8) by (bit_vector) requires
        v64 == spec_pack_u64(0x22u8, r9, r10, r11, 0xefu8, 0xbeu8, 0xadu8, 0xdeu8);
    let (_, f64) = spec_compute_alu(AluOp::Cmp, Width::W64, a64, v64, false, s.flags.df);
    assert(!f64.zf);
    assert(spec_pack_u64(
        spec_extract_byte(v64, 0),
        spec_extract_byte(v64, 1),
        spec_extract_byte(v64, 2),
        spec_extract_byte(v64, 3),
        spec_extract_byte(v64, 4),
        spec_extract_byte(v64, 5),
        spec_extract_byte(v64, 6),
        spec_extract_byte(v64, 7),
    ) == v64) by (bit_vector);
    let regs_acc = spec_write_reg_concrete(s.regs, 0u8, Width::W64, true, v64);
    let regs_post = spec_write_reg_concrete(regs_acc, 1u8, Width::W64, true, v64);
    assert(spec_read_reg_concrete(regs_post, 0u8, Width::W64, true) == v64);
    assert(regs_post[12] == 0xefu8 && regs_post[13] == 0xbeu8 && regs_post[14] == 0xadu8 && regs_post[15] == 0xdeu8);
}

} // verus!
