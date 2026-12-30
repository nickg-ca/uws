//! Machine-checked Verus constant-time non-interference proofs for `x86_64`:
//! - [`lemma_step_single_refinement`]
//! - [`lemma_step_ct_noninterference`]
//! - [`lemma_trace_ct_noninterference`]

use crate::isa::model::*;
use crate::isa::semantics::*;
use vstd::prelude::*;

verus! {

proof fn lemma_zero_extend_extract(val: u64, src_w: Width, dst_w: Width, env: Seq<u8>, sw: SecWord)
    requires
        src_w.spec_bytes() < dst_w.spec_bytes(),
        spec_word_matches_concrete(sw, env, val, src_w),
    ensures
        spec_word_matches_concrete(spec_zero_extend_rel(sw, src_w), env, val & spec_width_mask(src_w), dst_w),
{
    let mask = spec_width_mask(src_w);
    let zval = val & mask;
    assert forall|k: int| 0 <= k < dst_w.spec_bytes() implies
        sec_byte_matches(#[trigger] spec_zero_extend_rel(sw, src_w).bytes[k], env, spec_extract_byte(zval, k))
    by {
        if k < src_w.spec_bytes() {
            assert(sec_byte_matches(sw.bytes[k], env, spec_extract_byte(val, k)));
            match src_w {
                Width::W8 => {
                    assert(k == 0);
                    assert(((val & 0xffu64) & 0xffu64) == (val & 0xffu64)) by (bit_vector);
                }
                Width::W16 => {
                    if k == 0 {
                        assert(((val & 0xffffu64) & 0xffu64) == (val & 0xffu64)) by (bit_vector);
                    } else {
                        assert((((val & 0xffffu64) >> 8u64) & 0xffu64) == ((val >> 8u64) & 0xffu64)) by (bit_vector);
                    }
                }
                Width::W32 => {
                    if k == 0 {
                        assert(((val & 0xffff_ffffu64) & 0xffu64) == (val & 0xffu64)) by (bit_vector);
                    } else if k == 1 {
                        assert((((val & 0xffff_ffffu64) >> 8u64) & 0xffu64) == ((val >> 8u64) & 0xffu64)) by (bit_vector);
                    } else if k == 2 {
                        assert((((val & 0xffff_ffffu64) >> 16u64) & 0xffu64) == ((val >> 16u64) & 0xffu64)) by (bit_vector);
                    } else {
                        assert((((val & 0xffff_ffffu64) >> 24u64) & 0xffu64) == ((val >> 24u64) & 0xffu64)) by (bit_vector);
                    }
                }
                Width::W64 => {}
            }
        } else {
            match src_w {
                Width::W8 => {
                    if k == 1 { assert((((val & 0xffu64) >> 8u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 2 { assert((((val & 0xffu64) >> 16u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 3 { assert((((val & 0xffu64) >> 24u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 4 { assert((((val & 0xffu64) >> 32u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 5 { assert((((val & 0xffu64) >> 40u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 6 { assert((((val & 0xffu64) >> 48u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else { assert((((val & 0xffu64) >> 56u64) & 0xffu64) == 0u64) by (bit_vector); }
                }
                Width::W16 => {
                    if k == 2 { assert((((val & 0xffffu64) >> 16u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 3 { assert((((val & 0xffffu64) >> 24u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 4 { assert((((val & 0xffffu64) >> 32u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 5 { assert((((val & 0xffffu64) >> 40u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 6 { assert((((val & 0xffffu64) >> 48u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else { assert((((val & 0xffffu64) >> 56u64) & 0xffu64) == 0u64) by (bit_vector); }
                }
                Width::W32 => {
                    if k == 4 { assert((((val & 0xffff_ffffu64) >> 32u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 5 { assert((((val & 0xffff_ffffu64) >> 40u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else if k == 6 { assert((((val & 0xffff_ffffu64) >> 48u64) & 0xffu64) == 0u64) by (bit_vector); }
                    else { assert((((val & 0xffff_ffffu64) >> 56u64) & 0xffu64) == 0u64) by (bit_vector); }
                }
                Width::W64 => {}
            }
        }
    };
}

proof fn lemma_masked_word_matches(sw: SecWord, env: Seq<u8>, val: u64, w: Width)
    requires
        spec_word_matches_concrete(sw, env, val, w),
    ensures
        spec_word_matches_concrete(sw, env, val & spec_width_mask(w), w),
{
    let mask = spec_width_mask(w);
    assert forall|k: int| 0 <= k < w.spec_bytes() implies
        sec_byte_matches(#[trigger] sw.bytes[k], env, spec_extract_byte(val & mask, k))
    by {
        assert(sec_byte_matches(sw.bytes[k], env, spec_extract_byte(val, k)));
        match w {
            Width::W8 => {
                assert(((val & 0xffu64) & 0xffu64) == (val & 0xffu64)) by (bit_vector);
            }
            Width::W16 => {
                if k == 0 { assert(((val & 0xffffu64) & 0xffu64) == (val & 0xffu64)) by (bit_vector); }
                else { assert((((val & 0xffffu64) >> 8u64) & 0xffu64) == ((val >> 8u64) & 0xffu64)) by (bit_vector); }
            }
            Width::W32 => {
                if k == 0 { assert(((val & 0xffff_ffffu64) & 0xffu64) == (val & 0xffu64)) by (bit_vector); }
                else if k == 1 { assert((((val & 0xffff_ffffu64) >> 8u64) & 0xffu64) == ((val >> 8u64) & 0xffu64)) by (bit_vector); }
                else if k == 2 { assert((((val & 0xffff_ffffu64) >> 16u64) & 0xffu64) == ((val >> 16u64) & 0xffu64)) by (bit_vector); }
                else { assert((((val & 0xffff_ffffu64) >> 24u64) & 0xffu64) == ((val >> 24u64) & 0xffu64)) by (bit_vector); }
            }
            Width::W64 => {
                assert((val & 0xffff_ffff_ffff_ffffu64) == val) by (bit_vector);
            }
        }
    };
}

#[verifier::rlimit(20)]
proof fn lemma_step_mov_basic_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(
            inst,
            X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. }
        ),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_mov_basic_spec);
    reveal(spec_step_mov_basic_ct);
    reveal(spec_step_mov_basic_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti => {}
        X86Inst::Mov { width, has_rex, dst, src_op } => {
            lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, has_rex, fallthrough);
            lemma_read_operand_sound(rel_pre, env, s, src_op, width, has_rex, fallthrough);
            let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
            let (sw, _) = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap();
            let (val, _) = spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough).unwrap();
            lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, sw, val, rel_pre.flags, s.flags, fallthrough, rel_post);
        }
        X86Inst::Movzx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            lemma_resolve_and_read_sound(rel_pre, env, s, src, src_width, src_has_rex, fallthrough);
            let (loc, _) = spec_resolve_rm_ct(rel_pre, src, src_width, fallthrough).unwrap();
            let sw = spec_read_loc_ct(rel_pre, loc, src_width, src_has_rex).unwrap();
            let val = spec_read_loc_concrete(s, loc, src_width, src_has_rex).unwrap();
            lemma_zero_extend_extract(val, src_width, dst_width, env, sw);
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, dst_width, true, spec_zero_extend_rel(sw, src_width), val & spec_width_mask(src_width));
        }
        _ => {}
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_sext_lea_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. }),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_sext_lea_spec);
    reveal(spec_step_sext_lea_ct);
    reveal(spec_step_sext_lea_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Movsx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            lemma_resolve_and_read_sound(rel_pre, env, s, src, src_width, src_has_rex, fallthrough);
            let (loc, _) = spec_resolve_rm_ct(rel_pre, src, src_width, fallthrough).unwrap();
            let sw = spec_read_loc_ct(rel_pre, loc, src_width, src_has_rex).unwrap();
            let val = spec_read_loc_concrete(s, loc, src_width, src_has_rex).unwrap();
            let sval = spec_sign_extend(val, src_width, dst_width);
            let out_sw = match spec_word_to_public(sw, src_width) {
                Some(v) => spec_word_from_public(spec_sign_extend(v, src_width, dst_width)),
                None => spec_word_secret(),
            };
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, dst_width, true, out_sw, sval);
        }
        X86Inst::Cdqe { width } => {
            let src_w = match width {
                Width::W16 => Width::W8,
                Width::W32 => Width::W16,
                _ => Width::W32,
            };
            lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, src_w, true);
            let sw = spec_read_reg_rel(rel_pre.regs, 0u8, src_w, true);
            let val = spec_read_reg_concrete(s.regs, 0u8, src_w, true);
            let sval = spec_sign_extend(val, src_w, width);
            let out_sw = match spec_word_to_public(sw, src_w) {
                Some(v) => spec_word_from_public(spec_sign_extend(v, src_w, width)),
                None => spec_word_secret(),
            };
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, width, true, out_sw, sval);
        }
        X86Inst::Cqo { width } => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, width, true);
            let sw = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
            let val = spec_read_reg_concrete(s.regs, 0u8, width, true);
            let neg = (val & spec_width_sign_bit(width)) != 0u64;
            let fill = if neg { spec_width_mask(width) } else { 0u64 };
            let out_sw = match spec_word_to_public(sw, width) {
                Some(v) => {
                    let vneg = (v & spec_width_sign_bit(width)) != 0u64;
                    spec_word_from_public(if vneg { spec_width_mask(width) } else { 0u64 })
                }
                None => spec_word_secret(),
            };
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 2u8, width, true, out_sw, fill);
        }
        X86Inst::Lea { width, dst_reg, addr } => {
            assert(spec_eval_addr_concrete(s, addr, fallthrough).is_some());
            let ea_c = spec_eval_addr_concrete(s, addr, fallthrough).unwrap();
            let out_sw = match spec_eval_addr_ct(rel_pre, addr, fallthrough) {
                Some(ea) => {
                    lemma_eval_addr_ct_sound(rel_pre, env, s, addr, fallthrough, ea);
                    spec_word_from_public(ea & spec_width_mask(width))
                }
                None => spec_word_secret(),
            };
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, out_sw, ea_c & spec_width_mask(width));
        }
        _ => {}
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_alu_bin_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::AluBin { .. }),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_alu_bin_spec);
    reveal(spec_step_alu_bin_ct);
    reveal(spec_step_alu_bin_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    if let X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } = inst {
        lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, has_rex, fallthrough);
        lemma_read_operand_sound(rel_pre, env, s, src_op, width, has_rex, fallthrough);
        let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
        let sw_a = spec_read_loc_ct(rel_pre, loc, width, has_rex).unwrap();
        let (sw_b, _) = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap();
        let va = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
        let (vb, _) = spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough).unwrap();
        let (res, f_raw) = spec_compute_alu(bin_op, width, va, vb, s.flags.cf, s.flags.df);
        let is_logic = bin_op == AluOp::And || bin_op == AluOp::Or || bin_op == AluOp::Xor || bin_op == AluOp::Test;
        let f_out = if is_logic { ArchFlags { af: ext.undef_flags.af, ..f_raw } } else { f_raw };
        let is_cmp_test = bin_op == AluOp::Cmp || bin_op == AluOp::Test;
        let self_clear = (bin_op == AluOp::Xor || bin_op == AluOp::Sub || bin_op == AluOp::Cmp)
            && match (dst, src_op) {
                (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                _ => false,
            };
        if self_clear {
            assert(va == vb);
            lemma_self_clear_alu(bin_op, width, va, s.flags.cf, s.flags.df);
            let rf = RelFlags {
                cf: SecBit::Public(false),
                pf: SecBit::Public(true),
                af: if bin_op == AluOp::Xor { SecBit::Secret } else { SecBit::Public(false) },
                zf: SecBit::Public(true),
                sf: SecBit::Public(false),
                of: SecBit::Public(false),
                df: rel_pre.flags.df,
            };
            if !is_cmp_test {
                lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_from_public(0u64), res, rf, f_out, fallthrough, rel_post);
            }
        } else {
            lemma_step_alu_bin_non_self_refines(inst, inst_len, ext, rel_pre, rel_post, env, s, loc, sw_a, sw_b, va, vb);
        }
    }
}

#[verifier::rlimit(40)]
proof fn lemma_step_alu_bin_non_self_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    loc: DstLoc,
    sw_a: SecWord,
    sw_b: SecWord,
    va: u64,
    vb: u64,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::AluBin { .. }),
        ({
            let fallthrough = rel_pre.rip.wrapping_add(inst_len);
            match inst {
                X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
                    let self_clear = (bin_op == AluOp::Xor || bin_op == AluOp::Sub || bin_op == AluOp::Cmp)
                        && match (dst, src_op) {
                            (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                            _ => false,
                        };
                    !self_clear
                        && spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).is_some()
                        && spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap().0 == loc
                        && spec_resolve_rm_concrete(s, dst, width, fallthrough) == spec_resolve_rm_ct(rel_pre, dst, width, fallthrough)
                        && spec_read_loc_ct(rel_pre, loc, width, has_rex) == Some(sw_a)
                        && spec_read_loc_concrete(s, loc, width, has_rex) == Some(va)
                        && spec_word_matches_concrete(sw_a, env, va, width)
                        && (spec_word_to_public(sw_a, width).is_some() ==> va == spec_word_to_public(sw_a, width).unwrap())
                        && spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).is_some()
                        && spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap().0 == sw_b
                        && spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough).is_some()
                        && spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough).unwrap().0 == vb
                        && spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough).unwrap().1
                            == spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap().1
                        && spec_word_matches_concrete(sw_b, env, vb, width)
                        && (spec_word_to_public(sw_b, width).is_some() ==> vb == spec_word_to_public(sw_b, width).unwrap())
                }
                _ => false,
            }
        }),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_alu_bin_spec);
    reveal(spec_step_alu_bin_ct);
    reveal(spec_step_alu_bin_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    if let X86Inst::AluBin { bin_op, width, has_rex, .. } = inst {
        let (res, f_raw) = spec_compute_alu(bin_op, width, va, vb, s.flags.cf, s.flags.df);
        let is_logic = bin_op == AluOp::And || bin_op == AluOp::Or || bin_op == AluOp::Xor || bin_op == AluOp::Test;
        let f_out = if is_logic { ArchFlags { af: ext.undef_flags.af, ..f_raw } } else { f_raw };
        let is_cmp_test = bin_op == AluOp::Cmp || bin_op == AluOp::Test;
        let need_cf = bin_op == AluOp::Adc || bin_op == AluOp::Sbb;
        let cf_pub: Option<bool> = if need_cf {
            match rel_pre.flags.cf { SecBit::Public(b) => Some(b), SecBit::Secret => None }
        } else {
            Some(false)
        };
        match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width), cf_pub) {
            (Some(pva), Some(pvb), Some(cf_b)) => {
                assert(va == pva && vb == pvb);
                if need_cf { assert(s.flags.cf == cf_b); }
                lemma_compute_alu_props(bin_op, width, pva, pvb, s.flags.cf, cf_b, s.flags.df, false);
                let (pres, pf_out) = spec_compute_alu(bin_op, width, pva, pvb, cf_b, false);
                let rf = RelFlags {
                    cf: SecBit::Public(pf_out.cf),
                    pf: SecBit::Public(pf_out.pf),
                    af: if is_logic { SecBit::Secret } else { SecBit::Public(pf_out.af) },
                    zf: SecBit::Public(pf_out.zf),
                    sf: SecBit::Public(pf_out.sf),
                    of: SecBit::Public(pf_out.of),
                    df: rel_pre.flags.df,
                };
                if !is_cmp_test {
                    lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_from_public(pres), res, rf, f_out, fallthrough, rel_post);
                }
            }
            _ => {
                lemma_compute_alu_props(bin_op, width, va, vb, s.flags.cf, s.flags.cf, s.flags.df, s.flags.df);
                lemma_bitwise_word_sound(sw_a, sw_b, env, va, vb, width);
                if bin_op == AluOp::And {
                    lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_and_sec_word(sw_a, sw_b), res, spec_flags_taint_logic(rel_pre.flags.df), f_out, fallthrough, rel_post);
                } else if bin_op == AluOp::Or {
                    lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_or_sec_word(sw_a, sw_b), res, spec_flags_taint_logic(rel_pre.flags.df), f_out, fallthrough, rel_post);
                } else if bin_op == AluOp::Xor || bin_op == AluOp::Test {
                    if !is_cmp_test {
                        lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_secret(), res, spec_flags_taint_logic(rel_pre.flags.df), f_out, fallthrough, rel_post);
                    }
                } else {
                    if !is_cmp_test {
                        lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_secret(), res, spec_flags_taint_arith(rel_pre.flags.df), f_out, fallthrough, rel_post);
                    }
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_step_alu_unary_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::AluUnary { .. }),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_alu_unary_spec);
    reveal(spec_step_alu_unary_ct);
    reveal(spec_step_alu_unary_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    if let X86Inst::AluUnary { un_op, width, has_rex, dst } = inst {
        lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, has_rex, fallthrough);
        let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
        let sw_a = spec_read_loc_ct(rel_pre, loc, width, has_rex).unwrap();
        let va = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
        let (res, f_out) = spec_compute_unary(un_op, width, va, s.flags);
        let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
        lemma_compute_unary_props(un_op, width, va, s.flags, dummy_f);
        match spec_word_to_public(sw_a, width) {
            Some(pva) => {
                assert(va == pva);
                let (pres, pf_out) = spec_compute_unary(un_op, width, pva, dummy_f);
                let rf = match un_op {
                    UnaryOp::Not => rel_pre.flags,
                    UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                        cf: rel_pre.flags.cf, pf: SecBit::Public(pf_out.pf), af: SecBit::Public(pf_out.af),
                        zf: SecBit::Public(pf_out.zf), sf: SecBit::Public(pf_out.sf), of: SecBit::Public(pf_out.of),
                        df: rel_pre.flags.df,
                    },
                    UnaryOp::Neg => RelFlags {
                        cf: SecBit::Public(pf_out.cf), pf: SecBit::Public(pf_out.pf), af: SecBit::Public(pf_out.af),
                        zf: SecBit::Public(pf_out.zf), sf: SecBit::Public(pf_out.sf), of: SecBit::Public(pf_out.of),
                        df: rel_pre.flags.df,
                    },
                };
                lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_from_public(pres), res, rf, f_out, fallthrough, rel_post);
            }
            None => {
                let rf = match un_op {
                    UnaryOp::Not => rel_pre.flags,
                    UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                        cf: rel_pre.flags.cf, pf: SecBit::Secret, af: SecBit::Secret,
                        zf: SecBit::Secret, sf: SecBit::Secret, of: SecBit::Secret, df: rel_pre.flags.df,
                    },
                    UnaryOp::Neg => spec_flags_taint_arith(rel_pre.flags.df),
                };
                lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_secret(), res, rf, f_out, fallthrough, rel_post);
            }
        }
    }
}

proof fn lemma_cl_byte_sound(rel: SpecRelState, env: Seq<u8>, s: SpecConcreteState, c: u8)
    requires
        rel_matches(rel, env, s),
        spec_read_reg_rel(rel.regs, 1u8, Width::W8, true).bytes[0] == SecByte::Public(c),
    ensures
        ((spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8) == c,
{
    lemma_read_reg_rel_sound(rel, env, s, 1u8, Width::W8, true);
    let sw_cl = spec_read_reg_rel(rel.regs, 1u8, Width::W8, true);
    let v_cl = spec_read_reg_concrete(s.regs, 1u8, Width::W8, true);
    assert(sec_byte_matches(sw_cl.bytes[0], env, spec_extract_byte(v_cl, 0)));
}

#[verifier::rlimit(20)]
proof fn lemma_step_shift_zero_refines(
    sh_op: ShiftOp,
    width: Width,
    has_rex: bool,
    dst: RegOrMem,
    count: ShiftCount,
    raw_c: u8,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, rel_pre) == Some(rel_post),
        match count {
            ShiftCount::Imm(c) => raw_c == c,
            ShiftCount::Cl => spec_read_reg_rel(rel_pre.regs, 1u8, Width::W8, true).bytes[0] == SecByte::Public(raw_c)
                && ((spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8) == raw_c,
        },
        (raw_c & spec_shift_mask(width)) == 0u8,
    ensures
        eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).unwrap().1
            == spec_step_obs_ct(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_shift_spec);
    reveal(spec_step_shift_ct);
    reveal(spec_step_shift_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, has_rex, fallthrough);
    let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
    let sw_a = spec_read_loc_ct(rel_pre, loc, width, has_rex).unwrap();
    let va = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
    let (res, f_out) = spec_compute_shift(sh_op, width, va, raw_c, s.flags);
    lemma_compute_shift_props(sh_op, width, va, raw_c, s.flags, s.flags);
    lemma_masked_word_matches(sw_a, env, va, width);
    lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, sw_a, res, rel_pre.flags, f_out, fallthrough, rel_post);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_step_shift_nonzero_rot_refines(
    sh_op: ShiftOp,
    width: Width,
    has_rex: bool,
    dst: RegOrMem,
    count: ShiftCount,
    raw_c: u8,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, rel_pre) == Some(rel_post),
        matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror),
        match count {
            ShiftCount::Imm(c) => raw_c == c,
            ShiftCount::Cl => spec_read_reg_rel(rel_pre.regs, 1u8, Width::W8, true).bytes[0] == SecByte::Public(raw_c)
                && ((spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8) == raw_c,
        },
        (raw_c & spec_shift_mask(width)) != 0u8,
    ensures
        eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).unwrap().1
            == spec_step_obs_ct(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_shift_spec);
    reveal(spec_step_shift_ct);
    reveal(spec_step_shift_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, has_rex, fallthrough);
    let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
    let sw_a = spec_read_loc_ct(rel_pre, loc, width, has_rex).unwrap();
    let va = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
    let cnt = (raw_c & spec_shift_mask(width)) as u64;
    let (res, f_raw) = spec_compute_shift(sh_op, width, va, raw_c, s.flags);
    let f_out = ArchFlags {
        of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
        ..f_raw
    };
    let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
    lemma_compute_shift_props(sh_op, width, va, raw_c, s.flags, dummy_f);
    match spec_word_to_public(sw_a, width) {
        Some(pva) => {
            assert(va == pva);
            let bits = spec_width_bits(width);
            let (pres, pf_out) = spec_compute_shift(sh_op, width, pva, raw_c, dummy_f);
            let rf = RelFlags {
                cf: if cnt < bits { SecBit::Public(pf_out.cf) } else { SecBit::Secret },
                of: if cnt == 1u64 { SecBit::Public(pf_out.of) } else { SecBit::Secret },
                ..rel_pre.flags
            };
            lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_from_public(pres), res, rf, f_out, fallthrough, rel_post);
        }
        None => {
            let rf = RelFlags { cf: SecBit::Secret, of: SecBit::Secret, ..rel_pre.flags };
            lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_secret(), res, rf, f_out, fallthrough, rel_post);
        }
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_shift_nonzero_lin_refines(
    sh_op: ShiftOp,
    width: Width,
    has_rex: bool,
    dst: RegOrMem,
    count: ShiftCount,
    raw_c: u8,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, rel_pre) == Some(rel_post),
        !matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror),
        match count {
            ShiftCount::Imm(c) => raw_c == c,
            ShiftCount::Cl => spec_read_reg_rel(rel_pre.regs, 1u8, Width::W8, true).bytes[0] == SecByte::Public(raw_c)
                && ((spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8) == raw_c,
        },
        (raw_c & spec_shift_mask(width)) != 0u8,
    ensures
        eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).unwrap().1
            == spec_step_obs_ct(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_shift_spec);
    reveal(spec_step_shift_ct);
    reveal(spec_step_shift_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, has_rex, fallthrough);
    let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
    let sw_a = spec_read_loc_ct(rel_pre, loc, width, has_rex).unwrap();
    let va = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
    let cnt = (raw_c & spec_shift_mask(width)) as u64;
    let bits = spec_width_bits(width);
    let (res, f_raw) = spec_compute_shift(sh_op, width, va, raw_c, s.flags);
    let f_out = ArchFlags {
        cf: if cnt > bits { ext.undef_flags.cf } else { f_raw.cf },
        af: ext.undef_flags.af,
        of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
        ..f_raw
    };
    let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
    lemma_compute_shift_props(sh_op, width, va, raw_c, s.flags, dummy_f);
    match spec_word_to_public(sw_a, width) {
        Some(pva) => {
            assert(va == pva);
            let (pres, pf_out) = spec_compute_shift(sh_op, width, pva, raw_c, dummy_f);
            let rf = if cnt >= bits {
                spec_flags_taint_arith(rel_pre.flags.df)
            } else {
                RelFlags {
                    cf: SecBit::Public(pf_out.cf),
                    pf: SecBit::Public(pf_out.pf),
                    af: SecBit::Secret,
                    zf: SecBit::Public(pf_out.zf),
                    sf: SecBit::Public(pf_out.sf),
                    of: if cnt == 1u64 { SecBit::Public(pf_out.of) } else { SecBit::Secret },
                    df: rel_pre.flags.df,
                }
            };
            lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_from_public(pres), res, rf, f_out, fallthrough, rel_post);
        }
        None => {
            let rf = spec_flags_taint_arith(rel_pre.flags.df);
            lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, spec_word_secret(), res, rf, f_out, fallthrough, rel_post);
        }
    }
}

proof fn lemma_step_shift_nonzero_refines(
    sh_op: ShiftOp,
    width: Width,
    has_rex: bool,
    dst: RegOrMem,
    count: ShiftCount,
    raw_c: u8,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, rel_pre) == Some(rel_post),
        match count {
            ShiftCount::Imm(c) => raw_c == c,
            ShiftCount::Cl => spec_read_reg_rel(rel_pre.regs, 1u8, Width::W8, true).bytes[0] == SecByte::Public(raw_c)
                && ((spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8) == raw_c,
        },
        (raw_c & spec_shift_mask(width)) != 0u8,
    ensures
        eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).unwrap().1
            == spec_step_obs_ct(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(X86Inst::Shift { sh_op, width, has_rex, dst, count }, inst_len, ext, s).unwrap().0),
{
    if matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror) {
        lemma_step_shift_nonzero_rot_refines(sh_op, width, has_rex, dst, count, raw_c, inst_len, ext, rel_pre, rel_post, env, s);
    } else {
        lemma_step_shift_nonzero_lin_refines(sh_op, width, has_rex, dst, count, raw_c, inst_len, ext, rel_pre, rel_post, env, s);
    }
}

proof fn lemma_step_shift_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Shift { .. }),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(spec_step_inst_ct);
    if let X86Inst::Shift { sh_op, width, has_rex, dst, count } = inst {
        reveal(spec_step_shift_ct);
        let raw_c = match count {
            ShiftCount::Imm(c) => c,
            ShiftCount::Cl => match spec_read_reg_rel(rel_pre.regs, 1u8, Width::W8, true).bytes[0] {
                SecByte::Public(c) => {
                    lemma_cl_byte_sound(rel_pre, env, s, c);
                    c
                }
                _ => 0u8,
            },
        };
        if (raw_c & spec_shift_mask(width)) == 0u8 {
            lemma_step_shift_zero_refines(sh_op, width, has_rex, dst, count, raw_c, inst_len, ext, rel_pre, rel_post, env, s);
        } else {
            lemma_step_shift_nonzero_refines(sh_op, width, has_rex, dst, count, raw_c, inst_len, ext, rel_pre, rel_post, env, s);
        }
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_dshift_noop_refines(
    left: bool,
    width: Width,
    dst: RegOrMem,
    src_reg: u8,
    count: ShiftCount,
    raw_c: u8,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, rel_pre) == Some(rel_post),
        match count {
            ShiftCount::Imm(c) => raw_c == c,
            ShiftCount::Cl => spec_read_reg_rel(rel_pre.regs, 1u8, Width::W8, true).bytes[0] == SecByte::Public(raw_c)
                && ((spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8) == raw_c,
        },
        ((raw_c & spec_shift_mask(width)) as u64) == 0u64 || ((raw_c & spec_shift_mask(width)) as u64) > spec_width_bits(width),
    ensures
        eval_inst_ext_spec(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, ext, s).unwrap().1
            == spec_step_obs_ct(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_dshift_bt_spec);
    reveal(spec_step_dshift_bt_ct);
    reveal(spec_step_dshift_bt_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, true, fallthrough);
    let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
    let sw_d = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
    let vd = spec_read_loc_concrete(s, loc, width, true).unwrap();
    let vs = spec_read_reg_concrete(s.regs, src_reg, width, true);
    let cnt = (raw_c & spec_shift_mask(width)) as u64;
    if cnt == 0u64 {
        let (res, f_out) = spec_compute_double_shift(left, width, vd, vs, raw_c, s.flags);
        lemma_compute_double_shift_props(left, width, vd, vs, raw_c, s.flags, s.flags);
        lemma_masked_word_matches(sw_d, env, vd, width);
        lemma_write_loc_sound(rel_pre, env, s, loc, width, true, sw_d, res, rel_pre.flags, f_out, fallthrough, rel_post);
    } else {
        let res = ext.undef_val & spec_width_mask(width);
        let f_out = ArchFlags {
            cf: ext.undef_flags.cf,
            pf: ext.undef_flags.pf,
            af: ext.undef_flags.af,
            zf: ext.undef_flags.zf,
            sf: ext.undef_flags.sf,
            of: ext.undef_flags.of,
            df: s.flags.df,
        };
        lemma_write_loc_sound(rel_pre, env, s, loc, width, true, spec_word_secret(), res, spec_flags_taint_arith(rel_pre.flags.df), f_out, fallthrough, rel_post);
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_dshift_active_refines(
    left: bool,
    width: Width,
    dst: RegOrMem,
    src_reg: u8,
    count: ShiftCount,
    raw_c: u8,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, rel_pre) == Some(rel_post),
        match count {
            ShiftCount::Imm(c) => raw_c == c,
            ShiftCount::Cl => spec_read_reg_rel(rel_pre.regs, 1u8, Width::W8, true).bytes[0] == SecByte::Public(raw_c)
                && ((spec_read_reg_concrete(s.regs, 1u8, Width::W8, true) & 0xffu64) as u8) == raw_c,
        },
        ((raw_c & spec_shift_mask(width)) as u64) != 0u64 && ((raw_c & spec_shift_mask(width)) as u64) <= spec_width_bits(width),
    ensures
        eval_inst_ext_spec(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, ext, s).unwrap().1
            == spec_step_obs_ct(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(X86Inst::DoubleShift { left, width, dst, src_reg, count }, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_dshift_bt_spec);
    reveal(spec_step_dshift_bt_ct);
    reveal(spec_step_dshift_bt_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, true, fallthrough);
    lemma_read_reg_rel_sound(rel_pre, env, s, src_reg, width, true);
    let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
    let sw_d = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
    let sw_s = spec_read_reg_rel(rel_pre.regs, src_reg, width, true);
    let vd = spec_read_loc_concrete(s, loc, width, true).unwrap();
    let vs = spec_read_reg_concrete(s.regs, src_reg, width, true);
    let cnt = (raw_c & spec_shift_mask(width)) as u64;
    let (res, f_raw) = spec_compute_double_shift(left, width, vd, vs, raw_c, s.flags);
    let f_out = ArchFlags {
        af: ext.undef_flags.af,
        of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
        ..f_raw
    };
    let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
    lemma_compute_double_shift_props(left, width, vd, vs, raw_c, s.flags, dummy_f);
    match (spec_word_to_public(sw_d, width), spec_word_to_public(sw_s, width)) {
        (Some(pvd), Some(pvs)) => {
            assert(vd == pvd && vs == pvs);
            let bits = spec_width_bits(width);
            let (pres, pf_out) = spec_compute_double_shift(left, width, pvd, pvs, raw_c, dummy_f);
            let rf = if cnt == bits {
                spec_flags_taint_arith(rel_pre.flags.df)
            } else {
                RelFlags {
                    cf: SecBit::Public(pf_out.cf),
                    pf: SecBit::Public(pf_out.pf),
                    af: SecBit::Secret,
                    zf: SecBit::Public(pf_out.zf),
                    sf: SecBit::Public(pf_out.sf),
                    of: if cnt == 1u64 { SecBit::Public(pf_out.of) } else { SecBit::Secret },
                    df: rel_pre.flags.df,
                }
            };
            lemma_write_loc_sound(rel_pre, env, s, loc, width, true, spec_word_from_public(pres), res, rf, f_out, fallthrough, rel_post);
        }
        _ => {
            let rf = spec_flags_taint_arith(rel_pre.flags.df);
            lemma_write_loc_sound(rel_pre, env, s, loc, width, true, spec_word_secret(), res, rf, f_out, fallthrough, rel_post);
        }
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_bt_refines(
    set_bit: bool,
    width: Width,
    base: RegOrMem,
    bit_off: Operand,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(X86Inst::BitTest { set_bit, width, base, bit_off }, inst_len, rel_pre) == Some(rel_post),
    ensures
        eval_inst_ext_spec(X86Inst::BitTest { set_bit, width, base, bit_off }, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(X86Inst::BitTest { set_bit, width, base, bit_off }, inst_len, ext, s).unwrap().1
            == spec_step_obs_ct(X86Inst::BitTest { set_bit, width, base, bit_off }, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(X86Inst::BitTest { set_bit, width, base, bit_off }, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_dshift_bt_spec);
    reveal(spec_step_dshift_bt_ct);
    reveal(spec_step_dshift_bt_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    lemma_resolve_and_read_sound(rel_pre, env, s, base, width, true, fallthrough);
    lemma_read_operand_sound(rel_pre, env, s, bit_off, width, true, fallthrough);
    let (loc, _) = spec_resolve_rm_ct(rel_pre, base, width, fallthrough).unwrap();
    let sw_a = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
    let (sw_b, _) = spec_read_operand_ct(rel_pre, bit_off, width, true, fallthrough).unwrap();
    let va = spec_read_loc_concrete(s, loc, width, true).unwrap();
    let (vb, _) = spec_read_operand_concrete(s, bit_off, width, true, fallthrough).unwrap();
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
    match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width)) {
        (Some(pva), Some(pvb)) => {
            assert(va == pva && vb == pvb);
            let rf = RelFlags {
                cf: SecBit::Public(cf), pf: SecBit::Secret, af: SecBit::Secret,
                zf: rel_pre.flags.zf, sf: SecBit::Secret, of: SecBit::Secret, df: rel_pre.flags.df,
            };
            if set_bit {
                lemma_write_loc_sound(rel_pre, env, s, loc, width, true, spec_word_from_public(res), res, rf, f_out, fallthrough, rel_post);
            }
        }
        _ => {
            let rf = RelFlags {
                cf: SecBit::Secret, pf: SecBit::Secret, af: SecBit::Secret,
                zf: rel_pre.flags.zf, sf: SecBit::Secret, of: SecBit::Secret, df: rel_pre.flags.df,
            };
            if set_bit {
                lemma_write_loc_sound(rel_pre, env, s, loc, width, true, spec_word_secret(), res, rf, f_out, fallthrough, rel_post);
            }
        }
    }
}

proof fn lemma_step_dshift_bt_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(spec_step_inst_ct);
    match inst {
        X86Inst::DoubleShift { left, width, dst, src_reg, count } => {
            reveal(spec_step_dshift_bt_ct);
            let raw_c = match count {
                ShiftCount::Imm(c) => c,
                ShiftCount::Cl => match spec_read_reg_rel(rel_pre.regs, 1u8, Width::W8, true).bytes[0] {
                    SecByte::Public(c) => {
                        lemma_cl_byte_sound(rel_pre, env, s, c);
                        c
                    }
                    _ => 0u8,
                },
            };
            let cnt = (raw_c & spec_shift_mask(width)) as u64;
            if cnt == 0u64 || cnt > spec_width_bits(width) {
                lemma_step_dshift_noop_refines(left, width, dst, src_reg, count, raw_c, inst_len, ext, rel_pre, rel_post, env, s);
            } else {
                lemma_step_dshift_active_refines(left, width, dst, src_reg, count, raw_c, inst_len, ext, rel_pre, rel_post, env, s);
            }
        }
        X86Inst::BitTest { set_bit, width, base, bit_off } => {
            lemma_step_bt_refines(set_bit, width, base, bit_off, inst_len, ext, rel_pre, rel_post, env, s);
        }
        _ => {}
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_mul_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Mul { .. }),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_mul_div_spec);
    reveal(spec_step_mul_div_ct);
    reveal(spec_step_mul_div_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    if let X86Inst::Mul { signed, width, form } = inst {
        match form {
            MulForm::OneOp { src } => {
                lemma_resolve_and_read_sound(rel_pre, env, s, src, width, true, fallthrough);
                lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, width, true);
                let (loc, _) = spec_resolve_rm_ct(rel_pre, src, width, fallthrough).unwrap();
                let sw_b = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
                let sw_a = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
                let va = spec_read_reg_concrete(s.regs, 0u8, width, true);
                let vb = spec_read_loc_concrete(s, loc, width, true).unwrap();
                let (lo, hi, _ovf) = spec_compute_mul128(signed, width, va, vb);
                match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width)) {
                    (Some(pva), Some(pvb)) => {
                        assert(va == pva && vb == pvb);
                        if width == Width::W8 {
                            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, Width::W16, true, spec_word_from_public(lo), lo);
                        } else {
                            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, width, true, spec_word_from_public(lo), lo);
                            let rr1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, spec_word_from_public(lo));
                            let sr1 = spec_write_reg_concrete(s.regs, 0u8, width, true, lo);
                            lemma_write_reg_rel_sound(rr1, env, sr1, 2u8, width, true, spec_word_from_public(hi), hi);
                        }
                    }
                    _ => {
                        if width == Width::W8 {
                            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, Width::W16, true, spec_word_secret(), lo);
                        } else {
                            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, width, true, spec_word_secret(), lo);
                            let rr1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, spec_word_secret());
                            let sr1 = spec_write_reg_concrete(s.regs, 0u8, width, true, lo);
                            lemma_write_reg_rel_sound(rr1, env, sr1, 2u8, width, true, spec_word_secret(), hi);
                        }
                    }
                }
            }
            MulForm::TwoOp { dst_reg, src } => {
                lemma_resolve_and_read_sound(rel_pre, env, s, src, width, true, fallthrough);
                lemma_read_reg_rel_sound(rel_pre, env, s, dst_reg, width, true);
                let (loc, _) = spec_resolve_rm_ct(rel_pre, src, width, fallthrough).unwrap();
                let sw_b = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
                let sw_a = spec_read_reg_rel(rel_pre.regs, dst_reg, width, true);
                let va = spec_read_reg_concrete(s.regs, dst_reg, width, true);
                let vb = spec_read_loc_concrete(s, loc, width, true).unwrap();
                let (lo, _, _) = spec_compute_mul128(true, width, va, vb);
                let out_sw = match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width)) {
                    (Some(pva), Some(pvb)) => {
                        assert(va == pva && vb == pvb);
                        spec_word_from_public(lo)
                    }
                    _ => spec_word_secret(),
                };
                lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, out_sw, lo);
            }
            MulForm::ThreeOp { dst_reg, src, imm } => {
                lemma_resolve_and_read_sound(rel_pre, env, s, src, width, true, fallthrough);
                let (loc, _) = spec_resolve_rm_ct(rel_pre, src, width, fallthrough).unwrap();
                let sw_a = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
                let va = spec_read_loc_concrete(s, loc, width, true).unwrap();
                let (lo, _, _) = spec_compute_mul128(true, width, va, imm);
                let out_sw = match spec_word_to_public(sw_a, width) {
                    Some(pva) => {
                        assert(va == pva);
                        spec_word_from_public(lo)
                    }
                    None => spec_word_secret(),
                };
                lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, out_sw, lo);
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_step_bmi2_adx_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        matches!(inst, X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. }),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
    ensures
        eval_inst_raw_spec(inst, inst_len, s).is_some(),
        eval_inst_raw_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_raw_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_raw_spec(inst, inst_len, s).unwrap().0),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_inst_raw_spec);
    reveal(eval_bmi2_adx_spec);
    reveal(spec_step_bmi2_adx_ct);
    reveal(spec_step_bmi2_adx_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mulx { width, dst_hi, dst_lo, src } => {
            lemma_resolve_and_read_sound(rel_pre, env, s, src, width, true, fallthrough);
            lemma_read_reg_rel_sound(rel_pre, env, s, 2u8, width, true);
            let (loc, _) = spec_resolve_rm_ct(rel_pre, src, width, fallthrough).unwrap();
            let sw_b = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
            let sw_a = spec_read_reg_rel(rel_pre.regs, 2u8, width, true);
            let va = spec_read_reg_concrete(s.regs, 2u8, width, true);
            let vb = spec_read_loc_concrete(s, loc, width, true).unwrap();
            let (lo, hi, _ovf) = spec_compute_mul128(false, width, va, vb);
            let (sw_lo, sw_hi) = match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width)) {
                (Some(pva), Some(pvb)) => {
                    assert(va == pva && vb == pvb);
                    (spec_word_from_public(lo), spec_word_from_public(hi))
                }
                _ => (spec_word_secret(), spec_word_secret()),
            };
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_lo, width, true, sw_lo, lo);
            let rr1 = spec_write_reg_rel(rel_pre.regs, dst_lo, width, true, sw_lo);
            let sr1 = spec_write_reg_concrete(s.regs, dst_lo, width, true, lo);
            lemma_write_reg_rel_sound(rr1, env, sr1, dst_hi, width, true, sw_hi, hi);
        }
        X86Inst::Adcx { width, dst_reg, src } => {
            lemma_resolve_and_read_sound(rel_pre, env, s, src, width, true, fallthrough);
            lemma_read_reg_rel_sound(rel_pre, env, s, dst_reg, width, true);
            let (loc, _) = spec_resolve_rm_ct(rel_pre, src, width, fallthrough).unwrap();
            let sw_b = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
            let sw_a = spec_read_reg_rel(rel_pre.regs, dst_reg, width, true);
            let va = spec_read_reg_concrete(s.regs, dst_reg, width, true);
            let vb = spec_read_loc_concrete(s, loc, width, true).unwrap();
            let (res, cf_out) = spec_compute_adcx_adox(va, vb, s.flags.cf, width);
            match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width), rel_pre.flags.cf) {
                (Some(pva), Some(pvb), SecBit::Public(cf_in)) => {
                    assert(va == pva && vb == pvb && s.flags.cf == cf_in);
                    lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, spec_word_from_public(res), res);
                }
                _ => {
                    lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, spec_word_secret(), res);
                }
            }
        }
        X86Inst::Adox { width, dst_reg, src } => {
            lemma_resolve_and_read_sound(rel_pre, env, s, src, width, true, fallthrough);
            lemma_read_reg_rel_sound(rel_pre, env, s, dst_reg, width, true);
            let (loc, _) = spec_resolve_rm_ct(rel_pre, src, width, fallthrough).unwrap();
            let sw_b = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
            let sw_a = spec_read_reg_rel(rel_pre.regs, dst_reg, width, true);
            let va = spec_read_reg_concrete(s.regs, dst_reg, width, true);
            let vb = spec_read_loc_concrete(s, loc, width, true).unwrap();
            let (res, of_out) = spec_compute_adcx_adox(va, vb, s.flags.of, width);
            match (spec_word_to_public(sw_a, width), spec_word_to_public(sw_b, width), rel_pre.flags.of) {
                (Some(pva), Some(pvb), SecBit::Public(of_in)) => {
                    assert(va == pva && vb == pvb && s.flags.of == of_in);
                    lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, spec_word_from_public(res), res);
                }
                _ => {
                    lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, spec_word_secret(), res);
                }
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_perm_frame_bmi2_adx(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        matches!(inst, X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. }),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_bmi2_adx_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mulx { width, src, .. }
        | X86Inst::Adcx { width, src, .. }
        | X86Inst::Adox { width, src, .. } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, src, width, fallthrough).unwrap();
            lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, true);
        }
        _ => {}
    }
}

proof fn lemma_read_vec_mem_perm_mono(
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
    ea: u64,
    n: nat,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        crate::isa::simd::spec_read_vec_mem_concrete(s_sub, ea, n).is_some(),
    ensures
        crate::isa::simd::spec_read_vec_mem_concrete(s_sup, ea, n)
            == crate::isa::simd::spec_read_vec_mem_concrete(s_sub, ea, n),
{
    assert(crate::isa::simd::spec_mem_bytes_readable(s_sup.mem_readable, ea, n)) by {
        assert forall|k: int| 0 <= k < (n as int) implies #[trigger] s_sup.mem_readable[(ea as int + k) as u64] by {
            let a = (ea as int + k) as u64;
            assert(s_sub.mem_readable[a]);
        };
    };
    let r_sub = crate::isa::simd::spec_read_vec_mem_concrete(s_sub, ea, n).unwrap();
    let r_sup = crate::isa::simd::spec_read_vec_mem_concrete(s_sup, ea, n).unwrap();
    assert forall|i: int| 0 <= i < 32 implies r_sub[i] == r_sup[i] by {
        if i < (n as int) {
            let a = (ea as int + i) as u64;
            assert(s_sub.mem_readable[a]);
        }
    };
    assert(r_sub =~= r_sup);
}

proof fn lemma_write_vec_mem_perm_frame(
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
    ea: u64,
    n: nat,
    val: Seq<u8>,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        crate::isa::simd::spec_write_vec_mem_concrete(s_sub, ea, n, val).is_some(),
    ensures
        crate::isa::simd::spec_write_vec_mem_concrete(s_sup, ea, n, val)
            == crate::isa::simd::spec_write_vec_mem_concrete(s_sub, ea, n, val),
        ({
            let m_sub = crate::isa::simd::spec_write_vec_mem_concrete(s_sub, ea, n, val).unwrap();
            forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> m_sub[a] == s_sub.mem[a]
        }),
{
    assert(crate::isa::simd::spec_mem_bytes_writable(s_sup.mem_writable, ea, n)) by {
        assert forall|k: int| 0 <= k < (n as int) implies #[trigger] s_sup.mem_writable[(ea as int + k) as u64] by {
            let a = (ea as int + k) as u64;
            assert(s_sub.mem_writable[a]);
        };
    };
    assert(crate::isa::simd::spec_mem_bytes_no_sink(s_sup.mem_sink, ea, n)) by {
        assert forall|k: int| 0 <= k < (n as int) implies !(#[trigger] s_sup.mem_sink[(ea as int + k) as u64]) by {
            let a = (ea as int + k) as u64;
            assert(s_sub.mem_writable[a]);
            assert(!s_sub.mem_sink[a]);
        };
    };
    let m_sub = crate::isa::simd::spec_write_vec_mem_concrete(s_sub, ea, n, val).unwrap();
    let m_sup = crate::isa::simd::spec_write_vec_mem_concrete(s_sup, ea, n, val).unwrap();
    assert forall|a: u64| #[trigger] m_sub.dom().contains(a) <==> m_sup.dom().contains(a) by {
        crate::isa::model::lemma_all_u64_set_contains(a);
    };
    assert forall|a: u64| #[trigger] m_sub.dom().contains(a) implies m_sub[a] == m_sup[a] by {
        crate::isa::model::lemma_all_u64_set_contains(a);
    };
    assert forall|a: u64| !#[trigger] s_sub.mem_writable[a] implies m_sub[a] == s_sub.mem[a] by {
        crate::isa::model::lemma_all_u64_set_contains(a);
        if (ea as int) <= (a as int) && (a as int) < (ea as int) + (n as int) {
            let k = (a as int) - (ea as int);
            assert(0 <= k && k < (n as int));
            assert(s_sub.mem_writable[(ea as int + k) as u64]);
            assert((ea as int + k) as u64 == a);
            assert(false);
        }
    };
    assert(m_sub =~= m_sup);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
proof fn lemma_eval_perm_frame_simd_alu(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(X86Inst::Simd(si), inst_len, s_sub).is_some(),
        matches!(si,
            crate::isa::simd::SimdInst::SimdBin { .. }
            | crate::isa::simd::SimdInst::SimdShiftImm { .. }
            | crate::isa::simd::SimdInst::SimdShuffleImm { .. }
            | crate::isa::simd::SimdInst::SimdBinImm { .. }
        ),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(X86Inst::Simd(si), inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(X86Inst::Simd(si), inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(crate::isa::simd::eval_simd_inst_spec);
    use crate::isa::simd::SimdInst;
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match si {
        SimdInst::SimdBin { is_256, src2_is_mem: true, src2_mem, .. } => {
            let ea = spec_eval_addr_concrete(s_sub, src2_mem, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            lemma_read_vec_mem_perm_mono(s_sub, s_sup, ea, n);
        }
        SimdInst::SimdBinImm { op, is_256, src2_is_mem: true, src2_mem, .. } => {
            let ea = spec_eval_addr_concrete(s_sub, src2_mem, fallthrough).unwrap();
            let n: nat = if matches!(op, crate::isa::simd::SimdBinImmOp::Vinserti128) || !is_256 { 16 } else { 32 };
            lemma_read_vec_mem_perm_mono(s_sub, s_sup, ea, n);
        }
        SimdInst::SimdShuffleImm { is_256, src_is_mem: true, src_mem, .. } => {
            let ea = spec_eval_addr_concrete(s_sub, src_mem, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            lemma_read_vec_mem_perm_mono(s_sub, s_sup, ea, n);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
proof fn lemma_eval_perm_frame_simd_scalar_mem(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(X86Inst::Simd(si), inst_len, s_sub).is_some(),
        matches!(si,
            crate::isa::simd::SimdInst::VmovdToXmm { .. }
            | crate::isa::simd::SimdInst::VmovqToXmm { .. }
            | crate::isa::simd::SimdInst::VmovdFromXmm { .. }
            | crate::isa::simd::SimdInst::VmovqFromXmm { .. }
        ),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(X86Inst::Simd(si), inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(X86Inst::Simd(si), inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(crate::isa::simd::eval_simd_inst_spec);
    use crate::isa::simd::SimdInst;
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdToXmm { src: RegOrMem::Mem(addr), .. } => {
            let ea = spec_eval_addr_concrete(s_sub, addr, fallthrough).unwrap();
            lemma_read_mem_perm_mono(s_sub, s_sup, ea, Width::W32);
        }
        SimdInst::VmovqToXmm { src: RegOrMem::Mem(addr), .. } => {
            let ea = spec_eval_addr_concrete(s_sub, addr, fallthrough).unwrap();
            lemma_read_mem_perm_mono(s_sub, s_sup, ea, Width::W64);
        }
        SimdInst::VmovdFromXmm { dst: RegOrMem::Mem(addr), src } => {
            let ea = spec_eval_addr_concrete(s_sub, addr, fallthrough).unwrap();
            let v = crate::isa::simd::spec_read_ymm_concrete(s_sub.ymm, src);
            let val = spec_pack_u64(v[0], v[1], v[2], v[3], 0u8, 0u8, 0u8, 0u8);
            lemma_write_mem_perm_frame(s_sub, s_sup, ea, Width::W32, val);
        }
        SimdInst::VmovqFromXmm { dst: RegOrMem::Mem(addr), src } => {
            let ea = spec_eval_addr_concrete(s_sub, addr, fallthrough).unwrap();
            let v = crate::isa::simd::spec_read_ymm_concrete(s_sub.ymm, src);
            let val = spec_pack_u64(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]);
            lemma_write_mem_perm_frame(s_sub, s_sup, ea, Width::W64, val);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_eval_perm_frame_simd_store(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(X86Inst::Simd(si), inst_len, s_sub).is_some(),
        matches!(si,
            crate::isa::simd::SimdInst::VmovdquStore { .. }
            | crate::isa::simd::SimdInst::VmovdqaStore { .. }
            | crate::isa::simd::SimdInst::Vextracti128 { .. }
        ),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(X86Inst::Simd(si), inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(X86Inst::Simd(si), inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_sink_write_obs);
    reveal(crate::isa::simd::eval_simd_inst_spec);
    use crate::isa::simd::SimdInst;
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdquStore { is_256, src, dst } | SimdInst::VmovdqaStore { is_256, src, dst } => {
            let ea = spec_eval_addr_concrete(s_sub, dst, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            let v = crate::isa::simd::spec_read_ymm_concrete(s_sub.ymm, src);
            lemma_write_vec_mem_perm_frame(s_sub, s_sup, ea, n, v);
        }
        SimdInst::Vextracti128 { dst_is_mem: true, dst_mem, src, imm, .. } => {
            let ea = spec_eval_addr_concrete(s_sub, dst_mem, fallthrough).unwrap();
            let v = crate::isa::simd::spec_read_ymm_concrete(s_sub.ymm, src);
            let off: int = if (imm & 1u8) != 0u8 { 16 } else { 0 };
            let half = Seq::new(32, |i: int| if i < 16 { v[off + i] } else { 0u8 });
            lemma_write_vec_mem_perm_frame(s_sub, s_sup, ea, 16, half);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(800)]
proof fn lemma_eval_perm_frame_simd(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(X86Inst::Simd(si), inst_len, s_sub).is_some(),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(X86Inst::Simd(si), inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(X86Inst::Simd(si), inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    use crate::isa::simd::SimdInst;
    if matches!(si, SimdInst::VmovdToXmm { .. } | SimdInst::VmovqToXmm { .. } | SimdInst::VmovdFromXmm { .. } | SimdInst::VmovqFromXmm { .. }) {
        lemma_eval_perm_frame_simd_scalar_mem(si, inst_len, s_sub, s_sup);
        return;
    }
    if matches!(si, SimdInst::VmovdquStore { .. } | SimdInst::VmovdqaStore { .. } | SimdInst::Vextracti128 { .. }) {
        lemma_eval_perm_frame_simd_store(si, inst_len, s_sub, s_sup);
        return;
    }
    if matches!(si, SimdInst::SimdBin { .. } | SimdInst::SimdShiftImm { .. } | SimdInst::SimdShuffleImm { .. } | SimdInst::SimdBinImm { .. }) {
        lemma_eval_perm_frame_simd_alu(si, inst_len, s_sub, s_sup);
        return;
    }
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(crate::isa::simd::eval_simd_inst_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match si {
        SimdInst::VmovdquLoad { is_256, src, .. } | SimdInst::VmovdqaLoad { is_256, src, .. } => {
            let ea = spec_eval_addr_concrete(s_sub, src, fallthrough).unwrap();
            let n: nat = if is_256 { 32 } else { 16 };
            lemma_read_vec_mem_perm_mono(s_sub, s_sup, ea, n);
        }
        SimdInst::Vbroadcasti128 { src, .. } => {
            let ea = spec_eval_addr_concrete(s_sub, src, fallthrough).unwrap();
            lemma_read_vec_mem_perm_mono(s_sub, s_sup, ea, 16);
        }
        SimdInst::Vpbroadcast { src_is_mem: true, src_mem, elem, .. } => {
            let ea = spec_eval_addr_concrete(s_sub, src_mem, fallthrough).unwrap();
            lemma_read_mem_perm_mono(s_sub, s_sup, ea, crate::isa::simd::spec_elem_width(elem));
        }
        _ => {}
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_div_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Div { .. }),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_mul_div_spec);
    reveal(spec_step_mul_div_ct);
    reveal(spec_step_mul_div_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    if let X86Inst::Div { signed, width, src } = inst {
        lemma_resolve_and_read_sound(rel_pre, env, s, src, width, true, fallthrough);
        if width == Width::W8 {
            lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, Width::W16, true);
        } else {
            lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, width, true);
            lemma_read_reg_rel_sound(rel_pre, env, s, 2u8, width, true);
        }
        let (loc, _) = spec_resolve_rm_ct(rel_pre, src, width, fallthrough).unwrap();
        let div_v = spec_read_loc_concrete(s, loc, width, true).unwrap();
        let lo = if width == Width::W8 {
            spec_read_reg_concrete(s.regs, 0u8, Width::W16, true)
        } else {
            spec_read_reg_concrete(s.regs, 0u8, width, true)
        };
        let hi = if width == Width::W8 { 0u64 } else { spec_read_reg_concrete(s.regs, 2u8, width, true) };
        let (q, r) = spec_compute_div(signed, width, lo, hi, div_v).unwrap();
        if width == Width::W8 {
            let comb = (q & 0xffu64) | ((r & 0xffu64) << 8u64);
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, Width::W16, true, spec_word_from_public(comb), comb);
        } else {
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, width, true, spec_word_from_public(q), q);
            let rr1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, spec_word_from_public(q));
            let sr1 = spec_write_reg_concrete(s.regs, 0u8, width, true, q);
            lemma_write_reg_rel_sound(rr1, env, sr1, 2u8, width, true, spec_word_from_public(r), r);
        }
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_misc_cond_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_misc_cond_spec);
    reveal(spec_step_misc_cond_ct);
    reveal(spec_step_misc_cond_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Bswap { width, reg } => {
            lemma_read_reg_rel_sound(rel_pre, env, s, reg, width, true);
            let sw = spec_read_reg_rel(rel_pre.regs, reg, width, true);
            let v = spec_read_reg_concrete(s.regs, reg, width, true);
            let out_v = spec_bswap_concrete(width, v);
            let out_sw = spec_bswap_rel(width, sw);
            if width == Width::W32 {
                lemma_pack_extract_roundtrip(
                    spec_extract_byte(v, 3), spec_extract_byte(v, 2),
                    spec_extract_byte(v, 1), spec_extract_byte(v, 0),
                    0, 0, 0, 0,
                );
                assert(sec_byte_matches(sw.bytes[0], env, spec_extract_byte(v, 0)));
                assert(sec_byte_matches(sw.bytes[1], env, spec_extract_byte(v, 1)));
                assert(sec_byte_matches(sw.bytes[2], env, spec_extract_byte(v, 2)));
                assert(sec_byte_matches(sw.bytes[3], env, spec_extract_byte(v, 3)));
            } else {
                lemma_pack_extract_roundtrip(
                    spec_extract_byte(v, 7), spec_extract_byte(v, 6),
                    spec_extract_byte(v, 5), spec_extract_byte(v, 4),
                    spec_extract_byte(v, 3), spec_extract_byte(v, 2),
                    spec_extract_byte(v, 1), spec_extract_byte(v, 0),
                );
                assert(sec_byte_matches(sw.bytes[0], env, spec_extract_byte(v, 0)));
                assert(sec_byte_matches(sw.bytes[1], env, spec_extract_byte(v, 1)));
                assert(sec_byte_matches(sw.bytes[2], env, spec_extract_byte(v, 2)));
                assert(sec_byte_matches(sw.bytes[3], env, spec_extract_byte(v, 3)));
                assert(sec_byte_matches(sw.bytes[4], env, spec_extract_byte(v, 4)));
                assert(sec_byte_matches(sw.bytes[5], env, spec_extract_byte(v, 5)));
                assert(sec_byte_matches(sw.bytes[6], env, spec_extract_byte(v, 6)));
                assert(sec_byte_matches(sw.bytes[7], env, spec_extract_byte(v, 7)));
            }
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, reg, width, true, out_sw, out_v);
        }
        X86Inst::Setcc { cc, has_rex, dst } => {
            lemma_resolve_and_read_sound(rel_pre, env, s, dst, Width::W8, has_rex, fallthrough);
            let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, Width::W8, fallthrough).unwrap();
            let cb: u64 = if spec_eval_cond(s.flags, cc) { 1u64 } else { 0u64 };
            let b0 = match spec_eval_cond_ct(rel_pre.flags, cc) {
                SecBit::Public(b) => {
                    lemma_eval_cond_ct_sound(rel_pre.flags, s.flags, cc, b);
                    assert(spec_extract_byte(1u64, 0) == 1u8 && spec_extract_byte(0u64, 0) == 0u8) by (compute);
                    SecByte::Public(if b { 1u8 } else { 0u8 })
                }
                SecBit::Secret => SecByte::Secret,
            };
            let sw = SecWord {
                bytes: [
                    b0, SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
                    SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
                ],
            };
            lemma_write_loc_sound(rel_pre, env, s, loc, Width::W8, has_rex, sw, cb, rel_pre.flags, s.flags, fallthrough, rel_post);
        }
        X86Inst::Cmovcc { cc, width, dst_reg, src } => {
            lemma_resolve_and_read_sound(rel_pre, env, s, src, width, true, fallthrough);
            lemma_read_reg_rel_sound(rel_pre, env, s, dst_reg, width, true);
            let (loc, _) = spec_resolve_rm_ct(rel_pre, src, width, fallthrough).unwrap();
            let sw_s = spec_read_loc_ct(rel_pre, loc, width, true).unwrap();
            let sw_d = spec_read_reg_rel(rel_pre.regs, dst_reg, width, true);
            let vs = spec_read_loc_concrete(s, loc, width, true).unwrap();
            let vd = spec_read_reg_concrete(s.regs, dst_reg, width, true);
            let chosen = if spec_eval_cond(s.flags, cc) { vs } else { vd };
            let out_sw = match spec_eval_cond_ct(rel_pre.flags, cc) {
                SecBit::Public(true) => {
                    lemma_eval_cond_ct_sound(rel_pre.flags, s.flags, cc, true);
                    sw_s
                }
                SecBit::Public(false) => {
                    lemma_eval_cond_ct_sound(rel_pre.flags, s.flags, cc, false);
                    sw_d
                }
                SecBit::Secret => {
                    let m = spec_cmov_merge_word(sw_d, sw_s);
                    assert forall|k: int| 0 <= k < width.spec_bytes() implies
                        sec_byte_matches(#[trigger] m.bytes[k], env, spec_extract_byte(chosen, k))
                    by {
                        assert(sec_byte_matches(sw_s.bytes[k], env, spec_extract_byte(vs, k)));
                        assert(sec_byte_matches(sw_d.bytes[k], env, spec_extract_byte(vd, k)));
                    };
                    m
                }
            };
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, out_sw, chosen);
        }
        _ => {}
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_stack_branch_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_stack_branch_spec);
    reveal(spec_step_stack_branch_ct);
    reveal(spec_step_stack_branch_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { src_op } => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 4u8, Width::W64, true);
            lemma_read_operand_sound(rel_pre, env, s, src_op, Width::W64, true, fallthrough);
            let rsp = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            let (sw, _) = spec_read_operand_ct(rel_pre, src_op, Width::W64, true, fallthrough).unwrap();
            let (val, _) = spec_read_operand_concrete(s, src_op, Width::W64, true, fallthrough).unwrap();
            let new_rsp = rsp.wrapping_sub(8u64);
            let m = spec_write_mem_rel(rel_pre, new_rsp, Width::W64, sw).unwrap();
            lemma_attach_sink_write_mem_sound(rel_pre, env, s, new_rsp, Width::W64, sw, val, m);
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp), new_rsp);
        }
        X86Inst::Pop { dst_reg } => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 4u8, Width::W64, true);
            let rsp = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            let sw = spec_read_mem_rel(rel_pre, rsp, Width::W64).unwrap();
            lemma_read_mem_rel_sound(rel_pre, env, s, rsp, Width::W64, sw);
            let val = spec_read_mem_concrete(s, rsp, Width::W64).unwrap();
            let new_rsp = rsp.wrapping_add(8u64);
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp), new_rsp);
            let rr1 = spec_write_reg_rel(rel_pre.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp));
            let sr1 = spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, new_rsp);
            lemma_write_reg_rel_sound(rr1, env, sr1, dst_reg, Width::W64, true, sw, val);
        }
        X86Inst::Leave => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 5u8, Width::W64, true);
            let rbp = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 5u8, Width::W64, true), Width::W64).unwrap();
            let sw = spec_read_mem_rel(rel_pre, rbp, Width::W64).unwrap();
            lemma_read_mem_rel_sound(rel_pre, env, s, rbp, Width::W64, sw);
            let val = spec_read_mem_concrete(s, rbp, Width::W64).unwrap();
            let new_rsp = rbp.wrapping_add(8u64);
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp), new_rsp);
            let rr1 = spec_write_reg_rel(rel_pre.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp));
            let sr1 = spec_write_reg_concrete(s.regs, 4u8, Width::W64, true, new_rsp);
            lemma_write_reg_rel_sound(rr1, env, sr1, 5u8, Width::W64, true, sw, val);
        }
        X86Inst::Jmp { .. } => {}
        X86Inst::Jcc { cc, .. } => {
            match spec_eval_cond_ct(rel_pre.flags, cc) {
                SecBit::Public(b) => {
                    lemma_eval_cond_ct_sound(rel_pre.flags, s.flags, cc, b);
                }
                SecBit::Secret => {}
            }
        }
        X86Inst::Call { .. } => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 4u8, Width::W64, true);
            let rsp = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            let new_rsp = rsp.wrapping_sub(8u64);
            let sw_ret = spec_word_from_public(fallthrough);
            let m = spec_write_mem_rel(rel_pre, new_rsp, Width::W64, sw_ret).unwrap();
            lemma_attach_sink_write_mem_sound(rel_pre, env, s, new_rsp, Width::W64, sw_ret, fallthrough, m);
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp), new_rsp);
        }
        X86Inst::Ret => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 4u8, Width::W64, true);
            let rsp = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            let ret_sw = spec_read_mem_rel(rel_pre, rsp, Width::W64).unwrap();
            lemma_read_mem_rel_sound(rel_pre, env, s, rsp, Width::W64, ret_sw);
            let new_rsp = rsp.wrapping_add(8u64);
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp), new_rsp);
        }
        _ => {}
    }
}

#[verifier::rlimit(20)]
proof fn lemma_step_rep_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(eval_rep_spec);
    reveal(spec_step_rep_ct);
    reveal(spec_step_rep_obs_ct);
    match inst {
        X86Inst::RepMovs { width } => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 1u8, Width::W64, true);
            let rcx = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 1u8, Width::W64, true), Width::W64).unwrap();
            let df = match rel_pre.flags.df { SecBit::Public(b) => b, _ => false };
            assert(s.flags.df == df);
            if rcx != 0u64 {
                lemma_read_reg_rel_sound(rel_pre, env, s, 6u8, Width::W64, true);
                lemma_read_reg_rel_sound(rel_pre, env, s, 7u8, Width::W64, true);
                let rsi = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 6u8, Width::W64, true), Width::W64).unwrap();
                let rdi = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 7u8, Width::W64, true), Width::W64).unwrap();
                let step = if df { 0u64.wrapping_sub(spec_width_u8(width) as u64) } else { spec_width_u8(width) as u64 };
                let sw = spec_read_mem_rel(rel_pre, rsi, width).unwrap();
                lemma_read_mem_rel_sound(rel_pre, env, s, rsi, width, sw);
                let val = spec_read_mem_concrete(s, rsi, width).unwrap();
                let m = spec_write_mem_rel(rel_pre, rdi, width, sw).unwrap();
                lemma_attach_sink_write_mem_sound(rel_pre, env, s, rdi, width, sw, val, m);
                let n_rsi = rsi.wrapping_add(step);
                let n_rdi = rdi.wrapping_add(step);
                let n_rcx = rcx.wrapping_sub(1u64);
                lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 6u8, Width::W64, true, spec_word_from_public(n_rsi), n_rsi);
                let rr1 = spec_write_reg_rel(rel_pre.regs, 6u8, Width::W64, true, spec_word_from_public(n_rsi));
                let sr1 = spec_write_reg_concrete(s.regs, 6u8, Width::W64, true, n_rsi);
                lemma_write_reg_rel_sound(rr1, env, sr1, 7u8, Width::W64, true, spec_word_from_public(n_rdi), n_rdi);
                let rr2 = spec_write_reg_rel(rr1, 7u8, Width::W64, true, spec_word_from_public(n_rdi));
                let sr2 = spec_write_reg_concrete(sr1, 7u8, Width::W64, true, n_rdi);
                lemma_write_reg_rel_sound(rr2, env, sr2, 1u8, Width::W64, true, spec_word_from_public(n_rcx), n_rcx);
            }
        }
        X86Inst::RepStos { width } => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 1u8, Width::W64, true);
            let rcx = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 1u8, Width::W64, true), Width::W64).unwrap();
            let df = match rel_pre.flags.df { SecBit::Public(b) => b, _ => false };
            assert(s.flags.df == df);
            if rcx != 0u64 {
                lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, width, true);
                lemma_read_reg_rel_sound(rel_pre, env, s, 7u8, Width::W64, true);
                let rdi = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 7u8, Width::W64, true), Width::W64).unwrap();
                let step = if df { 0u64.wrapping_sub(spec_width_u8(width) as u64) } else { spec_width_u8(width) as u64 };
                let sw_rax = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
                let rax = spec_read_reg_concrete(s.regs, 0u8, width, true);
                let m = spec_write_mem_rel(rel_pre, rdi, width, sw_rax).unwrap();
                lemma_attach_sink_write_mem_sound(rel_pre, env, s, rdi, width, sw_rax, rax, m);
                let n_rdi = rdi.wrapping_add(step);
                let n_rcx = rcx.wrapping_sub(1u64);
                lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 7u8, Width::W64, true, spec_word_from_public(n_rdi), n_rdi);
                let rr1 = spec_write_reg_rel(rel_pre.regs, 7u8, Width::W64, true, spec_word_from_public(n_rdi));
                let sr1 = spec_write_reg_concrete(s.regs, 7u8, Width::W64, true, n_rdi);
                lemma_write_reg_rel_sound(rr1, env, sr1, 1u8, Width::W64, true, spec_word_from_public(n_rcx), n_rcx);
            }
        }
        _ => {}
    }
}

proof fn lemma_step_port_out_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::PortOut { .. }),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_port_io_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_port_out_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_port_io_obs_ct);
    if let X86Inst::PortOut { width, port } = inst {
        if let PortOperand::Dx = port {
            lemma_read_reg_rel_sound(rel_pre, env, s, 2u8, Width::W16, true);
        }
        lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, width, true);
    }
}

proof fn lemma_step_port_in_ext_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::PortIn { .. }),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_port_io_spec);
    reveal(spec_step_inst_ext_ct);
    reveal(spec_step_port_in_ext_ct);
    reveal(spec_step_obs_ext_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_port_io_obs_ct);
    if let X86Inst::PortIn { width, port } = inst {
        if let PortOperand::Dx = port {
            lemma_read_reg_rel_sound(rel_pre, env, s, 2u8, Width::W16, true);
        }
        let in_val = (ext.port_in_val as u64) & spec_width_mask(width);
        lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, width, true, spec_word_from_public(in_val), in_val);
    }
}

proof fn lemma_step_hw_rng_ext_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_hw_rng_spec);
    reveal(spec_step_inst_ext_ct);
    reveal(spec_step_hw_rng_ext_ct);
    reveal(spec_step_obs_ext_ct);
    reveal(spec_step_obs_raw_ct);
    match inst {
        X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => {
            let raw_val = if ext.rng_ok {
                s.rng_tape[s.rng_pos] & spec_width_mask(width)
            } else {
                0u64
            };
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, dst_reg, width, true, spec_word_secret(), raw_val);
        }
        _ => {}
    }
}

proof fn lemma_step_cpuid_rdtsc_ext_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Cpuid | X86Inst::Rdtsc),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_cpuid_rdtsc_spec);
    reveal(spec_step_inst_ext_ct);
    reveal(spec_step_cpuid_rdtsc_ext_ct);
    reveal(spec_step_obs_ext_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_cpuid_rdtsc_obs_ct);
    match inst {
        X86Inst::Cpuid => {
            lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, Width::W32, true);
            let eax_u64 = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 0u8, Width::W32, true), Width::W32).unwrap();
            let leaf = (eax_u64 & 0xffff_ffffu64) as u32;
            if spec_cpuid_leaf_uses_ecx(leaf) {
                lemma_read_reg_rel_sound(rel_pre, env, s, 1u8, Width::W32, true);
            }
            let v0 = ext.cpuid_out.0 as u64;
            let v1 = ext.cpuid_out.1 as u64;
            let v2 = ext.cpuid_out.2 as u64;
            let v3 = ext.cpuid_out.3 as u64;
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, Width::W32, true, spec_word_from_public(v0), v0);
            let r1_rel = spec_write_reg_rel(rel_pre.regs, 0u8, Width::W32, true, spec_word_from_public(v0));
            let r1_con = spec_write_reg_concrete(s.regs, 0u8, Width::W32, true, v0);
            lemma_write_reg_rel_sound(r1_rel, env, r1_con, 3u8, Width::W32, true, spec_word_from_public(v1), v1);
            let r2_rel = spec_write_reg_rel(r1_rel, 3u8, Width::W32, true, spec_word_from_public(v1));
            let r2_con = spec_write_reg_concrete(r1_con, 3u8, Width::W32, true, v1);
            lemma_write_reg_rel_sound(r2_rel, env, r2_con, 1u8, Width::W32, true, spec_word_from_public(v2), v2);
            let r3_rel = spec_write_reg_rel(r2_rel, 1u8, Width::W32, true, spec_word_from_public(v2));
            let r3_con = spec_write_reg_concrete(r2_con, 1u8, Width::W32, true, v2);
            lemma_write_reg_rel_sound(r3_rel, env, r3_con, 2u8, Width::W32, true, spec_word_from_public(v3), v3);
        }
        X86Inst::Rdtsc => {
            let lo = ext.rdtsc_val & 0xffff_ffffu64;
            let hi = (ext.rdtsc_val >> 32u64) & 0xffff_ffffu64;
            lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, Width::W32, true, spec_word_from_public(lo), lo);
            let r1_rel = spec_write_reg_rel(rel_pre.regs, 0u8, Width::W32, true, spec_word_from_public(lo));
            let r1_con = spec_write_reg_concrete(s.regs, 0u8, Width::W32, true, lo);
            lemma_write_reg_rel_sound(r1_rel, env, r1_con, 2u8, Width::W32, true, spec_word_from_public(hi), hi);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
proof fn lemma_step_xchg_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Xchg { .. }),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_rmw_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_rmw_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    if let X86Inst::Xchg { width, has_rex, reg, rm } = inst {
        lemma_resolve_and_read_sound(rel_pre, env, s, rm, width, has_rex, fallthrough);
        lemma_read_reg_rel_sound(rel_pre, env, s, reg, width, has_rex);
        let (loc, _) = spec_resolve_rm_ct(rel_pre, rm, width, fallthrough).unwrap();
        let sw_rm = spec_read_loc_ct(rel_pre, loc, width, has_rex).unwrap();
        let sw_reg = spec_read_reg_rel(rel_pre.regs, reg, width, has_rex);
        let v_rm = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
        let v_reg = spec_read_reg_concrete(s.regs, reg, width, has_rex);
        match loc {
            DstLoc::RegLoc(r2) => {
                lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, r2, width, has_rex, sw_reg, v_reg);
                let r1_rel = spec_write_reg_rel(rel_pre.regs, r2, width, has_rex, sw_reg);
                let r1_con = spec_write_reg_concrete(s.regs, r2, width, has_rex, v_reg);
                lemma_write_reg_rel_sound(r1_rel, env, r1_con, reg, width, has_rex, sw_rm, v_rm);
            }
            DstLoc::MemLoc(_) => {
                lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, reg, width, has_rex, sw_rm, v_rm);
                let rel_reg = SpecRelState {
                    regs: spec_write_reg_rel(rel_pre.regs, reg, width, has_rex, sw_rm),
                    ..rel_pre
                };
                let s_reg = SpecConcreteState {
                    regs: spec_write_reg_concrete(s.regs, reg, width, has_rex, v_rm),
                    ..s
                };
                reveal(spec_resolve_rm_ct);
                lemma_write_loc_sound(rel_reg, env, s_reg, loc, width, has_rex, sw_reg, v_reg, rel_pre.flags, s.flags, fallthrough, rel_post);
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
proof fn lemma_step_xadd_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Xadd { .. }),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_rmw_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_rmw_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    if let X86Inst::Xadd { width, has_rex, dst, src_reg } = inst {
        lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, has_rex, fallthrough);
        lemma_read_reg_rel_sound(rel_pre, env, s, src_reg, width, has_rex);
        let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
        let sw_d = spec_read_loc_ct(rel_pre, loc, width, has_rex).unwrap();
        let sw_s = spec_read_reg_rel(rel_pre.regs, src_reg, width, has_rex);
        let vd = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
        let vs = spec_read_reg_concrete(s.regs, src_reg, width, has_rex);
        let (sum, f_out) = spec_compute_alu(AluOp::Add, width, vd, vs, false, s.flags.df);
        lemma_compute_alu_props(AluOp::Add, width, vd, vs, false, false, s.flags.df, false);
        lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, src_reg, width, has_rex, sw_d, vd);
        let rel_src = SpecRelState {
            regs: spec_write_reg_rel(rel_pre.regs, src_reg, width, has_rex, sw_d),
            ..rel_pre
        };
        let s_src = SpecConcreteState {
            regs: spec_write_reg_concrete(s.regs, src_reg, width, has_rex, vd),
            ..s
        };
        reveal(spec_resolve_rm_ct);
        match (spec_word_to_public(sw_d, width), spec_word_to_public(sw_s, width)) {
            (Some(pvd), Some(pvs)) => {
                assert(vd == pvd && vs == pvs);
                let (psum, pf_out) = spec_compute_alu(AluOp::Add, width, pvd, pvs, false, false);
                let rf = RelFlags {
                    cf: SecBit::Public(pf_out.cf),
                    pf: SecBit::Public(pf_out.pf),
                    af: SecBit::Public(pf_out.af),
                    zf: SecBit::Public(pf_out.zf),
                    sf: SecBit::Public(pf_out.sf),
                    of: SecBit::Public(pf_out.of),
                    df: rel_pre.flags.df,
                };
                lemma_write_loc_sound(rel_src, env, s_src, loc, width, has_rex, spec_word_from_public(psum), sum, rf, f_out, fallthrough, rel_post);
            }
            _ => {
                let rf = RelFlags {
                    cf: SecBit::Secret,
                    pf: SecBit::Secret,
                    af: SecBit::Secret,
                    zf: SecBit::Secret,
                    sf: SecBit::Secret,
                    of: SecBit::Secret,
                    df: rel_pre.flags.df,
                };
                lemma_write_loc_sound(rel_src, env, s_src, loc, width, has_rex, spec_word_secret(), sum, rf, f_out, fallthrough, rel_post);
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
proof fn lemma_step_cmpxchg_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Cmpxchg { .. }),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_rmw_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_rmw_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    if let X86Inst::Cmpxchg { width, has_rex, dst, src_reg } = inst {
        lemma_resolve_and_read_sound(rel_pre, env, s, dst, width, has_rex, fallthrough);
        lemma_read_reg_rel_sound(rel_pre, env, s, src_reg, width, has_rex);
        lemma_read_reg_rel_sound(rel_pre, env, s, 0u8, width, true);
        let (loc, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
        let sw_d = spec_read_loc_ct(rel_pre, loc, width, has_rex).unwrap();
        let sw_s = spec_read_reg_rel(rel_pre.regs, src_reg, width, has_rex);
        let sw_acc = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
        let vd = spec_read_loc_concrete(s, loc, width, has_rex).unwrap();
        let vs = spec_read_reg_concrete(s.regs, src_reg, width, has_rex);
        let v_acc = spec_read_reg_concrete(s.regs, 0u8, width, true);
        let pv_acc = spec_word_to_public(sw_acc, width).unwrap();
        let pvd = spec_word_to_public(sw_d, width).unwrap();
        assert(v_acc == pv_acc && vd == pvd);
        lemma_compute_alu_props(AluOp::Cmp, width, v_acc, vd, false, false, s.flags.df, false);
        let (_, f_out) = spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, s.flags.df);
        let (_, pf_out) = spec_compute_alu(AluOp::Cmp, width, pv_acc, pvd, false, false);
        let eq = pf_out.zf;
        let rf = RelFlags {
            cf: SecBit::Public(pf_out.cf),
            pf: SecBit::Public(pf_out.pf),
            af: SecBit::Public(pf_out.af),
            zf: SecBit::Public(pf_out.zf),
            sf: SecBit::Public(pf_out.sf),
            of: SecBit::Public(pf_out.of),
            df: rel_pre.flags.df,
        };
        reveal(spec_resolve_rm_ct);
        match loc {
            DstLoc::MemLoc(_) => {
                if !eq {
                    lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, width, true, sw_d, vd);
                }
                let regs_acc_rel = if eq { rel_pre.regs } else { spec_write_reg_rel(rel_pre.regs, 0u8, width, true, sw_d) };
                let regs_acc_con = if eq { s.regs } else { spec_write_reg_concrete(s.regs, 0u8, width, true, vd) };
                let rel_acc = SpecRelState { regs: regs_acc_rel, ..rel_pre };
                let s_acc = SpecConcreteState { regs: regs_acc_con, ..s };
                let sw_w = if eq { sw_s } else { sw_d };
                let wval = if eq { vs } else { vd };
                lemma_write_loc_sound(rel_acc, env, s_acc, loc, width, has_rex, sw_w, wval, rf, f_out, fallthrough, rel_post);
            }
            DstLoc::RegLoc(_) => {
                if eq {
                    lemma_write_loc_sound(rel_pre, env, s, loc, width, has_rex, sw_s, vs, rf, f_out, fallthrough, rel_post);
                } else {
                    lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 0u8, width, true, sw_d, vd);
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
proof fn lemma_step_iret_refines(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Iretq),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_hlt_iret_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_iret_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_iret_obs_ct);
    lemma_read_reg_rel_sound(rel_pre, env, s, 4u8, Width::W64, true);
    let rsp = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64).unwrap();
    let sw_rip = spec_read_mem_rel(rel_pre, rsp, Width::W64).unwrap();
    let sw_cs = spec_read_mem_rel(rel_pre, (rsp + 8) as u64, Width::W64).unwrap();
    let sw_rflags = spec_read_mem_rel(rel_pre, (rsp + 16) as u64, Width::W64).unwrap();
    let sw_rsp = spec_read_mem_rel(rel_pre, (rsp + 24) as u64, Width::W64).unwrap();
    let sw_ss = spec_read_mem_rel(rel_pre, (rsp + 32) as u64, Width::W64).unwrap();
    lemma_read_mem_rel_sound(rel_pre, env, s, rsp, Width::W64, sw_rip);
    lemma_read_mem_rel_sound(rel_pre, env, s, (rsp + 8) as u64, Width::W64, sw_cs);
    lemma_read_mem_rel_sound(rel_pre, env, s, (rsp + 16) as u64, Width::W64, sw_rflags);
    lemma_read_mem_rel_sound(rel_pre, env, s, (rsp + 24) as u64, Width::W64, sw_rsp);
    lemma_read_mem_rel_sound(rel_pre, env, s, (rsp + 32) as u64, Width::W64, sw_ss);
    let new_rsp = spec_word_to_public(sw_rsp, Width::W64).unwrap();
    lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp), new_rsp);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
proof fn lemma_step_hlt_ext_refines(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre) == Some(rel_post),
        matches!(inst, X86Inst::Hlt),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_hlt_iret_spec);
    reveal(spec_step_inst_ext_ct);
    reveal(spec_step_hlt_ext_ct);
    reveal(spec_step_obs_ext_ct);
    reveal(spec_step_hlt_obs_ext_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    match rel_pre.if_flag {
        SecBit::Public(false) => {}
        SecBit::Public(true) => {
            if ext.irq_deliver {
                let h_rip = rel_pre.irq_handler_rip.unwrap();
                assert(s.irq_handler_rip == h_rip);
                lemma_read_reg_rel_sound(rel_pre, env, s, 4u8, Width::W64, true);
                let old_rsp = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64).unwrap();
                let aligned_rsp = old_rsp & !0xfu64;
                let frame_rsp = sub(aligned_rsp, 40u64);
                let rflags = spec_pack_rflags(s.flags, true);
                assert(s.mem_writable == rel_pre.mem_writable);
                assert(s.mem_sink == rel_pre.mem_sink);
                assert forall|k: int| 0 <= k < 8 implies #[trigger] rel_pre.mem_writable[(frame_rsp + k) as u64] by {};
                assert forall|k: int| 0 <= k < 8 implies !#[trigger] rel_pre.mem_sink[(frame_rsp + k) as u64] by {};
                assert forall|k: int| 0 <= k < 8 implies #[trigger] rel_pre.mem_writable[((frame_rsp + 8) as u64 + k) as u64] by {
                    assert(((frame_rsp + 8) as u64 + k) as u64 == (frame_rsp + (8 + k)) as u64);
                    assert(rel_pre.mem_writable[(frame_rsp + (8 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies !#[trigger] rel_pre.mem_sink[((frame_rsp + 8) as u64 + k) as u64] by {
                    assert(((frame_rsp + 8) as u64 + k) as u64 == (frame_rsp + (8 + k)) as u64);
                    assert(!rel_pre.mem_sink[(frame_rsp + (8 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies #[trigger] rel_pre.mem_writable[((frame_rsp + 16) as u64 + k) as u64] by {
                    assert(((frame_rsp + 16) as u64 + k) as u64 == (frame_rsp + (16 + k)) as u64);
                    assert(rel_pre.mem_writable[(frame_rsp + (16 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies !#[trigger] rel_pre.mem_sink[((frame_rsp + 16) as u64 + k) as u64] by {
                    assert(((frame_rsp + 16) as u64 + k) as u64 == (frame_rsp + (16 + k)) as u64);
                    assert(!rel_pre.mem_sink[(frame_rsp + (16 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies #[trigger] rel_pre.mem_writable[((frame_rsp + 24) as u64 + k) as u64] by {
                    assert(((frame_rsp + 24) as u64 + k) as u64 == (frame_rsp + (24 + k)) as u64);
                    assert(rel_pre.mem_writable[(frame_rsp + (24 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies !#[trigger] rel_pre.mem_sink[((frame_rsp + 24) as u64 + k) as u64] by {
                    assert(((frame_rsp + 24) as u64 + k) as u64 == (frame_rsp + (24 + k)) as u64);
                    assert(!rel_pre.mem_sink[(frame_rsp + (24 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies #[trigger] rel_pre.mem_writable[((frame_rsp + 32) as u64 + k) as u64] by {
                    assert(((frame_rsp + 32) as u64 + k) as u64 == (frame_rsp + (32 + k)) as u64);
                    assert(rel_pre.mem_writable[(frame_rsp + (32 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies !#[trigger] rel_pre.mem_sink[((frame_rsp + 32) as u64 + k) as u64] by {
                    assert(((frame_rsp + 32) as u64 + k) as u64 == (frame_rsp + (32 + k)) as u64);
                    assert(!rel_pre.mem_sink[(frame_rsp + (32 + k)) as u64]);
                };
                reveal(spec_write_mem_rel);
                let sw_ft = spec_word_from_public(fallthrough);
                let sw_cs = spec_word_from_public(KERNEL_CS_SEL);
                let sw_rf = spec_word_secret();
                let sw_sp = spec_word_from_public(old_rsp);
                let sw_ss = spec_word_from_public(KERNEL_SS_SEL);
                lemma_pack_extract_roundtrip(
                    spec_extract_byte(fallthrough, 0), spec_extract_byte(fallthrough, 1),
                    spec_extract_byte(fallthrough, 2), spec_extract_byte(fallthrough, 3),
                    spec_extract_byte(fallthrough, 4), spec_extract_byte(fallthrough, 5),
                    spec_extract_byte(fallthrough, 6), spec_extract_byte(fallthrough, 7),
                );
                lemma_pack_extract_roundtrip(
                    spec_extract_byte(KERNEL_CS_SEL, 0), spec_extract_byte(KERNEL_CS_SEL, 1),
                    spec_extract_byte(KERNEL_CS_SEL, 2), spec_extract_byte(KERNEL_CS_SEL, 3),
                    spec_extract_byte(KERNEL_CS_SEL, 4), spec_extract_byte(KERNEL_CS_SEL, 5),
                    spec_extract_byte(KERNEL_CS_SEL, 6), spec_extract_byte(KERNEL_CS_SEL, 7),
                );
                lemma_pack_extract_roundtrip(
                    spec_extract_byte(old_rsp, 0), spec_extract_byte(old_rsp, 1),
                    spec_extract_byte(old_rsp, 2), spec_extract_byte(old_rsp, 3),
                    spec_extract_byte(old_rsp, 4), spec_extract_byte(old_rsp, 5),
                    spec_extract_byte(old_rsp, 6), spec_extract_byte(old_rsp, 7),
                );
                lemma_pack_extract_roundtrip(
                    spec_extract_byte(KERNEL_SS_SEL, 0), spec_extract_byte(KERNEL_SS_SEL, 1),
                    spec_extract_byte(KERNEL_SS_SEL, 2), spec_extract_byte(KERNEL_SS_SEL, 3),
                    spec_extract_byte(KERNEL_SS_SEL, 4), spec_extract_byte(KERNEL_SS_SEL, 5),
                    spec_extract_byte(KERNEL_SS_SEL, 6), spec_extract_byte(KERNEL_SS_SEL, 7),
                );
                let m0 = spec_write_mem_rel(rel_pre, frame_rsp, Width::W64, sw_ft).unwrap();
                lemma_write_mem_rel_sound(rel_pre, env, s, frame_rsp, Width::W64, sw_ft, fallthrough, m0);
                let r0 = SpecRelState { mem: m0, ..rel_pre };
                let s0 = SpecConcreteState { mem: spec_write_mem_concrete(s, frame_rsp, Width::W64, fallthrough).unwrap(), ..s };

                let m1 = spec_write_mem_rel(r0, (frame_rsp + 8) as u64, Width::W64, sw_cs).unwrap();
                lemma_write_mem_rel_sound(r0, env, s0, (frame_rsp + 8) as u64, Width::W64, sw_cs, KERNEL_CS_SEL, m1);
                let r1 = SpecRelState { mem: m1, ..r0 };
                let s1 = SpecConcreteState { mem: spec_write_mem_concrete(s0, (frame_rsp + 8) as u64, Width::W64, KERNEL_CS_SEL).unwrap(), ..s0 };

                let m2 = spec_write_mem_rel(r1, (frame_rsp + 16) as u64, Width::W64, sw_rf).unwrap();
                lemma_write_mem_rel_sound(r1, env, s1, (frame_rsp + 16) as u64, Width::W64, sw_rf, rflags, m2);
                let r2 = SpecRelState { mem: m2, ..r1 };
                let s2 = SpecConcreteState { mem: spec_write_mem_concrete(s1, (frame_rsp + 16) as u64, Width::W64, rflags).unwrap(), ..s1 };

                let m3 = spec_write_mem_rel(r2, (frame_rsp + 24) as u64, Width::W64, sw_sp).unwrap();
                lemma_write_mem_rel_sound(r2, env, s2, (frame_rsp + 24) as u64, Width::W64, sw_sp, old_rsp, m3);
                let r3 = SpecRelState { mem: m3, ..r2 };
                let s3 = SpecConcreteState { mem: spec_write_mem_concrete(s2, (frame_rsp + 24) as u64, Width::W64, old_rsp).unwrap(), ..s2 };

                let m4 = spec_write_mem_rel(r3, (frame_rsp + 32) as u64, Width::W64, sw_ss).unwrap();
                lemma_write_mem_rel_sound(r3, env, s3, (frame_rsp + 32) as u64, Width::W64, sw_ss, KERNEL_SS_SEL, m4);
                lemma_pack_extract_roundtrip(
                    spec_extract_byte(frame_rsp, 0), spec_extract_byte(frame_rsp, 1),
                    spec_extract_byte(frame_rsp, 2), spec_extract_byte(frame_rsp, 3),
                    spec_extract_byte(frame_rsp, 4), spec_extract_byte(frame_rsp, 5),
                    spec_extract_byte(frame_rsp, 6), spec_extract_byte(frame_rsp, 7),
                );
                let sw_frsp = spec_word_from_public(frame_rsp);
                lemma_write_reg_rel_sound(rel_pre.regs, env, s.regs, 4u8, Width::W64, true, sw_frsp, frame_rsp);
                let s_out = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0;
                assert forall|i: int| 0 <= i < 128 implies sec_byte_matches(#[trigger] rel_post.regs[i], env, s_out.regs[i]) by {
                    assert(rel_post.regs[i] == spec_write_reg_rel(rel_pre.regs, 4u8, Width::W64, true, sw_frsp)[i]);
                };
                assert forall|a: u64| #[trigger] rel_post.mem_readable[a] implies (
                    (s_out.mem_dma[a] == rel_post.mem_dma[a])
                    && sec_byte_matches(rel_post.mem[a], env, s_out.mem[a])
                ) by {
                    assert(rel_pre.mem_readable[a]);
                    assert(r3.mem_readable[a]);
                };
            }
        }
        SecBit::Secret => {}
    }
}

// ============================================================================
// Main Non-Interference Theorems
// ============================================================================

#[verifier::spinoff_prover]
#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_step_simd_refines_vec_write(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    rel_pre: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).is_some(),
        crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).is_some(),
        matches!(si,
            crate::isa::simd::SimdInst::VmovdquStore { .. }
            | crate::isa::simd::SimdInst::VmovdqaStore { .. }
            | crate::isa::simd::SimdInst::Vextracti128 { dst_is_mem: true, .. }
        ),
    ensures
        ({
            let (s_post, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
            let rel_post_s = crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).unwrap();
            let raw_r = crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel_pre);
            let (ea, wlen) = raw_c.mem_write.unwrap();
            raw_c == raw_r
                && (wlen == 16u8 || wlen == 32u8)
                && (forall|k: int| 0 <= k < wlen as int ==> #[trigger] s.mem_sink[(ea + k) as u64] == rel_pre.mem_sink[(ea + k) as u64])
                && (forall|k: int| 0 <= k < wlen as int ==> sec_byte_matches(#[trigger] rel_post_s.mem[(ea + k) as u64], env, s_post.mem[(ea + k) as u64]))
                && ((wlen == 4u8 || wlen == 8u8) ==> forall|k: int| 0 <= k < wlen as int ==> (
                    #[trigger] rel_pre.mem_sink[(ea + k) as u64] ==> rel_post_s.mem[(ea + k) as u64] == SecByte::Public(s_post.mem[(ea + k) as u64])
                ))
        }),
{
    reveal(crate::isa::simd::eval_simd_inst_spec);
    reveal(crate::isa::simd::spec_step_simd_ct);
    reveal(crate::isa::simd::spec_step_simd_obs_ct);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    let ry = rel_pre.ymm.unwrap();
    let cy = s.ymm;
    assert(forall|i: int| 0 <= i < 512 ==> sec_byte_matches(#[trigger] ry[i], env, cy[i]));
    let (s_post, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
    let rel_post_s = crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).unwrap();
    let raw_r = crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel_pre);
    match si {
        crate::isa::simd::SimdInst::VmovdquStore { is_256, src, dst }
        | crate::isa::simd::SimdInst::VmovdqaStore { is_256, src, dst } => {
            let n: nat = if is_256 { 32 } else { 16 };
            let ea = spec_eval_addr_ct(rel_pre, dst, fallthrough).unwrap();
            lemma_eval_addr_ct_sound(rel_pre, env, s, dst, fallthrough, ea);
            assert(raw_c == raw_r);
            assert(raw_c.mem_write == Some((ea, n as u8)));
            assert(crate::isa::simd::spec_mem_bytes_writable(rel_pre.mem_writable, ea, n));
            assert(crate::isa::simd::spec_mem_bytes_writable(s.mem_writable, ea, n));
            assert(crate::isa::simd::spec_mem_bytes_no_sink(rel_pre.mem_sink, ea, n));
            assert(crate::isa::simd::spec_mem_bytes_no_sink(s.mem_sink, ea, n));
            assert forall|k: int| 0 <= k < n as int implies
                #[trigger] s.mem_sink[(ea + k) as u64] == rel_pre.mem_sink[(ea + k) as u64]
            by {
                assert(s.mem_sink == rel_pre.mem_sink);
                crate::isa::model::lemma_all_u64_set_contains((ea + k) as u64);
            };
            assert forall|k: int| 0 <= k < n as int implies
                sec_byte_matches(#[trigger] rel_post_s.mem[(ea + k) as u64], env, s_post.mem[(ea + k) as u64])
            by {
                let ak: u64 = (ea + k) as u64;
                crate::isa::model::lemma_all_u64_set_contains(ak);
                assert(ak as int == (ea as int) + k);
                assert((ea as int) <= (ak as int) && (ak as int) < (ea as int) + (n as int));
                assert((ak as int) - (ea as int) == k);
                assert(rel_post_s.mem[ak] == ry[(src as int) * 32 + k]);
                assert(s_post.mem[ak] == cy[(src as int) * 32 + k]);
                assert(sec_byte_matches(ry[(src as int) * 32 + k], env, cy[(src as int) * 32 + k]));
            };
        }
        crate::isa::simd::SimdInst::Vextracti128 { dst_mem, src, imm, .. } => {
            let off: int = if (imm & 1u8) != 0u8 { 16 } else { 0 };
            let ea = spec_eval_addr_ct(rel_pre, dst_mem, fallthrough).unwrap();
            lemma_eval_addr_ct_sound(rel_pre, env, s, dst_mem, fallthrough, ea);
            assert(raw_c == raw_r);
            assert(raw_c.mem_write == Some((ea, 16u8)));
            assert(crate::isa::simd::spec_mem_bytes_writable(rel_pre.mem_writable, ea, 16));
            assert(crate::isa::simd::spec_mem_bytes_writable(s.mem_writable, ea, 16));
            assert(crate::isa::simd::spec_mem_bytes_no_sink(rel_pre.mem_sink, ea, 16));
            assert(crate::isa::simd::spec_mem_bytes_no_sink(s.mem_sink, ea, 16));
            assert forall|k: int| 0 <= k < 16 implies
                #[trigger] s.mem_sink[(ea + k) as u64] == rel_pre.mem_sink[(ea + k) as u64]
            by {
                assert(s.mem_sink == rel_pre.mem_sink);
                crate::isa::model::lemma_all_u64_set_contains((ea + k) as u64);
            };
            assert forall|k: int| 0 <= k < 16 implies
                sec_byte_matches(#[trigger] rel_post_s.mem[(ea + k) as u64], env, s_post.mem[(ea + k) as u64])
            by {
                let ak: u64 = (ea + k) as u64;
                crate::isa::model::lemma_all_u64_set_contains(ak);
                assert(ak as int == (ea as int) + k);
                assert((ea as int) <= (ak as int) && (ak as int) < (ea as int) + 16);
                assert((ak as int) - (ea as int) == k);
                assert(rel_post_s.mem[ak] == ry[(src as int) * 32 + off + k]);
                assert(s_post.mem[ak] == cy[(src as int) * 32 + off + k]);
                assert(sec_byte_matches(ry[(src as int) * 32 + off + k], env, cy[(src as int) * 32 + off + k]));
            };
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_step_simd_refines_vmovd_write(
    dst: RegOrMem,
    src: u8,
    inst_len: u64,
    rel_pre: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        matches!(dst, RegOrMem::Mem(_)),
        crate::isa::simd::spec_step_simd_ct(crate::isa::simd::SimdInst::VmovdFromXmm { dst, src }, inst_len, rel_pre).is_some(),
        crate::isa::simd::eval_simd_inst_spec(crate::isa::simd::SimdInst::VmovdFromXmm { dst, src }, inst_len, s).is_some(),
    ensures
        ({
            let si = crate::isa::simd::SimdInst::VmovdFromXmm { dst, src };
            let (s_post, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
            let rel_post_s = crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).unwrap();
            let raw_r = crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel_pre);
            let (ea, wlen) = raw_c.mem_write.unwrap();
            raw_c == raw_r
                && wlen == 4u8
                && (ea as int) + 4 <= (u64::MAX as int) + 1
                && (forall|k: int| 0 <= k < 4 ==> #[trigger] s.mem_sink[(ea + k) as u64] == rel_pre.mem_sink[(ea + k) as u64])
                && (forall|k: int| 0 <= k < 4 ==> sec_byte_matches(#[trigger] rel_post_s.mem[(ea + k) as u64], env, s_post.mem[(ea + k) as u64]))
                && (forall|k: int| 0 <= k < 4 && #[trigger] rel_pre.mem_sink[(ea + k) as u64] ==> (
                    rel_post_s.mem[(ea + k) as u64] == SecByte::Public(s_post.mem[(ea + k) as u64])
                ))
        }),
{
    let si = crate::isa::simd::SimdInst::VmovdFromXmm { dst, src };
    reveal(crate::isa::simd::eval_simd_inst_spec);
    reveal(crate::isa::simd::spec_step_simd_ct);
    reveal(crate::isa::simd::spec_step_simd_obs_ct);
    reveal(spec_write_mem_concrete);
    reveal(spec_write_mem_rel);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    let addr = match dst { RegOrMem::Mem(a) => a, _ => arbitrary() };
    let ea = spec_eval_addr_ct(rel_pre, addr, fallthrough).unwrap();
    lemma_eval_addr_ct_sound(rel_pre, env, s, addr, fallthrough, ea);
    let (s_post, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
    let rel_post_s = crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).unwrap();
    assert(raw_c == crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel_pre));
    assert(raw_c.mem_write == Some((ea, 4u8)));
    assert(spec_mem_range_ok(rel_pre.mem_writable, ea, Width::W32));
    assert(forall|k: int| 0 <= k < 4 ==> #[trigger] s.mem_sink[(ea + k) as u64] == rel_pre.mem_sink[(ea + k) as u64]);
    let ry = rel_pre.ymm.unwrap();
    let cy = s.ymm;
    assert(forall|i: int| 0 <= i < 512 ==> sec_byte_matches(#[trigger] ry[i], env, cy[i]));
    let y = crate::isa::simd::spec_read_ymm_rel(ry, src);
    let cy_s = crate::isa::simd::spec_read_ymm_concrete(cy, src);
    let cv = spec_pack_u64(cy_s[0], cy_s[1], cy_s[2], cy_s[3], 0u8, 0u8, 0u8, 0u8);
    lemma_pack_extract_roundtrip(cy_s[0], cy_s[1], cy_s[2], cy_s[3], 0u8, 0u8, 0u8, 0u8);
    let sw = SecWord { bytes: [y[0], y[1], y[2], y[3], SecByte::Public(0u8), SecByte::Public(0u8), SecByte::Public(0u8), SecByte::Public(0u8)] };
    assert(spec_sink_bytes_public(rel_pre.mem_sink, ea, Width::W32, sw));
    assert forall|k: int| 0 <= k < 4 implies
        sec_byte_matches(#[trigger] rel_post_s.mem[(ea + k) as u64], env, s_post.mem[(ea + k) as u64])
    by {
        assert(k == 0 || k == 1 || k == 2 || k == 3);
        assert(rel_post_s.mem[(ea + k) as u64] == y[k]);
        assert(s_post.mem[(ea + k) as u64] == spec_extract_byte(cv, k));
        assert(spec_extract_byte(cv, k) == cy_s[k]);
        assert(y[k] == ry[(src as int) * 32 + k]);
        assert(cy_s[k] == cy[(src as int) * 32 + k]);
    };
    assert forall|k: int| 0 <= k < 4 && #[trigger] rel_pre.mem_sink[(ea + k) as u64] implies
        rel_post_s.mem[(ea + k) as u64] == SecByte::Public(s_post.mem[(ea + k) as u64])
    by {
        assert(k == 0 || k == 1 || k == 2 || k == 3);
        assert(rel_post_s.mem[(ea + k) as u64] == y[k]);
        assert(s_post.mem[(ea + k) as u64] == cy_s[k]);
        assert(sw.bytes[k] == y[k]);
        assert(y[k] == ry[(src as int) * 32 + k]);
        assert(cy_s[k] == cy[(src as int) * 32 + k]);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
proof fn lemma_step_simd_refines_vmovq_write(
    dst: RegOrMem,
    src: u8,
    inst_len: u64,
    rel_pre: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        matches!(dst, RegOrMem::Mem(_)),
        crate::isa::simd::spec_step_simd_ct(crate::isa::simd::SimdInst::VmovqFromXmm { dst, src }, inst_len, rel_pre).is_some(),
        crate::isa::simd::eval_simd_inst_spec(crate::isa::simd::SimdInst::VmovqFromXmm { dst, src }, inst_len, s).is_some(),
    ensures
        ({
            let si = crate::isa::simd::SimdInst::VmovqFromXmm { dst, src };
            let (s_post, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
            let rel_post_s = crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).unwrap();
            let raw_r = crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel_pre);
            let (ea, wlen) = raw_c.mem_write.unwrap();
            raw_c == raw_r
                && wlen == 8u8
                && (ea as int) + 8 <= (u64::MAX as int) + 1
                && (forall|k: int| 0 <= k < 8 ==> #[trigger] s.mem_sink[(ea + k) as u64] == rel_pre.mem_sink[(ea + k) as u64])
                && (forall|k: int| 0 <= k < 8 ==> sec_byte_matches(#[trigger] rel_post_s.mem[(ea + k) as u64], env, s_post.mem[(ea + k) as u64]))
                && (forall|k: int| 0 <= k < 8 && #[trigger] rel_pre.mem_sink[(ea + k) as u64] ==> (
                    rel_post_s.mem[(ea + k) as u64] == SecByte::Public(s_post.mem[(ea + k) as u64])
                ))
        }),
{
    let si = crate::isa::simd::SimdInst::VmovqFromXmm { dst, src };
    reveal(crate::isa::simd::eval_simd_inst_spec);
    reveal(crate::isa::simd::spec_step_simd_ct);
    reveal(crate::isa::simd::spec_step_simd_obs_ct);
    reveal(spec_write_mem_concrete);
    reveal(spec_write_mem_rel);
    let fallthrough = rel_pre.rip.wrapping_add(inst_len);
    let addr = match dst { RegOrMem::Mem(a) => a, _ => arbitrary() };
    let ea = spec_eval_addr_ct(rel_pre, addr, fallthrough).unwrap();
    lemma_eval_addr_ct_sound(rel_pre, env, s, addr, fallthrough, ea);
    let (s_post, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
    let rel_post_s = crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).unwrap();
    assert(raw_c == crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel_pre));
    assert(raw_c.mem_write == Some((ea, 8u8)));
    assert(spec_mem_range_ok(rel_pre.mem_writable, ea, Width::W64));
    assert(forall|k: int| 0 <= k < 8 ==> #[trigger] s.mem_sink[(ea + k) as u64] == rel_pre.mem_sink[(ea + k) as u64]);
    let ry = rel_pre.ymm.unwrap();
    let cy = s.ymm;
    assert(forall|i: int| 0 <= i < 512 ==> sec_byte_matches(#[trigger] ry[i], env, cy[i]));
    let y = crate::isa::simd::spec_read_ymm_rel(ry, src);
    let cy_s = crate::isa::simd::spec_read_ymm_concrete(cy, src);
    let cv = crate::isa::simd::spec_get_u64_le(cy_s, 0);
    lemma_pack_extract_roundtrip(cy_s[0], cy_s[1], cy_s[2], cy_s[3], cy_s[4], cy_s[5], cy_s[6], cy_s[7]);
    let sw = SecWord { bytes: [y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7]] };
    assert(spec_sink_bytes_public(rel_pre.mem_sink, ea, Width::W64, sw));
    assert forall|k: int| 0 <= k < 8 implies
        sec_byte_matches(#[trigger] rel_post_s.mem[(ea + k) as u64], env, s_post.mem[(ea + k) as u64])
    by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7);
        assert(rel_post_s.mem[(ea + k) as u64] == y[k]);
        assert(s_post.mem[(ea + k) as u64] == spec_extract_byte(cv, k));
        assert(spec_extract_byte(cv, k) == cy_s[k]);
        assert(y[k] == ry[(src as int) * 32 + k]);
        assert(cy_s[k] == cy[(src as int) * 32 + k]);
    };
    assert forall|k: int| 0 <= k < 8 && #[trigger] rel_pre.mem_sink[(ea + k) as u64] implies
        rel_post_s.mem[(ea + k) as u64] == SecByte::Public(s_post.mem[(ea + k) as u64])
    by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7);
        assert(rel_post_s.mem[(ea + k) as u64] == y[k]);
        assert(s_post.mem[(ea + k) as u64] == cy_s[k]);
        assert(sw.bytes[k] == y[k]);
        assert(y[k] == ry[(src as int) * 32 + k]);
        assert(cy_s[k] == cy[(src as int) * 32 + k]);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
proof fn lemma_step_simd_refines_write(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    rel_pre: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).is_some(),
        crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).is_some(),
        crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap().1.mem_write.is_some(),
    ensures
        ({
            let (s_post, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
            let rel_post_s = crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).unwrap();
            let raw_r = crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel_pre);
            let (ea, wlen) = raw_c.mem_write.unwrap();
            raw_c == raw_r
                && (wlen == 4u8 || wlen == 8u8 || wlen == 16u8 || wlen == 32u8)
                && (ea as int) + (wlen as int) <= (u64::MAX as int) + 1
                && (forall|k: int| 0 <= k < wlen as int ==> #[trigger] s.mem_sink[(ea + k) as u64] == rel_pre.mem_sink[(ea + k) as u64])
                && (forall|k: int| 0 <= k < wlen as int ==> sec_byte_matches(#[trigger] rel_post_s.mem[(ea + k) as u64], env, s_post.mem[(ea + k) as u64]))
                && ((wlen == 4u8 || wlen == 8u8) ==> forall|k: int| 0 <= k < wlen as int && #[trigger] rel_pre.mem_sink[(ea + k) as u64] ==> (
                    rel_post_s.mem[(ea + k) as u64] == SecByte::Public(s_post.mem[(ea + k) as u64])
                ))
        }),
{
    match si {
        crate::isa::simd::SimdInst::VmovdquStore { .. }
        | crate::isa::simd::SimdInst::VmovdqaStore { .. }
        | crate::isa::simd::SimdInst::Vextracti128 { dst_is_mem: true, .. } => {
            lemma_step_simd_refines_vec_write(si, inst_len, rel_pre, env, s);
            reveal(crate::isa::simd::eval_simd_inst_spec);
            let (_, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
            let (ea, wlen) = raw_c.mem_write.unwrap();
            assert((ea as int) + (wlen as int) <= (u64::MAX as int) + 1);
        }
        crate::isa::simd::SimdInst::VmovdFromXmm { dst, src } if matches!(dst, RegOrMem::Mem(_)) => {
            lemma_step_simd_refines_vmovd_write(dst, src, inst_len, rel_pre, env, s);
        }
        crate::isa::simd::SimdInst::VmovqFromXmm { dst, src } if matches!(dst, RegOrMem::Mem(_)) => {
            lemma_step_simd_refines_vmovq_write(dst, src, inst_len, rel_pre, env, s);
        }
        _ => {
            reveal(crate::isa::simd::eval_simd_inst_spec);
            assert(false);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
proof fn lemma_step_simd_refines(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(X86Inst::Simd(si), inst_len, rel_pre) == Some(rel_post),
    ensures
        eval_inst_spec(X86Inst::Simd(si), inst_len, s).is_some(),
        eval_inst_spec(X86Inst::Simd(si), inst_len, s).unwrap().1 == spec_step_obs_ct(X86Inst::Simd(si), inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(X86Inst::Simd(si), inst_len, s).unwrap().0),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    crate::isa::simd::lemma_simd_step_ct_noninterference(si, inst_len, rel_pre, env, s);
    let (s_post, raw_c) = crate::isa::simd::eval_simd_inst_spec(si, inst_len, s).unwrap();
    let raw_r = crate::isa::simd::spec_step_simd_obs_ct(si, inst_len, rel_pre);
    assert(raw_c == raw_r);
    match raw_c.mem_write {
        None => {}
        Some((ea, wlen)) => {
            lemma_step_simd_refines_write(si, inst_len, rel_pre, env, s);
            let rel_post_s = crate::isa::simd::spec_step_simd_ct(si, inst_len, rel_pre).unwrap();
            assert(spec_attach_sink_obs_concrete(s.mem_sink, s_post.mem, raw_c)
                == spec_attach_sink_obs_rel(rel_pre.mem_sink, rel_post_s.mem, raw_r)) by {
                reveal(spec_sink_write_obs);
                reveal(spec_sink_write_obs_rel);
                if wlen == 4u8 {
                    let w = Width::W32;
                    assert(spec_width_from_u8_obs(4u8) == Some(Width::W32));
                    let vc = spec_post_mem_word_concrete(s_post.mem, ea, w);
                    let vr = spec_post_mem_word_rel(rel_post_s.mem, ea, w);
                    crate::isa::model::lemma_all_u64_set_contains(ea);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 1) as u64);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 2) as u64);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 3) as u64);
                    lemma_pack_extract_roundtrip(
                        s_post.mem[ea],
                        s_post.mem[(ea + 1) as u64],
                        s_post.mem[(ea + 2) as u64],
                        s_post.mem[(ea + 3) as u64],
                        0u8, 0u8, 0u8, 0u8,
                    );
                    assert(s.mem_sink[(ea + 0) as u64] == rel_pre.mem_sink[(ea + 0) as u64]);
                    assert(s.mem_sink[(ea + 1) as u64] == rel_pre.mem_sink[(ea + 1) as u64]);
                    assert(s.mem_sink[(ea + 2) as u64] == rel_pre.mem_sink[(ea + 2) as u64]);
                    assert(s.mem_sink[(ea + 3) as u64] == rel_pre.mem_sink[(ea + 3) as u64]);
                    assert(s.mem_sink[ea] == rel_pre.mem_sink[ea]);
                    if rel_pre.mem_sink[ea] { assert(vr.bytes[0] == SecByte::Public(s_post.mem[ea])); }
                    if rel_pre.mem_sink[(ea + 1) as u64] { assert(vr.bytes[1] == SecByte::Public(s_post.mem[(ea + 1) as u64])); }
                    if rel_pre.mem_sink[(ea + 2) as u64] { assert(vr.bytes[2] == SecByte::Public(s_post.mem[(ea + 2) as u64])); }
                    if rel_pre.mem_sink[(ea + 3) as u64] { assert(vr.bytes[3] == SecByte::Public(s_post.mem[(ea + 3) as u64])); }
                    assert(spec_sink_write_obs(s.mem_sink, ea, w, vc) == spec_sink_write_obs_rel(rel_pre.mem_sink, ea, w, vr));
                } else if wlen == 8u8 {
                    let w = Width::W64;
                    assert(spec_width_from_u8_obs(8u8) == Some(Width::W64));
                    let vc = spec_post_mem_word_concrete(s_post.mem, ea, w);
                    let vr = spec_post_mem_word_rel(rel_post_s.mem, ea, w);
                    crate::isa::model::lemma_all_u64_set_contains(ea);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 1) as u64);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 2) as u64);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 3) as u64);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 4) as u64);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 5) as u64);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 6) as u64);
                    crate::isa::model::lemma_all_u64_set_contains((ea + 7) as u64);
                    lemma_pack_extract_roundtrip(
                        s_post.mem[ea],
                        s_post.mem[(ea + 1) as u64],
                        s_post.mem[(ea + 2) as u64],
                        s_post.mem[(ea + 3) as u64],
                        s_post.mem[(ea + 4) as u64],
                        s_post.mem[(ea + 5) as u64],
                        s_post.mem[(ea + 6) as u64],
                        s_post.mem[(ea + 7) as u64],
                    );
                    assert(s.mem_sink[(ea + 0) as u64] == rel_pre.mem_sink[(ea + 0) as u64]);
                    assert(s.mem_sink[(ea + 1) as u64] == rel_pre.mem_sink[(ea + 1) as u64]);
                    assert(s.mem_sink[(ea + 2) as u64] == rel_pre.mem_sink[(ea + 2) as u64]);
                    assert(s.mem_sink[(ea + 3) as u64] == rel_pre.mem_sink[(ea + 3) as u64]);
                    assert(s.mem_sink[(ea + 4) as u64] == rel_pre.mem_sink[(ea + 4) as u64]);
                    assert(s.mem_sink[(ea + 5) as u64] == rel_pre.mem_sink[(ea + 5) as u64]);
                    assert(s.mem_sink[(ea + 6) as u64] == rel_pre.mem_sink[(ea + 6) as u64]);
                    assert(s.mem_sink[(ea + 7) as u64] == rel_pre.mem_sink[(ea + 7) as u64]);
                    assert(s.mem_sink[ea] == rel_pre.mem_sink[ea]);
                    if rel_pre.mem_sink[ea] { assert(vr.bytes[0] == SecByte::Public(s_post.mem[ea])); }
                    if rel_pre.mem_sink[(ea + 1) as u64] { assert(vr.bytes[1] == SecByte::Public(s_post.mem[(ea + 1) as u64])); }
                    if rel_pre.mem_sink[(ea + 2) as u64] { assert(vr.bytes[2] == SecByte::Public(s_post.mem[(ea + 2) as u64])); }
                    if rel_pre.mem_sink[(ea + 3) as u64] { assert(vr.bytes[3] == SecByte::Public(s_post.mem[(ea + 3) as u64])); }
                    if rel_pre.mem_sink[(ea + 4) as u64] { assert(vr.bytes[4] == SecByte::Public(s_post.mem[(ea + 4) as u64])); }
                    if rel_pre.mem_sink[(ea + 5) as u64] { assert(vr.bytes[5] == SecByte::Public(s_post.mem[(ea + 5) as u64])); }
                    if rel_pre.mem_sink[(ea + 6) as u64] { assert(vr.bytes[6] == SecByte::Public(s_post.mem[(ea + 6) as u64])); }
                    if rel_pre.mem_sink[(ea + 7) as u64] { assert(vr.bytes[7] == SecByte::Public(s_post.mem[(ea + 7) as u64])); }
                    assert(spec_sink_write_obs(s.mem_sink, ea, w, vc) == spec_sink_write_obs_rel(rel_pre.mem_sink, ea, w, vr));
                } else {
                    assert(spec_width_from_u8_obs(wlen) == None);
                }
            };
        }
    }
}

/// Single-Step Concrete Refinement Theorem:
/// Any concrete `x86_64` state `s` matching `rel_pre` steps deterministically to
/// `Some((s_next, spec_step_obs_ct(inst, inst_len, rel_pre)))` and preserves `rel_matches`.
#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
pub proof fn lemma_step_single_refinement(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
    ensures
        eval_inst_spec(inst, inst_len, s).is_some(),
        eval_inst_spec(inst, inst_len, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_spec(inst, inst_len, s).unwrap().0),
{
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            lemma_step_mov_basic_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            lemma_step_sext_lea_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::AluBin { .. } => {
            lemma_step_alu_bin_refines(inst, inst_len, spec_default_ext_input(), rel_pre, rel_post, env, s);
        }
        X86Inst::AluUnary { .. } => {
            lemma_step_alu_unary_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::Shift { .. } => {
            lemma_step_shift_refines(inst, inst_len, spec_default_ext_input(), rel_pre, rel_post, env, s);
        }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            lemma_step_dshift_bt_refines(inst, inst_len, spec_default_ext_input(), rel_pre, rel_post, env, s);
        }
        X86Inst::Mul { .. } => {
            lemma_step_mul_refines(inst, inst_len, spec_default_ext_input(), rel_pre, rel_post, env, s);
        }
        X86Inst::Div { .. } => {
            lemma_step_div_refines(inst, inst_len, spec_default_ext_input(), rel_pre, rel_post, env, s);
        }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => {
            lemma_step_bmi2_adx_refines(inst, inst_len, rel_pre, rel_post, env, s);
            reveal(eval_inst_ext_spec);
            reveal(eval_inst_raw_spec);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(crate::isa::semantics::spec_step_bmi2_adx_obs_ct);
            assert(spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write.is_none());
            assert(eval_inst_raw_spec(inst, inst_len, s).unwrap().1.mem_write.is_none());
        }
        X86Inst::Simd(si) => {
            lemma_step_simd_refines(si, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            lemma_step_misc_cond_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            lemma_step_stack_branch_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => {
            lemma_step_rep_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::PortOut { .. } => {
            lemma_step_port_out_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::Xchg { .. } => {
            lemma_step_xchg_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::Xadd { .. } => {
            lemma_step_xadd_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::Cmpxchg { .. } => {
            lemma_step_cmpxchg_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::Iretq => {
            lemma_step_iret_refines(inst, inst_len, rel_pre, rel_post, env, s);
        }
        X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }
        | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2 => {
            reveal(spec_step_inst_ct);
        }
    }
}

pub proof fn lemma_step_ext_single_refinement(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ct(inst, inst_len, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    match inst {
        X86Inst::AluBin { .. } => {
            lemma_step_alu_bin_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        X86Inst::Shift { .. } => {
            lemma_step_shift_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            lemma_step_dshift_bt_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        X86Inst::Mul { .. } => {
            lemma_step_mul_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        X86Inst::Div { .. } => {
            lemma_step_div_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        _ => {
            reveal(eval_inst_ext_spec);
            if let X86Inst::PortOut { .. } = inst {
                reveal(eval_inst_raw_spec);
                reveal(eval_port_io_spec);
            }
            if let X86Inst::Iretq = inst {
                reveal(eval_inst_raw_spec);
                reveal(eval_hlt_iret_spec);
            }
            if matches!(
                inst,
                X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }
                | X86Inst::Cpuid | X86Inst::Rdtsc | X86Inst::Hlt | X86Inst::Ud2
            ) {
                reveal(spec_step_inst_ct);
            }
            lemma_step_single_refinement(inst, inst_len, rel_pre, rel_post, env, s);
        }
    }
}

pub proof fn lemma_step_ext_ct_single_refinement(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env, s),
        spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre) == Some(rel_post),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().1 == spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre),
        rel_matches(rel_post, env, eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0),
{
    reveal(spec_step_inst_ext_ct);
    reveal(spec_step_obs_ext_ct);
    reveal(spec_step_obs_ct);
    match inst {
        X86Inst::PortIn { .. } => {
            lemma_step_port_in_ext_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => {
            lemma_step_hw_rng_ext_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        X86Inst::Cpuid | X86Inst::Rdtsc => {
            lemma_step_cpuid_rdtsc_ext_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        X86Inst::Hlt => {
            lemma_step_hlt_ext_refines(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
        _ => {
            lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre, rel_post, env, s);
        }
    }
}

/// **Single-Step `x86_64` Constant-Time Non-Interference Theorem:**
///
/// If `spec_step_inst_ct` accepts `(inst, inst_len)` from abstract state `rel_pre`,
/// then for **any** two concrete `x86_64` machine states `s1, s2` agreeing on public
/// inputs (`rel_matches(rel_pre, env1, s1)` and `rel_matches(rel_pre, env2, s2)`):
/// 1. Both concrete executions succeed without faulting,
/// 2. Both emit **bit-for-bit identical side-channel leakage observations (`obs1 == obs2`)**
///    (identical PC, next PC, memory read/write addresses, shift counts, rep counts, and div operands),
/// 3. Both transition to the exact same next `RIP`, and
/// 4. Both post-states satisfy `rel_matches(rel_post, ...)`.
pub proof fn lemma_step_ct_noninterference(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    rel_post: SpecRelState,
    env1: Seq<u8>,
    env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        rel_matches(rel_pre, env1, s1),
        rel_matches(rel_pre, env2, s2),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_post),
    ensures
        eval_inst_spec(inst, inst_len, s1).is_some(),
        eval_inst_spec(inst, inst_len, s2).is_some(),
        ({
            let (s1_next, obs1) = eval_inst_spec(inst, inst_len, s1).unwrap();
            let (s2_next, obs2) = eval_inst_spec(inst, inst_len, s2).unwrap();
            obs1 == obs2
                && s1_next.rip == s2_next.rip
                && s1_next.rip == rel_post.rip
                && rel_matches(rel_post, env1, s1_next)
                && rel_matches(rel_post, env2, s2_next)
        }),
{
    lemma_step_single_refinement(inst, inst_len, rel_pre, rel_post, env1, s1);
    lemma_step_single_refinement(inst, inst_len, rel_pre, rel_post, env2, s2);
}

// ============================================================================
// Permission-Isolated Sandbox Monotonicity & Memory Framing Lemmas
// ============================================================================

/// `s_sub` has the exact same architectural registers, flags, `RIP`, and memory bytes
/// as `s_sup`, while its readable/writable permission maps are subsets of `s_sup`'s.
pub open spec fn spec_perm_substate(s_sub: SpecConcreteState, s_sup: SpecConcreteState) -> bool {
    s_sub.regs == s_sup.regs
        && s_sub.ymm == s_sup.ymm
        && s_sub.flags == s_sup.flags
        && s_sub.if_flag == s_sup.if_flag
        && s_sub.rip == s_sup.rip
        && s_sub.irq_handler_rip == s_sup.irq_handler_rip
        && s_sub.mem == s_sup.mem
        && s_sub.mem_dma == s_sup.mem_dma
        && s_sub.rng_tape == s_sup.rng_tape
        && s_sub.rng_pos == s_sup.rng_pos
        && (forall|a: u64| #[trigger] s_sub.mem_readable[a] ==> s_sup.mem_readable[a])
        && (forall|a: u64| #[trigger] s_sub.mem_writable[a] ==> s_sup.mem_writable[a])
        && (forall|a: u64| #[trigger] s_sub.mem_writable[a] ==> (s_sub.mem_sink[a] == s_sup.mem_sink[a]))
}

proof fn lemma_read_mem_perm_mono(
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
    addr: u64,
    w: Width,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        spec_read_mem_concrete(s_sub, addr, w).is_some(),
    ensures
        spec_read_mem_concrete(s_sup, addr, w) == spec_read_mem_concrete(s_sub, addr, w),
{
    reveal(spec_read_mem_concrete);
    assert forall|k: int| 0 <= k < w.spec_bytes() implies #[trigger] s_sup.mem_readable[(addr + k) as u64] by {
        assert(s_sub.mem_readable[(addr + k) as u64]);
    };
}

proof fn lemma_write_mem_perm_frame(
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
    addr: u64,
    w: Width,
    val: u64,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        spec_write_mem_concrete(s_sub, addr, w, val).is_some(),
    ensures
        spec_write_mem_concrete(s_sup, addr, w, val) == spec_write_mem_concrete(s_sub, addr, w, val),
        forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==>
            spec_write_mem_concrete(s_sub, addr, w, val).unwrap()[a] == s_sub.mem[a],
        forall|raw_obs: SpecObs|
            raw_obs.mem_write == Some((addr, spec_width_u8(w)))
            ==> #[trigger] spec_attach_sink_obs_concrete(
                s_sup.mem_sink,
                spec_write_mem_concrete(s_sub, addr, w, val).unwrap(),
                raw_obs,
            ) == spec_attach_sink_obs_concrete(
                s_sub.mem_sink,
                spec_write_mem_concrete(s_sub, addr, w, val).unwrap(),
                raw_obs,
            ),
{
    reveal(spec_write_mem_concrete);
    reveal(spec_sink_write_obs);
    assert forall|k: int| 0 <= k < w.spec_bytes() implies #[trigger] s_sup.mem_writable[(addr + k) as u64] by {
        assert(s_sub.mem_writable[(addr + k) as u64]);
    };
    assert(s_sub.mem_writable[(addr + 0) as u64]);
    assert((addr + 0) as u64 == addr);
    if w.spec_bytes() >= 2 {
        assert(s_sub.mem_writable[(addr + 1) as u64]);
    }
    if w.spec_bytes() >= 4 {
        assert(s_sub.mem_writable[(addr + 2) as u64]);
        assert(s_sub.mem_writable[(addr + 3) as u64]);
    }
    if w.spec_bytes() >= 8 {
        assert(s_sub.mem_writable[(addr + 4) as u64]);
        assert(s_sub.mem_writable[(addr + 5) as u64]);
        assert(s_sub.mem_writable[(addr + 6) as u64]);
        assert(s_sub.mem_writable[(addr + 7) as u64]);
    }
    assert(spec_width_from_u8_obs(spec_width_u8(w)) == Some(w));
    let m = spec_write_mem_concrete(s_sub, addr, w, val).unwrap();
    assert forall|a: u64| !#[trigger] s_sub.mem_writable[a] implies m[a] == s_sub.mem[a] by {};
}

proof fn lemma_read_loc_perm_mono(
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        spec_read_loc_concrete(s_sub, loc, w, has_rex).is_some(),
    ensures
        spec_read_loc_concrete(s_sup, loc, w, has_rex) == spec_read_loc_concrete(s_sub, loc, w, has_rex),
{
    if let DstLoc::MemLoc(ea) = loc {
        lemma_read_mem_perm_mono(s_sub, s_sup, ea, w);
    }
}

proof fn lemma_read_operand_perm_mono(
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
    op: Operand,
    w: Width,
    has_rex: bool,
    fallthrough: u64,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        spec_read_operand_concrete(s_sub, op, w, has_rex, fallthrough).is_some(),
    ensures
        spec_read_operand_concrete(s_sup, op, w, has_rex, fallthrough)
            == spec_read_operand_concrete(s_sub, op, w, has_rex, fallthrough),
{
    if let Operand::Mem(addr) = op {
        let ea = spec_eval_addr_concrete(s_sub, addr, fallthrough).unwrap();
        lemma_read_mem_perm_mono(s_sub, s_sup, ea, w);
    }
}

proof fn lemma_write_loc_perm_frame(
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
    loc: DstLoc,
    w: Width,
    has_rex: bool,
    val: u64,
    flags: ArchFlags,
    next_rip: u64,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        spec_write_loc_concrete(s_sub, loc, w, has_rex, val, flags, next_rip).is_some(),
    ensures
        ({
            let s_sub_next = spec_write_loc_concrete(s_sub, loc, w, has_rex, val, flags, next_rip).unwrap();
            spec_write_loc_concrete(s_sup, loc, w, has_rex, val, flags, next_rip) == Some(SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            })
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
                && (forall|raw_obs: SpecObs|
                    raw_obs.mem_write == (match loc { DstLoc::RegLoc(_) => None, DstLoc::MemLoc(ea) => Some((ea, spec_width_u8(w))) })
                    ==> #[trigger] spec_attach_sink_obs_concrete(s_sup.mem_sink, s_sub_next.mem, raw_obs)
                        == spec_attach_sink_obs_concrete(s_sub.mem_sink, s_sub_next.mem, raw_obs))
        }),
{
    reveal(spec_write_loc_concrete);
    if let DstLoc::MemLoc(ea) = loc {
        lemma_write_mem_perm_frame(s_sub, s_sup, ea, w, val);
    }
}

#[verifier::rlimit(30)]
proof fn lemma_eval_perm_frame_mov_basic(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(
            inst,
            X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. }
        ),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_mov_basic_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mov { width, has_rex, dst, src_op } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, dst, width, fallthrough).unwrap();
            lemma_read_operand_perm_mono(s_sub, s_sup, src_op, width, has_rex, fallthrough);
            let (val, _) = spec_read_operand_concrete(s_sub, src_op, width, has_rex, fallthrough).unwrap();
            lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, has_rex, val, s_sub.flags, fallthrough);
        }
        X86Inst::Movzx { src_width, src_has_rex, src, .. } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, src, src_width, fallthrough).unwrap();
            lemma_read_loc_perm_mono(s_sub, s_sup, loc, src_width, src_has_rex);
        }
        _ => {}
    }
}

proof fn lemma_eval_perm_frame_sext_lea(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(
            inst,
            X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. }
        ),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_sext_lea_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    if let X86Inst::Movsx { src_width, src_has_rex, src, .. } = inst {
        let (loc, _) = spec_resolve_rm_concrete(s_sub, src, src_width, fallthrough).unwrap();
        lemma_read_loc_perm_mono(s_sub, s_sup, loc, src_width, src_has_rex);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_eval_perm_frame_alu_bin_ext(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_ext_spec(inst, inst_len, ext, s_sub).is_some(),
        matches!(inst, X86Inst::AluBin { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_ext_spec(inst, inst_len, ext, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_alu_bin_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    if let X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } = inst {
        let (loc, _) = spec_resolve_rm_concrete(s_sub, dst, width, fallthrough).unwrap();
        lemma_read_operand_perm_mono(s_sub, s_sup, src_op, width, has_rex, fallthrough);
        lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, has_rex);
        let (vb, _) = spec_read_operand_concrete(s_sub, src_op, width, has_rex, fallthrough).unwrap();
        let va = spec_read_loc_concrete(s_sub, loc, width, has_rex).unwrap();
        let (res, f_raw) = spec_compute_alu(bin_op, width, va, vb, s_sub.flags.cf, s_sub.flags.df);
        let is_logic = bin_op == AluOp::And || bin_op == AluOp::Or || bin_op == AluOp::Xor || bin_op == AluOp::Test;
        let f_out = if is_logic { ArchFlags { af: ext.undef_flags.af, ..f_raw } } else { f_raw };
        if bin_op != AluOp::Cmp && bin_op != AluOp::Test {
            lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, has_rex, res, f_out, fallthrough);
        }
    }
}

proof fn lemma_eval_perm_frame_alu_bin(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(inst, X86Inst::AluBin { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    lemma_eval_perm_frame_alu_bin_ext(inst, inst_len, spec_default_ext_input(), s_sub, s_sup);
}

proof fn lemma_eval_perm_frame_alu_unary(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(inst, X86Inst::AluUnary { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_alu_unary_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    if let X86Inst::AluUnary { un_op, width, has_rex, dst } = inst {
        let (loc, _) = spec_resolve_rm_concrete(s_sub, dst, width, fallthrough).unwrap();
        lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, has_rex);
        let va = spec_read_loc_concrete(s_sub, loc, width, has_rex).unwrap();
        let (res, f_out) = spec_compute_unary(un_op, width, va, s_sub.flags);
        lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, has_rex, res, f_out, fallthrough);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_perm_frame_shift_only_ext(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_ext_spec(inst, inst_len, ext, s_sub).is_some(),
        matches!(inst, X86Inst::Shift { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_ext_spec(inst, inst_len, ext, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_shift_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    if let X86Inst::Shift { sh_op, width, has_rex, dst, count } = inst {
        let raw_c = match count {
            ShiftCount::Imm(c) => c,
            ShiftCount::Cl => (spec_read_reg_concrete(s_sub.regs, 1u8, Width::W8, true) & 0xffu64) as u8,
        };
        let (loc, _) = spec_resolve_rm_concrete(s_sub, dst, width, fallthrough).unwrap();
        lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, has_rex);
        let va = spec_read_loc_concrete(s_sub, loc, width, has_rex).unwrap();
        let (res, f_raw) = spec_compute_shift(sh_op, width, va, raw_c, s_sub.flags);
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
        lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, has_rex, res, f_out, fallthrough);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_perm_frame_dshift_ext(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_ext_spec(inst, inst_len, ext, s_sub).is_some(),
        matches!(inst, X86Inst::DoubleShift { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_ext_spec(inst, inst_len, ext, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_dshift_bt_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    if let X86Inst::DoubleShift { left, width, dst, src_reg, count } = inst {
        let raw_c = match count {
            ShiftCount::Imm(c) => c,
            ShiftCount::Cl => (spec_read_reg_concrete(s_sub.regs, 1u8, Width::W8, true) & 0xffu64) as u8,
        };
        let vs = spec_read_reg_concrete(s_sub.regs, src_reg, width, true);
        let (loc, _) = spec_resolve_rm_concrete(s_sub, dst, width, fallthrough).unwrap();
        assert(spec_resolve_rm_concrete(s_sub, dst, width, fallthrough) == spec_resolve_rm_concrete(s_sup, dst, width, fallthrough));
        lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, true);
        let vd = spec_read_loc_concrete(s_sub, loc, width, true).unwrap();
        let cnt = (raw_c & spec_shift_mask(width)) as u64;
        let bits = spec_width_bits(width);
        if cnt == 0u64 {
            let (res, f_out) = spec_compute_double_shift(left, width, vd, vs, raw_c, s_sub.flags);
            lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, true, res, f_out, fallthrough);
        } else if cnt > bits {
            let res = ext.undef_val & spec_width_mask(width);
            let f_out = ArchFlags {
                cf: ext.undef_flags.cf,
                pf: ext.undef_flags.pf,
                af: ext.undef_flags.af,
                zf: ext.undef_flags.zf,
                sf: ext.undef_flags.sf,
                of: ext.undef_flags.of,
                df: s_sub.flags.df,
            };
            lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, true, res, f_out, fallthrough);
        } else {
            let (r, f_raw) = spec_compute_double_shift(left, width, vd, vs, raw_c, s_sub.flags);
            let f_out = ArchFlags {
                af: ext.undef_flags.af,
                of: if cnt > 1u64 { ext.undef_flags.of } else { f_raw.of },
                ..f_raw
            };
            lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, true, r, f_out, fallthrough);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_perm_frame_bt_ext(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_ext_spec(inst, inst_len, ext, s_sub).is_some(),
        matches!(inst, X86Inst::BitTest { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_ext_spec(inst, inst_len, ext, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_dshift_bt_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    if let X86Inst::BitTest { set_bit, width, base, bit_off } = inst {
        let (loc, _) = spec_resolve_rm_concrete(s_sub, base, width, fallthrough).unwrap();
        lemma_read_operand_perm_mono(s_sub, s_sup, bit_off, width, true, fallthrough);
        lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, true);
        let (vb, _) = spec_read_operand_concrete(s_sub, bit_off, width, true, fallthrough).unwrap();
        let va = spec_read_loc_concrete(s_sub, loc, width, true).unwrap();
        let bidx = vb & spec_width_bits(width).wrapping_sub(1u64);
        let cf = ((va >> bidx) & 1u64) != 0u64;
        let f_out = ArchFlags {
            cf,
            pf: ext.undef_flags.pf,
            af: ext.undef_flags.af,
            zf: s_sub.flags.zf,
            sf: ext.undef_flags.sf,
            of: ext.undef_flags.of,
            df: s_sub.flags.df,
        };
        if set_bit {
            let res = (va | (1u64 << bidx)) & spec_width_mask(width);
            lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, true, res, f_out, fallthrough);
        }
    }
}

proof fn lemma_eval_perm_frame_shifts_ext(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_ext_spec(inst, inst_len, ext, s_sub).is_some(),
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_ext_spec(inst, inst_len, ext, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    match inst {
        X86Inst::Shift { .. } => lemma_eval_perm_frame_shift_only_ext(inst, inst_len, ext, s_sub, s_sup),
        X86Inst::DoubleShift { .. } => lemma_eval_perm_frame_dshift_ext(inst, inst_len, ext, s_sub, s_sup),
        X86Inst::BitTest { .. } => lemma_eval_perm_frame_bt_ext(inst, inst_len, ext, s_sub, s_sup),
        _ => {}
    }
}

proof fn lemma_eval_perm_frame_shifts(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(inst, X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    lemma_eval_perm_frame_shifts_ext(inst, inst_len, spec_default_ext_input(), s_sub, s_sup);
}

#[verifier::rlimit(40)]
proof fn lemma_eval_perm_frame_mul_div_ext(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_ext_spec(inst, inst_len, ext, s_sub).is_some(),
        matches!(inst, X86Inst::Mul { .. } | X86Inst::Div { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_ext_spec(inst, inst_len, ext, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_mul_div_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mul { width, form, .. } => {
            let src = match form {
                MulForm::OneOp { src } => src,
                MulForm::TwoOp { src, .. } => src,
                MulForm::ThreeOp { src, .. } => src,
            };
            let (loc, _) = spec_resolve_rm_concrete(s_sub, src, width, fallthrough).unwrap();
            lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, true);
        }
        X86Inst::Div { width, src, .. } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, src, width, fallthrough).unwrap();
            lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, true);
        }
        _ => {}
    }
}

proof fn lemma_eval_perm_frame_mul_div(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(inst, X86Inst::Mul { .. } | X86Inst::Div { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    lemma_eval_perm_frame_mul_div_ext(inst, inst_len, spec_default_ext_input(), s_sub, s_sup);
}

proof fn lemma_eval_perm_frame_misc_cond(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(inst, X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_misc_cond_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Setcc { cc, has_rex, dst } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, dst, Width::W8, fallthrough).unwrap();
            let b: u64 = if spec_eval_cond(s_sub.flags, cc) { 1u64 } else { 0u64 };
            lemma_write_loc_perm_frame(s_sub, s_sup, loc, Width::W8, has_rex, b, s_sub.flags, fallthrough);
        }
        X86Inst::Cmovcc { width, src, .. } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, src, width, fallthrough).unwrap();
            lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, true);
        }
        _ => {}
    }
}

proof fn lemma_eval_perm_frame_stack_rep(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(
            inst,
            X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
            | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }
        ),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            reveal(eval_stack_branch_spec);
            match inst {
                X86Inst::Push { src_op } => {
                    lemma_read_operand_perm_mono(s_sub, s_sup, src_op, Width::W64, true, fallthrough);
                    let (val, _) = spec_read_operand_concrete(s_sub, src_op, Width::W64, true, fallthrough).unwrap();
                    let rsp = spec_read_reg_concrete(s_sub.regs, 4u8, Width::W64, true);
                    lemma_write_mem_perm_frame(s_sub, s_sup, rsp.wrapping_sub(8u64), Width::W64, val);
                }
                X86Inst::Pop { .. } => {
                    let rsp = spec_read_reg_concrete(s_sub.regs, 4u8, Width::W64, true);
                    lemma_read_mem_perm_mono(s_sub, s_sup, rsp, Width::W64);
                }
                X86Inst::Leave => {
                    let rbp = spec_read_reg_concrete(s_sub.regs, 5u8, Width::W64, true);
                    lemma_read_mem_perm_mono(s_sub, s_sup, rbp, Width::W64);
                }
                X86Inst::Call { .. } => {
                    let rsp = spec_read_reg_concrete(s_sub.regs, 4u8, Width::W64, true);
                    lemma_write_mem_perm_frame(s_sub, s_sup, rsp.wrapping_sub(8u64), Width::W64, fallthrough);
                }
                X86Inst::Ret => {
                    let rsp = spec_read_reg_concrete(s_sub.regs, 4u8, Width::W64, true);
                    lemma_read_mem_perm_mono(s_sub, s_sup, rsp, Width::W64);
                }
                _ => {}
            }
        }
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => {
            reveal(eval_rep_spec);
            let rcx = spec_read_reg_concrete(s_sub.regs, 1u8, Width::W64, true);
            if rcx != 0u64 {
                match inst {
                    X86Inst::RepMovs { width } => {
                        let rsi = spec_read_reg_concrete(s_sub.regs, 6u8, Width::W64, true);
                        let rdi = spec_read_reg_concrete(s_sub.regs, 7u8, Width::W64, true);
                        lemma_read_mem_perm_mono(s_sub, s_sup, rsi, width);
                        let val = spec_read_mem_concrete(s_sub, rsi, width).unwrap();
                        lemma_write_mem_perm_frame(s_sub, s_sup, rdi, width, val);
                    }
                    X86Inst::RepStos { width } => {
                        let rax = spec_read_reg_concrete(s_sub.regs, 0u8, width, true);
                        let rdi = spec_read_reg_concrete(s_sub.regs, 7u8, Width::W64, true);
                        lemma_write_mem_perm_frame(s_sub, s_sup, rdi, width, rax);
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
proof fn lemma_eval_perm_frame_rmw(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
        matches!(inst, X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_rmw_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Xchg { width, has_rex, reg, rm } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, rm, width, fallthrough).unwrap();
            lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, has_rex);
            if let DstLoc::MemLoc(_) = loc {
                let v_rm = spec_read_loc_concrete(s_sub, loc, width, has_rex).unwrap();
                let v_reg = spec_read_reg_concrete(s_sub.regs, reg, width, has_rex);
                let s_sub_reg = SpecConcreteState {
                    regs: spec_write_reg_concrete(s_sub.regs, reg, width, has_rex, v_rm),
                    ..s_sub
                };
                let s_sup_reg = SpecConcreteState {
                    regs: spec_write_reg_concrete(s_sup.regs, reg, width, has_rex, v_rm),
                    ..s_sup
                };
                lemma_write_loc_perm_frame(s_sub_reg, s_sup_reg, loc, width, has_rex, v_reg, s_sub.flags, fallthrough);
            }
        }
        X86Inst::Xadd { width, has_rex, dst, src_reg } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, dst, width, fallthrough).unwrap();
            lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, has_rex);
            let vd = spec_read_loc_concrete(s_sub, loc, width, has_rex).unwrap();
            let vs = spec_read_reg_concrete(s_sub.regs, src_reg, width, has_rex);
            let (sum, f_out) = spec_compute_alu(AluOp::Add, width, vd, vs, false, s_sub.flags.df);
            let s_sub_src = SpecConcreteState {
                regs: spec_write_reg_concrete(s_sub.regs, src_reg, width, has_rex, vd),
                ..s_sub
            };
            let s_sup_src = SpecConcreteState {
                regs: spec_write_reg_concrete(s_sup.regs, src_reg, width, has_rex, vd),
                ..s_sup
            };
            lemma_write_loc_perm_frame(s_sub_src, s_sup_src, loc, width, has_rex, sum, f_out, fallthrough);
        }
        X86Inst::Cmpxchg { width, has_rex, dst, src_reg } => {
            let (loc, _) = spec_resolve_rm_concrete(s_sub, dst, width, fallthrough).unwrap();
            lemma_read_loc_perm_mono(s_sub, s_sup, loc, width, has_rex);
            let vd = spec_read_loc_concrete(s_sub, loc, width, has_rex).unwrap();
            let vs = spec_read_reg_concrete(s_sub.regs, src_reg, width, has_rex);
            let v_acc = spec_read_reg_concrete(s_sub.regs, 0u8, width, true);
            let (_, f_out) = spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, s_sub.flags.df);
            let eq = f_out.zf;
            match loc {
                DstLoc::MemLoc(_) => {
                    let s_sub_acc = SpecConcreteState {
                        regs: if eq { s_sub.regs } else { spec_write_reg_concrete(s_sub.regs, 0u8, width, true, vd) },
                        ..s_sub
                    };
                    let s_sup_acc = SpecConcreteState {
                        regs: if eq { s_sup.regs } else { spec_write_reg_concrete(s_sup.regs, 0u8, width, true, vd) },
                        ..s_sup
                    };
                    let wval = if eq { vs } else { vd };
                    lemma_write_loc_perm_frame(s_sub_acc, s_sup_acc, loc, width, has_rex, wval, f_out, fallthrough);
                }
                DstLoc::RegLoc(_) => {
                    if eq {
                        lemma_write_loc_perm_frame(s_sub, s_sup, loc, width, has_rex, vs, f_out, fallthrough);
                    }
                }
            }
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
proof fn lemma_eval_perm_frame_hlt_iret(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_ext_spec(inst, inst_len, ext, s_sub).is_some(),
        matches!(inst, X86Inst::Hlt | X86Inst::Iretq),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_ext_spec(inst, inst_len, ext, s_sup) == Some((s_sup_next, obs))
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_hlt_iret_spec);
    let fallthrough = s_sub.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Hlt => {
            if s_sub.if_flag && ext.irq_deliver {
                let old_rsp = spec_read_reg_concrete(s_sub.regs, 4u8, Width::W64, true);
                let aligned_rsp = old_rsp & !0xfu64;
                let frame_rsp = sub(aligned_rsp, 40u64);
                let rflags = spec_pack_rflags(s_sub.flags, true);
                assert forall|k: int| 0 <= k < 40 implies #[trigger] s_sup.mem_writable[(frame_rsp + k) as u64] by {
                    assert(s_sub.mem_writable[(frame_rsp + k) as u64]);
                };
                assert forall|k: int| 0 <= k < 40 implies !#[trigger] s_sup.mem_sink[(frame_rsp + k) as u64] by {
                    assert(s_sub.mem_writable[(frame_rsp + k) as u64]);
                    assert(!s_sub.mem_sink[(frame_rsp + k) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sub.mem_writable[(frame_rsp + k) as u64] by {};
                assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sub.mem_writable[((frame_rsp + 8) as u64 + k) as u64] by {
                    assert(((frame_rsp + 8) as u64 + k) as u64 == (frame_rsp + (8 + k)) as u64);
                    assert(s_sub.mem_writable[(frame_rsp + (8 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sub.mem_writable[((frame_rsp + 16) as u64 + k) as u64] by {
                    assert(((frame_rsp + 16) as u64 + k) as u64 == (frame_rsp + (16 + k)) as u64);
                    assert(s_sub.mem_writable[(frame_rsp + (16 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sub.mem_writable[((frame_rsp + 24) as u64 + k) as u64] by {
                    assert(((frame_rsp + 24) as u64 + k) as u64 == (frame_rsp + (24 + k)) as u64);
                    assert(s_sub.mem_writable[(frame_rsp + (24 + k)) as u64]);
                };
                assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sub.mem_writable[((frame_rsp + 32) as u64 + k) as u64] by {
                    assert(((frame_rsp + 32) as u64 + k) as u64 == (frame_rsp + (32 + k)) as u64);
                    assert(s_sub.mem_writable[(frame_rsp + (32 + k)) as u64]);
                };
                reveal(spec_write_mem_concrete);
                lemma_write_mem_perm_frame(s_sub, s_sup, frame_rsp, Width::W64, fallthrough);
                let sub0 = SpecConcreteState { mem: spec_write_mem_concrete(s_sub, frame_rsp, Width::W64, fallthrough).unwrap(), ..s_sub };
                let sup0 = SpecConcreteState { mem: spec_write_mem_concrete(s_sup, frame_rsp, Width::W64, fallthrough).unwrap(), ..s_sup };

                lemma_write_mem_perm_frame(sub0, sup0, (frame_rsp + 8) as u64, Width::W64, KERNEL_CS_SEL);
                let sub1 = SpecConcreteState { mem: spec_write_mem_concrete(sub0, (frame_rsp + 8) as u64, Width::W64, KERNEL_CS_SEL).unwrap(), ..sub0 };
                let sup1 = SpecConcreteState { mem: spec_write_mem_concrete(sup0, (frame_rsp + 8) as u64, Width::W64, KERNEL_CS_SEL).unwrap(), ..sup0 };

                lemma_write_mem_perm_frame(sub1, sup1, (frame_rsp + 16) as u64, Width::W64, rflags);
                let sub2 = SpecConcreteState { mem: spec_write_mem_concrete(sub1, (frame_rsp + 16) as u64, Width::W64, rflags).unwrap(), ..sub1 };
                let sup2 = SpecConcreteState { mem: spec_write_mem_concrete(sup1, (frame_rsp + 16) as u64, Width::W64, rflags).unwrap(), ..sup1 };

                lemma_write_mem_perm_frame(sub2, sup2, (frame_rsp + 24) as u64, Width::W64, old_rsp);
                let sub3 = SpecConcreteState { mem: spec_write_mem_concrete(sub2, (frame_rsp + 24) as u64, Width::W64, old_rsp).unwrap(), ..sub2 };
                let sup3 = SpecConcreteState { mem: spec_write_mem_concrete(sup2, (frame_rsp + 24) as u64, Width::W64, old_rsp).unwrap(), ..sup2 };

                lemma_write_mem_perm_frame(sub3, sup3, (frame_rsp + 32) as u64, Width::W64, KERNEL_SS_SEL);
            }
        }
        X86Inst::Iretq => {
            let rsp = spec_read_reg_concrete(s_sub.regs, 4u8, Width::W64, true);
            lemma_read_mem_perm_mono(s_sub, s_sup, rsp, Width::W64);
            lemma_read_mem_perm_mono(s_sub, s_sup, (rsp + 8) as u64, Width::W64);
            lemma_read_mem_perm_mono(s_sub, s_sup, (rsp + 16) as u64, Width::W64);
            lemma_read_mem_perm_mono(s_sub, s_sup, (rsp + 24) as u64, Width::W64);
            lemma_read_mem_perm_mono(s_sub, s_sup, (rsp + 32) as u64, Width::W64);
        }
        _ => {}
    }
}

/// Single-Step Permission Monotonicity & Read-Only/Unmapped Memory Framing Theorem:
/// Any concrete instruction execution that succeeds inside a restricted sandbox (`s_sub`)
/// also succeeds identically in any permission-superset state (`s_sup`) with the exact same
/// `SpecObs` leakage event, and leaves every non-writable byte of `s_sub` untouched.
#[verifier::rlimit(25)]
pub proof fn lemma_eval_inst_perm_frame(
    inst: X86Inst,
    inst_len: u64,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_spec(inst, inst_len, s_sub).is_some(),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_spec(inst, inst_len, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_spec(inst, inst_len, s_sup) == Some((s_sup_next, obs))
                && spec_perm_substate(s_sub_next, s_sup_next)
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            lemma_eval_perm_frame_mov_basic(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            lemma_eval_perm_frame_sext_lea(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::AluBin { .. } => {
            lemma_eval_perm_frame_alu_bin(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::AluUnary { .. } => {
            lemma_eval_perm_frame_alu_unary(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            lemma_eval_perm_frame_shifts(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => {
            lemma_eval_perm_frame_mul_div(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => {
            lemma_eval_perm_frame_bmi2_adx(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::Simd(si) => {
            lemma_eval_perm_frame_simd(si, inst_len, s_sub, s_sup);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            lemma_eval_perm_frame_misc_cond(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
        | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => {
            lemma_eval_perm_frame_stack_rep(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } => {
            reveal(eval_inst_ext_spec);
            reveal(eval_port_io_spec);
        }
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => {
            reveal(eval_inst_ext_spec);
            reveal(eval_hw_rng_spec);
        }
        X86Inst::Cpuid | X86Inst::Rdtsc => {
            reveal(eval_inst_ext_spec);
            reveal(eval_cpuid_rdtsc_spec);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            lemma_eval_perm_frame_rmw(inst, inst_len, s_sub, s_sup);
        }
        X86Inst::Hlt | X86Inst::Iretq => {
            lemma_eval_perm_frame_hlt_iret(inst, inst_len, spec_default_ext_input(), s_sub, s_sup);
        }
        X86Inst::Ud2 => {
            reveal(eval_inst_ext_spec);
            reveal(eval_inst_raw_spec);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_inst_preserves_mem_dma_ctrl_rmw(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        match inst {
            X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
            | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
            | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }
            | X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }
            | X86Inst::Hlt | X86Inst::Iretq => true,
            _ => false,
        },
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.mem_dma == s.mem_dma,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.irq_handler_rip == s.irq_handler_rip,
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    match inst {
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            reveal(eval_stack_branch_spec);
        }
        X86Inst::RepMovs { .. } | X86Inst::RepStos { .. } => {
            reveal(eval_rep_spec);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            reveal(eval_rmw_spec);
            reveal(spec_write_loc_concrete);
        }
        X86Inst::Hlt | X86Inst::Iretq => {
            reveal(eval_hlt_iret_spec);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_eval_simd_preserves_mem_dma(
    si: crate::isa::simd::SimdInst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s).is_some(),
    ensures
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s).unwrap().0.mem_dma == s.mem_dma,
        eval_inst_ext_spec(X86Inst::Simd(si), inst_len, ext, s).unwrap().0.irq_handler_rip == s.irq_handler_rip,
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(crate::isa::simd::eval_simd_inst_spec);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_eval_inst_preserves_mem_dma(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.mem_dma == s.mem_dma,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.irq_handler_rip == s.irq_handler_rip,
{
    match inst {
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret
        | X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }
        | X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. }
        | X86Inst::Hlt | X86Inst::Iretq => {
            lemma_eval_inst_preserves_mem_dma_ctrl_rmw(inst, inst_len, ext, s);
        }
        _ => {
            reveal(eval_inst_ext_spec);
            reveal(eval_inst_raw_spec);
            match inst {
                X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
                | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
                    reveal(eval_mov_basic_spec);
                    reveal(spec_write_loc_concrete);
                }
                X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
                    reveal(eval_sext_lea_spec);
                }
                X86Inst::AluBin { .. } => {
                    reveal(eval_alu_bin_spec);
                    reveal(spec_write_loc_concrete);
                }
                X86Inst::AluUnary { .. } => {
                    reveal(eval_alu_unary_spec);
                    reveal(spec_write_loc_concrete);
                }
                X86Inst::Shift { .. } => {
                    reveal(eval_shift_spec);
                    reveal(spec_write_loc_concrete);
                }
                X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
                    reveal(eval_dshift_bt_spec);
                    reveal(spec_write_loc_concrete);
                }
                X86Inst::Mul { .. } | X86Inst::Div { .. } => {
                    reveal(eval_mul_div_spec);
                }
                X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => {
                    reveal(eval_bmi2_adx_spec);
                }
                X86Inst::Simd(si) => {
                    lemma_eval_simd_preserves_mem_dma(si, inst_len, ext, s);
                }
                X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
                    reveal(eval_misc_cond_spec);
                    reveal(spec_write_loc_concrete);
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
                _ => {}
            }
        }
    }
}

pub proof fn lemma_eval_inst_ext_perm_frame(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s_sub: SpecConcreteState,
    s_sup: SpecConcreteState,
)
    requires
        spec_perm_substate(s_sub, s_sup),
        eval_inst_ext_spec(inst, inst_len, ext, s_sub).is_some(),
    ensures
        ({
            let (s_sub_next, obs) = eval_inst_ext_spec(inst, inst_len, ext, s_sub).unwrap();
            let s_sup_next = SpecConcreteState {
                mem_readable: s_sup.mem_readable,
                mem_writable: s_sup.mem_writable,
                mem_sink: s_sup.mem_sink,
                ..s_sub_next
            };
            eval_inst_ext_spec(inst, inst_len, ext, s_sup) == Some((s_sup_next, obs))
                && spec_perm_substate(s_sub_next, s_sup_next)
                && s_sub_next.mem_readable == s_sub.mem_readable
                && s_sub_next.mem_writable == s_sub.mem_writable
                && s_sub_next.mem_sink == s_sub.mem_sink
                && s_sub_next.mem_dma == s_sub.mem_dma
                && s_sub_next.irq_handler_rip == s_sub.irq_handler_rip
                && (forall|a: u64| !#[trigger] s_sub.mem_writable[a] ==> s_sub_next.mem[a] == s_sub.mem[a])
        }),
{
    lemma_eval_inst_preserves_mem_dma(inst, inst_len, ext, s_sub);
    reveal(eval_inst_ext_spec);
    match inst {
        X86Inst::AluBin { .. } => {
            lemma_eval_perm_frame_alu_bin_ext(inst, inst_len, ext, s_sub, s_sup);
        }
        X86Inst::Shift { .. } | X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            lemma_eval_perm_frame_shifts_ext(inst, inst_len, ext, s_sub, s_sup);
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => {
            lemma_eval_perm_frame_mul_div_ext(inst, inst_len, ext, s_sub, s_sup);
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
        X86Inst::Hlt | X86Inst::Iretq => {
            lemma_eval_perm_frame_hlt_iret(inst, inst_len, ext, s_sub, s_sup);
        }
        _ => {
            lemma_eval_inst_perm_frame(inst, inst_len, s_sub, s_sup);
        }
    }
}

} // verus!
