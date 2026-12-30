//! Verus machine-code functional-equivalence proof for `uws_u384_mont_mul_bmi2_adx`
//! (`354` instructions, `1852` bytes) directly over `uws-x86-ct`.
//!
//! Matches `uws_tls::simd_hs::u384_mont_mul_bmi2_adx`:
//! - Requires `spec_u384x64_val(m) > 0 && ((m[0] as nat) * (m0_inv as nat) + 1) % pow_64() == 0`.
//! - Quantifies over arbitrary `exts: Seq<ExtStepInput>` (`exts.len() >= 354`).
//! - Proves `spec_u384x64_val(b) < spec_u384x64_val(m) ==>`:
//!   `spec_u384x64_val(&out) < spec_u384x64_val(m)` and
//!   `(spec_u384x64_val(&out) * pow_384()) % spec_u384x64_val(m) == (spec_u384x64_val(a) * spec_u384x64_val(b)) % spec_u384x64_val(m)`.
//! - Proves win64 callee-saved GPR preservation, zero SIMD register modification,
//!   exact return target, and memory framing outside `out_ptr..+48` and saved-reg frame.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::{spec_ranges_disjoint, *};
use crate::kernel_bytes::UWS_U384_MONT_MUL_BMI2_ADX_BYTES;
use crate::p384_math::{
    lemma_cios_final_sub_math, lemma_cios_low_zero_shift, lemma_cios_round_invariant,
    lemma_mul3_hi_eq, lemma_mul3_lo_eq, lemma_mul3_mid_eq, lemma_mul3_pair_combine,
    lemma_mul3_tail_eq, lemma_p384_mulb_bound_uncond,
    lemma_p384_mulm_bound_uncond, lemma_p384_pow_rels, lemma_p384_val7_hi_zero, lemma_p384_val7_lt_p448,
    lemma_sub7_borrow_chain, lemma_val6_eq_u384x64_val, lemma_val6_lt_p384, p64, p128, p192,
    p256, p320, p384, p448, val6, val7, val8,
};
use uws_tls::p384::arith::{pow_64, pow_384, spec_u384x64_val, U384x64};
use uws_x86_ct::isa::model::*;

pub const U384_MONT_MUL_INSTS: usize = 354;

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_phase0a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base,
        spec_reg64(s0, REG_RSP) >= 32u64,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) - 32u64) as u64, 32),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(4u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == (spec_reg64(s0, REG_RSP) - 32u64) as u64,
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 16u64) as u64) == spec_reg64(s0, REG_RBP),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 24u64) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64) == spec_reg64(s0, REG_RSI),
        spec_mem_eq_outside(s0.mem, s.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64, 32),
{
    let sb = (spec_reg64(s0, REG_RSP) - 32u64) as u64;
    let rsp0 = spec_reg64(s0, REG_RSP);
    let s_0 = s0;
    lemma_mem_range_writable_subrange(s_0, sb, 32, (spec_reg64(s_0, REG_RSP) - 8u64) as u64, 8);
    // [0] off=0 (0x000) len=1: push   rbx
    lemma_decode_push_r64(code, 0, s_0.rip, REG_RBX);
    let s_1 = lemma_step_push_reg(code, code_base, exts[0], s_0, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s_0, s_1, 0);
    lemma_mem_eq_outside_write_u64(s_0.mem, (spec_reg64(s_0, REG_RSP) - 8u64) as u64, spec_reg64(s_0, REG_RBX), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_0.mem, s_1.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_1, sb, 32, (spec_reg64(s_1, REG_RSP) - 8u64) as u64, 8);
    // [1] off=1 (0x001) len=1: push   rbp
    lemma_decode_push_r64(code, 1, s_1.rip, REG_RBP);
    let s_2 = lemma_step_push_reg(code, code_base, exts[1], s_1, 1usize, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s_1, s_2, 1);
    lemma_mem_eq_outside_write_u64(s_1.mem, (spec_reg64(s_1, REG_RSP) - 8u64) as u64, spec_reg64(s_1, REG_RBP), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_1.mem, s_2.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_2, sb, 32, (spec_reg64(s_2, REG_RSP) - 8u64) as u64, 8);
    // [2] off=2 (0x002) len=1: push   rdi
    lemma_decode_push_r64(code, 2, s_2.rip, REG_RDI);
    let s_3 = lemma_step_push_reg(code, code_base, exts[2], s_2, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s_2, s_3, 2);
    lemma_mem_eq_outside_write_u64(s_2.mem, (spec_reg64(s_2, REG_RSP) - 8u64) as u64, spec_reg64(s_2, REG_RDI), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_2.mem, s_3.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_3, sb, 32, (spec_reg64(s_3, REG_RSP) - 8u64) as u64, 8);
    // [3] off=3 (0x003) len=1: push   rsi
    lemma_decode_push_r64(code, 3, s_3.rip, REG_RSI);
    let s_4 = lemma_step_push_reg(code, code_base, exts[3], s_3, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s_3, s_4, 3);
    lemma_mem_eq_outside_write_u64(s_3.mem, (spec_reg64(s_3, REG_RSP) - 8u64) as u64, spec_reg64(s_3, REG_RSI), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_3.mem, s_4.mem, sb, 32);
    lemma_read_write_mem64_same(s_0.mem, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_RBX));
    lemma_read_write_mem64_disjoint(s_1.mem, (rsp0 - 16u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_2.mem, (rsp0 - 24u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_RDI));
    lemma_read_write_mem64_disjoint(s_3.mem, (rsp0 - 32u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_RSI));
    lemma_read_write_mem64_same(s_1.mem, (rsp0 - 16u64) as u64, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_2.mem, (rsp0 - 24u64) as u64, (rsp0 - 16u64) as u64, spec_reg64(s0, REG_RDI));
    lemma_read_write_mem64_disjoint(s_3.mem, (rsp0 - 32u64) as u64, (rsp0 - 16u64) as u64, spec_reg64(s0, REG_RSI));
    lemma_read_write_mem64_same(s_2.mem, (rsp0 - 24u64) as u64, spec_reg64(s0, REG_RDI));
    lemma_read_write_mem64_disjoint(s_3.mem, (rsp0 - 32u64) as u64, (rsp0 - 24u64) as u64, spec_reg64(s0, REG_RSI));
    lemma_read_write_mem64_same(s_3.mem, (rsp0 - 32u64) as u64, spec_reg64(s0, REG_RSI));
    s_4
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_phase0b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(4u64),
        spec_reg64(s0, REG_RSP) >= 32u64,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) - 32u64) as u64, 32),
    ensures
        spec_exec_n_from(code, code_base, exts, 4, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(12u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == (spec_reg64(s0, REG_RSP) - 32u64) as u64,
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 16u64) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 24u64) as u64) == spec_reg64(s0, REG_R14),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64) == spec_reg64(s0, REG_R15),
        spec_mem_eq_outside(s0.mem, s.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64, 32),
{
    let sb = (spec_reg64(s0, REG_RSP) - 32u64) as u64;
    let rsp0 = spec_reg64(s0, REG_RSP);
    let s_4 = s0;
    lemma_mem_range_writable_subrange(s_4, sb, 32, (spec_reg64(s_4, REG_RSP) - 8u64) as u64, 8);
    // [4] off=4 (0x004) len=2: push   r12
    lemma_decode_push_r64(code, 4, s_4.rip, REG_R12);
    let s_5 = lemma_step_push_reg(code, code_base, exts[4], s_4, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 4, s0, s_4, s_5, 0);
    lemma_mem_eq_outside_write_u64(s_4.mem, (spec_reg64(s_4, REG_RSP) - 8u64) as u64, spec_reg64(s_4, REG_R12), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_4.mem, s_5.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_5, sb, 32, (spec_reg64(s_5, REG_RSP) - 8u64) as u64, 8);
    // [5] off=6 (0x006) len=2: push   r13
    lemma_decode_push_r64(code, 6, s_5.rip, REG_R13);
    let s_6 = lemma_step_push_reg(code, code_base, exts[5], s_5, 2usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, 4, s0, s_5, s_6, 1);
    lemma_mem_eq_outside_write_u64(s_5.mem, (spec_reg64(s_5, REG_RSP) - 8u64) as u64, spec_reg64(s_5, REG_R13), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_5.mem, s_6.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_6, sb, 32, (spec_reg64(s_6, REG_RSP) - 8u64) as u64, 8);
    // [6] off=8 (0x008) len=2: push   r14
    lemma_decode_push_r64(code, 8, s_6.rip, REG_R14);
    let s_7 = lemma_step_push_reg(code, code_base, exts[6], s_6, 2usize, REG_R14);
    lemma_exec_snoc(code, code_base, exts, 4, s0, s_6, s_7, 2);
    lemma_mem_eq_outside_write_u64(s_6.mem, (spec_reg64(s_6, REG_RSP) - 8u64) as u64, spec_reg64(s_6, REG_R14), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_6.mem, s_7.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_7, sb, 32, (spec_reg64(s_7, REG_RSP) - 8u64) as u64, 8);
    // [7] off=10 (0x00a) len=2: push   r15
    lemma_decode_push_r64(code, 10, s_7.rip, REG_R15);
    let s_8 = lemma_step_push_reg(code, code_base, exts[7], s_7, 2usize, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 4, s0, s_7, s_8, 3);
    lemma_mem_eq_outside_write_u64(s_7.mem, (spec_reg64(s_7, REG_RSP) - 8u64) as u64, spec_reg64(s_7, REG_R15), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_7.mem, s_8.mem, sb, 32);
    lemma_read_write_mem64_same(s_4.mem, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_R12));
    lemma_read_write_mem64_disjoint(s_5.mem, (rsp0 - 16u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_R13));
    lemma_read_write_mem64_disjoint(s_6.mem, (rsp0 - 24u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_R14));
    lemma_read_write_mem64_disjoint(s_7.mem, (rsp0 - 32u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s0, REG_R15));
    lemma_read_write_mem64_same(s_5.mem, (rsp0 - 16u64) as u64, spec_reg64(s0, REG_R13));
    lemma_read_write_mem64_disjoint(s_6.mem, (rsp0 - 24u64) as u64, (rsp0 - 16u64) as u64, spec_reg64(s0, REG_R14));
    lemma_read_write_mem64_disjoint(s_7.mem, (rsp0 - 32u64) as u64, (rsp0 - 16u64) as u64, spec_reg64(s0, REG_R15));
    lemma_read_write_mem64_same(s_6.mem, (rsp0 - 24u64) as u64, spec_reg64(s0, REG_R14));
    lemma_read_write_mem64_disjoint(s_7.mem, (rsp0 - 32u64) as u64, (rsp0 - 24u64) as u64, spec_reg64(s0, REG_R15));
    lemma_read_write_mem64_same(s_7.mem, (rsp0 - 32u64) as u64, spec_reg64(s0, REG_R15));
    s_8
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_phase0c(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(12u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 8, s0, 12) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(48u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R8) == 0u64,
        spec_reg64(s, REG_R9) == 0u64,
        spec_reg64(s, REG_R10) == 0u64,
        spec_reg64(s, REG_R11) == 0u64,
        spec_reg64(s, REG_R12) == 0u64,
        spec_reg64(s, REG_R13) == 0u64,
        spec_reg64(s, REG_R14) == 0u64,
        spec_reg64(s, REG_RAX) == 0u64,
        !s.flags.cf && !s.flags.of,
{
    let s_8 = s0;
    // [8] off=12 (0x00c) len=3: mov    rbx,rcx
    lemma_decode_mov_rr64(code, 12, s_8.rip, REG_RBX, REG_RCX);
    let s_9 = lemma_step_mov_rr64(code, code_base, exts[8], s_8, 3usize, REG_RBX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_8, s_9, 0);
    // [9] off=15 (0x00f) len=3: mov    rdi,rdx
    lemma_decode_mov_rr64(code, 15, s_9.rip, REG_RDI, REG_RDX);
    let s_10 = lemma_step_mov_rr64(code, code_base, exts[9], s_9, 3usize, REG_RDI, REG_RDX);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_9, s_10, 1);
    // [10] off=18 (0x012) len=3: mov    rsi,r8
    lemma_decode_mov_rr64(code, 18, s_10.rip, REG_RSI, REG_R8);
    let s_11 = lemma_step_mov_rr64(code, code_base, exts[10], s_10, 3usize, REG_RSI, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_10, s_11, 2);
    // [11] off=21 (0x015) len=3: mov    rbp,r9
    lemma_decode_mov_rr64(code, 21, s_11.rip, REG_RBP, REG_R9);
    let s_12 = lemma_step_mov_rr64(code, code_base, exts[11], s_11, 3usize, REG_RBP, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_11, s_12, 3);
    // [12] off=24 (0x018) len=3: xor    r8d,r8d
    lemma_decode_xor_rr32(code, 24, s_12.rip, REG_R8, REG_R8);
    let s_13 = lemma_step_alu_reg_dst(code, code_base, exts[12], s_12, 3usize, AluOp::Xor, Width::W32, true, REG_R8, Operand::Reg(REG_R8), spec_read_reg_concrete(s_12.regs, REG_R8, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_12, s_13, 4);
    // [13] off=27 (0x01b) len=3: xor    r9d,r9d
    lemma_decode_xor_rr32(code, 27, s_13.rip, REG_R9, REG_R9);
    let s_14 = lemma_step_alu_reg_dst(code, code_base, exts[13], s_13, 3usize, AluOp::Xor, Width::W32, true, REG_R9, Operand::Reg(REG_R9), spec_read_reg_concrete(s_13.regs, REG_R9, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_13, s_14, 5);
    // [14] off=30 (0x01e) len=3: xor    r10d,r10d
    lemma_decode_xor_rr32(code, 30, s_14.rip, REG_R10, REG_R10);
    let s_15 = lemma_step_alu_reg_dst(code, code_base, exts[14], s_14, 3usize, AluOp::Xor, Width::W32, true, REG_R10, Operand::Reg(REG_R10), spec_read_reg_concrete(s_14.regs, REG_R10, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_14, s_15, 6);
    // [15] off=33 (0x021) len=3: xor    r11d,r11d
    lemma_decode_xor_rr32(code, 33, s_15.rip, REG_R11, REG_R11);
    let s_16 = lemma_step_alu_reg_dst(code, code_base, exts[15], s_15, 3usize, AluOp::Xor, Width::W32, true, REG_R11, Operand::Reg(REG_R11), spec_read_reg_concrete(s_15.regs, REG_R11, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_15, s_16, 7);
    // [16] off=36 (0x024) len=3: xor    r12d,r12d
    lemma_decode_xor_rr32(code, 36, s_16.rip, REG_R12, REG_R12);
    let s_17 = lemma_step_alu_reg_dst(code, code_base, exts[16], s_16, 3usize, AluOp::Xor, Width::W32, true, REG_R12, Operand::Reg(REG_R12), spec_read_reg_concrete(s_16.regs, REG_R12, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_16, s_17, 8);
    // [17] off=39 (0x027) len=3: xor    r13d,r13d
    lemma_decode_xor_rr32(code, 39, s_17.rip, REG_R13, REG_R13);
    let s_18 = lemma_step_alu_reg_dst(code, code_base, exts[17], s_17, 3usize, AluOp::Xor, Width::W32, true, REG_R13, Operand::Reg(REG_R13), spec_read_reg_concrete(s_17.regs, REG_R13, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_17, s_18, 9);
    // [18] off=42 (0x02a) len=3: xor    r14d,r14d
    lemma_decode_xor_rr32(code, 42, s_18.rip, REG_R14, REG_R14);
    let s_19 = lemma_step_alu_reg_dst(code, code_base, exts[18], s_18, 3usize, AluOp::Xor, Width::W32, true, REG_R14, Operand::Reg(REG_R14), spec_read_reg_concrete(s_18.regs, REG_R14, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_18, s_19, 10);
    // [19] off=45 (0x02d) len=3: xor    rax,rax
    lemma_decode_alu_rr64(code, 45, s_19.rip, 0x31u8, AluOp::Xor, REG_RAX, REG_RAX);
    let s_20 = lemma_step_alu_reg_dst(code, code_base, exts[19], s_19, 3usize, AluOp::Xor, Width::W64, true, REG_RAX, Operand::Reg(REG_RAX), spec_reg64(s_19, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_19, s_20, 11);
    s_20
}


#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulb_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(48u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        !s0.flags.cf && !s0.flags.of,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 20, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(104u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        (spec_reg64(s, REG_R8) as nat)
            + (spec_reg64(s, REG_R9) as nat) * p64()
            + (spec_reg64(s, REG_R10) as nat) * p128()
            + ((spec_reg64(s, REG_R11) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R8) as nat)
            + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192()
            + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RDI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_20 = s0;
    lemma_mem_range_readable_subrange(s_20, a_ptr, 48, (a_ptr + 0u64) as u64, 8);
    // [20] off=48 (0x030) len=3: mov    rdx,QWORD PTR [rbx]
    lemma_decode_mov_rm64_base_disp(code, 48, s_20.rip, REG_RDX, REG_RBX, 0i8, false);
    let s_21 = lemma_step_mov_rm64(code, code_base, exts[20], s_20, 3usize, REG_RDX, MemAddr { base: Some(REG_RBX), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_20, REG_RBX).wrapping_add((0i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_20, s_21, 0);
    lemma_mem_range_readable_subrange(s_21, b_ptr, 48, (b_ptr + 0u64) as u64, 8);
    // [21] off=51 (0x033) len=5: mulx   rcx,r15,QWORD PTR [rdi]
    lemma_decode_mulx_rm64_base_disp(code, 51, s_21.rip, REG_RCX, REG_R15, REG_RDI, 0i8, false);
    let s_22 = lemma_step_mulx_rm64(code, code_base, exts[21], s_21, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_21.mem, spec_reg64(s_21, REG_RDI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_21, REG_RDI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_21, s_22, 1);
    // [22] off=56 (0x038) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 56, s_22.rip, REG_R8, REG_R15);
    let s_23 = lemma_step_adcx_rr64(code, code_base, exts[22], s_22, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_22, s_23, 2);
    // [23] off=62 (0x03e) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 62, s_23.rip, REG_R9, REG_RCX);
    let s_24 = lemma_step_adox_rr64(code, code_base, exts[23], s_23, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_23, s_24, 3);
    lemma_mem_range_readable_subrange(s_24, b_ptr, 48, (b_ptr + 8u64) as u64, 8);
    // [24] off=68 (0x044) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 68, s_24.rip, REG_RCX, REG_R15, REG_RDI, 8i8, true);
    let s_25 = lemma_step_mulx_rm64(code, code_base, exts[24], s_24, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_24.mem, spec_reg64(s_24, REG_RDI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_24, REG_RDI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_24, s_25, 4);
    // [25] off=74 (0x04a) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 74, s_25.rip, REG_R9, REG_R15);
    let s_26 = lemma_step_adcx_rr64(code, code_base, exts[25], s_25, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_25, s_26, 5);
    // [26] off=80 (0x050) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 80, s_26.rip, REG_R10, REG_RCX);
    let s_27 = lemma_step_adox_rr64(code, code_base, exts[26], s_26, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_26, s_27, 6);
    lemma_mem_range_readable_subrange(s_27, b_ptr, 48, (b_ptr + 16u64) as u64, 8);
    // [27] off=86 (0x056) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 86, s_27.rip, REG_RCX, REG_R15, REG_RDI, 16i8, true);
    let s_28 = lemma_step_mulx_rm64(code, code_base, exts[27], s_27, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_27.mem, spec_reg64(s_27, REG_RDI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_27, REG_RDI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_27, s_28, 7);
    // [28] off=92 (0x05c) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 92, s_28.rip, REG_R10, REG_R15);
    let s_29 = lemma_step_adcx_rr64(code, code_base, exts[28], s_28, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_28, s_29, 8);
    // [29] off=98 (0x062) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 98, s_29.rip, REG_R11, REG_RCX);
    let s_30 = lemma_step_adox_rr64(code, code_base, exts[29], s_29, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 20, s0, s_29, s_30, 9);
    lemma_mul3_lo_eq(
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64),
        spec_read_u64_mem(s0.mem, b_ptr),
        spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        spec_reg64(s_22, REG_R15), spec_reg64(s_22, REG_RCX), spec_reg64(s_25, REG_R15), spec_reg64(s_25, REG_RCX), spec_reg64(s_28, REG_R15), spec_reg64(s_28, REG_RCX),
        spec_reg64(s_23, REG_R8), spec_reg64(s_26, REG_R9), spec_reg64(s_29, REG_R10),
        spec_reg64(s_24, REG_R9), spec_reg64(s_27, REG_R10), spec_reg64(s_30, REG_R11),
        b2n(s_23.flags.cf), b2n(s_24.flags.of),
        b2n(s_26.flags.cf), b2n(s_27.flags.of),
        b2n(s_29.flags.cf), b2n(s_30.flags.of),
    );
    s_30
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulb_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(104u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 30, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(158u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        (spec_reg64(s, REG_R11) as nat)
            + (spec_reg64(s, REG_R12) as nat) * p64()
            + (spec_reg64(s, REG_R13) as nat) * p128()
            + ((spec_reg64(s, REG_R14) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R11) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R12) as nat) * p64()
            + (spec_reg64(s0, REG_R13) as nat) * p128()
            + (spec_reg64(s0, REG_R14) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_30 = s0;
    lemma_mem_range_readable_subrange(s_30, b_ptr, 48, (b_ptr + 24u64) as u64, 8);
    // [30] off=104 (0x068) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 104, s_30.rip, REG_RCX, REG_R15, REG_RDI, 24i8, true);
    let s_31 = lemma_step_mulx_rm64(code, code_base, exts[30], s_30, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_30.mem, spec_reg64(s_30, REG_RDI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_30, REG_RDI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_30, s_31, 0);
    // [31] off=110 (0x06e) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 110, s_31.rip, REG_R11, REG_R15);
    let s_32 = lemma_step_adcx_rr64(code, code_base, exts[31], s_31, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_31, s_32, 1);
    // [32] off=116 (0x074) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 116, s_32.rip, REG_R12, REG_RCX);
    let s_33 = lemma_step_adox_rr64(code, code_base, exts[32], s_32, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_32, s_33, 2);
    lemma_mem_range_readable_subrange(s_33, b_ptr, 48, (b_ptr + 32u64) as u64, 8);
    // [33] off=122 (0x07a) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 122, s_33.rip, REG_RCX, REG_R15, REG_RDI, 32i8, true);
    let s_34 = lemma_step_mulx_rm64(code, code_base, exts[33], s_33, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_33.mem, spec_reg64(s_33, REG_RDI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_33, REG_RDI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_33, s_34, 3);
    // [34] off=128 (0x080) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 128, s_34.rip, REG_R12, REG_R15);
    let s_35 = lemma_step_adcx_rr64(code, code_base, exts[34], s_34, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_34, s_35, 4);
    // [35] off=134 (0x086) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 134, s_35.rip, REG_R13, REG_RCX);
    let s_36 = lemma_step_adox_rr64(code, code_base, exts[35], s_35, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_35, s_36, 5);
    lemma_mem_range_readable_subrange(s_36, b_ptr, 48, (b_ptr + 40u64) as u64, 8);
    // [36] off=140 (0x08c) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 140, s_36.rip, REG_RCX, REG_R15, REG_RDI, 40i8, true);
    let s_37 = lemma_step_mulx_rm64(code, code_base, exts[36], s_36, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_36.mem, spec_reg64(s_36, REG_RDI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_36, REG_RDI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_36, s_37, 6);
    // [37] off=146 (0x092) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 146, s_37.rip, REG_R13, REG_R15);
    let s_38 = lemma_step_adcx_rr64(code, code_base, exts[37], s_37, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_37, s_38, 7);
    // [38] off=152 (0x098) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 152, s_38.rip, REG_R14, REG_RCX);
    let s_39 = lemma_step_adox_rr64(code, code_base, exts[38], s_38, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 30, s0, s_38, s_39, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_31, REG_R15), spec_reg64(s_31, REG_RCX), spec_reg64(s_34, REG_R15), spec_reg64(s_34, REG_RCX), spec_reg64(s_37, REG_R15), spec_reg64(s_37, REG_RCX),
        spec_reg64(s_32, REG_R11), spec_reg64(s_35, REG_R12), spec_reg64(s_38, REG_R13),
        spec_reg64(s_33, REG_R12), spec_reg64(s_36, REG_R13), spec_reg64(s_39, REG_R14),
        b2n(s_32.flags.cf), b2n(s_33.flags.of),
        b2n(s_35.flags.cf), b2n(s_36.flags.of),
        b2n(s_38.flags.cf), b2n(s_39.flags.of),
    );
    s_39
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulb_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(158u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 39, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(182u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        (spec_reg64(s, REG_R14) as nat) + (spec_reg64(s, REG_RAX) as nat) * p64()
            + (b2n(s.flags.of) + b2n(s.flags.cf)) * p128()
        == (spec_reg64(s0, REG_R14) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p64(),
{
    let s_39 = s0;
    // [39] off=158 (0x09e) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 160, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 158, s_39.rip, REG_R15, 0x0u32);
    let s_40 = lemma_step_mov_ri(code, code_base, exts[39], s_39, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 39, s0, s_39, s_40, 0);
    // [40] off=164 (0x0a4) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 164, s_40.rip, REG_R14, REG_R15);
    let s_41 = lemma_step_adcx_rr64(code, code_base, exts[40], s_40, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 39, s0, s_40, s_41, 1);
    // [41] off=170 (0x0aa) len=6: adox   rax,r15
    lemma_decode_adox_rr64(code, 170, s_41.rip, REG_RAX, REG_R15);
    let s_42 = lemma_step_adox_rr64(code, code_base, exts[41], s_41, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 39, s0, s_41, s_42, 2);
    // [42] off=176 (0x0b0) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 176, s_42.rip, REG_RAX, REG_R15);
    let s_43 = lemma_step_adcx_rr64(code, code_base, exts[42], s_42, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 39, s0, s_42, s_43, 3);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_41, REG_R14), b2n(s_41.flags.cf),
        spec_reg64(s_42, REG_RAX), b2n(s_42.flags.of),
        spec_reg64(s_43, REG_RAX), b2n(s_43.flags.cf),
    );
    s_43
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulb_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(104u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 30, s0, 13) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(182u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        (spec_reg64(s, REG_R11) as nat) + (spec_reg64(s, REG_R12) as nat) * p64()
            + (spec_reg64(s, REG_R13) as nat) * p128() + (spec_reg64(s, REG_R14) as nat) * p192()
            + (spec_reg64(s, REG_RAX) as nat) * p256() + (b2n(s.flags.of) + b2n(s.flags.cf)) * p320()
        == (spec_reg64(s0, REG_R11) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R12) as nat) * p64() + (spec_reg64(s0, REG_R13) as nat) * p128()
            + (spec_reg64(s0, REG_R14) as nat) * p192() + (spec_reg64(s0, REG_RAX) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r0_mulb_hi_a(code, code_base, exts, s0);
    let s2 = lemma_cios_r0_mulb_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 30, s0, s1, s2, 9, 4);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R14) as nat) + (spec_reg64(s2, REG_RAX) as nat) * p64()
        + (b2n(s2.flags.of) + b2n(s2.flags.cf)) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R14) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_RAX) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulb(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(48u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_RAX) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14));
            m > 0
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 20, s0, 23) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(182u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        !s.flags.cf && !s.flags.of,
        ({
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat;
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14));
            val8(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX)) == t_in + ai * b
        }),
{
    let s1 = lemma_cios_r0_mulb_lo(code, code_base, exts, s0);
    let s2 = lemma_cios_r0_mulb_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 20, s0, s1, s2, 10, 13);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14));
    lemma_p384_mulb_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), val7(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14)), ai_u);
    lemma_mul3_pair_combine(
        ai_u,
        spec_read_u64_mem(s0.mem, (b_ptr + 0u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX),
        spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX),
        spec_reg64(s1, REG_R11), b2n(s1.flags.cf), b2n(s1.flags.of),
        b2n(s2.flags.of), b2n(s2.flags.cf),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulm_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(182u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        (((spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64()) == 0 || true,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 43, s0, 13) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(249u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == res.1,
        spec_reg64(res.0, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        (res.1 as nat) == ((spec_reg64(s0, REG_R8) as nat) * (spec_reg64(s0, REG_RBP) as nat)) % p64(),
        (spec_reg64(res.0, REG_R8) as nat) % p64() == ((spec_reg64(s0, REG_R8) as nat) + (res.1 as nat) * (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)) % p64(),
        (spec_reg64(res.0, REG_R8) as nat)
            + (spec_reg64(res.0, REG_R9) as nat) * p64()
            + (spec_reg64(res.0, REG_R10) as nat) * p128()
            + ((spec_reg64(res.0, REG_R11) as nat) + b2n(res.0.flags.cf) + b2n(res.0.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R8) as nat)
            + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192()
            + (res.1 as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_43 = s0;
    // [43] off=182 (0x0b6) len=3: mov    rdx,r8
    lemma_decode_mov_rr64(code, 182, s_43.rip, REG_RDX, REG_R8);
    let s_44 = lemma_step_mov_rr64(code, code_base, exts[43], s_43, 3usize, REG_RDX, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_43, s_44, 0);
    // [44] off=185 (0x0b9) len=5: mulx   rcx,r15,rbp
    lemma_decode_mulx_rr64(code, 185, s_44.rip, REG_RCX, REG_R15, REG_RBP);
    let s_45 = lemma_step_mulx_rm64(code, code_base, exts[44], s_44, 5usize, REG_RCX, REG_R15, RegOrMem::Reg(REG_RBP), spec_reg64(s_44, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_44, s_45, 1);
    // [45] off=190 (0x0be) len=3: mov    rdx,r15
    lemma_decode_mov_rr64(code, 190, s_45.rip, REG_RDX, REG_R15);
    let s_46 = lemma_step_mov_rr64(code, code_base, exts[45], s_45, 3usize, REG_RDX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_45, s_46, 2);
    // [46] off=193 (0x0c1) len=3: xor    r15d,r15d
    lemma_decode_xor_rr32(code, 193, s_46.rip, REG_R15, REG_R15);
    let s_47 = lemma_step_alu_reg_dst(code, code_base, exts[46], s_46, 3usize, AluOp::Xor, Width::W32, true, REG_R15, Operand::Reg(REG_R15), spec_read_reg_concrete(s_46.regs, REG_R15, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_46, s_47, 3);
    lemma_mem_range_readable_subrange(s_47, m_ptr, 48, (m_ptr + 0u64) as u64, 8);
    // [47] off=196 (0x0c4) len=5: mulx   rcx,r15,QWORD PTR [rsi]
    lemma_decode_mulx_rm64_base_disp(code, 196, s_47.rip, REG_RCX, REG_R15, REG_RSI, 0i8, false);
    let s_48 = lemma_step_mulx_rm64(code, code_base, exts[47], s_47, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_47.mem, spec_reg64(s_47, REG_RSI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_47, REG_RSI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_47, s_48, 4);
    // [48] off=201 (0x0c9) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 201, s_48.rip, REG_R8, REG_R15);
    let s_49 = lemma_step_adcx_rr64(code, code_base, exts[48], s_48, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_48, s_49, 5);
    // [49] off=207 (0x0cf) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 207, s_49.rip, REG_R9, REG_RCX);
    let s_50 = lemma_step_adox_rr64(code, code_base, exts[49], s_49, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_49, s_50, 6);
    lemma_mem_range_readable_subrange(s_50, m_ptr, 48, (m_ptr + 8u64) as u64, 8);
    // [50] off=213 (0x0d5) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 213, s_50.rip, REG_RCX, REG_R15, REG_RSI, 8i8, true);
    let s_51 = lemma_step_mulx_rm64(code, code_base, exts[50], s_50, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_50.mem, spec_reg64(s_50, REG_RSI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_50, REG_RSI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_50, s_51, 7);
    // [51] off=219 (0x0db) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 219, s_51.rip, REG_R9, REG_R15);
    let s_52 = lemma_step_adcx_rr64(code, code_base, exts[51], s_51, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_51, s_52, 8);
    // [52] off=225 (0x0e1) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 225, s_52.rip, REG_R10, REG_RCX);
    let s_53 = lemma_step_adox_rr64(code, code_base, exts[52], s_52, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_52, s_53, 9);
    lemma_mem_range_readable_subrange(s_53, m_ptr, 48, (m_ptr + 16u64) as u64, 8);
    // [53] off=231 (0x0e7) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 231, s_53.rip, REG_RCX, REG_R15, REG_RSI, 16i8, true);
    let s_54 = lemma_step_mulx_rm64(code, code_base, exts[53], s_53, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_53.mem, spec_reg64(s_53, REG_RSI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_53, REG_RSI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_53, s_54, 10);
    // [54] off=237 (0x0ed) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 237, s_54.rip, REG_R10, REG_R15);
    let s_55 = lemma_step_adcx_rr64(code, code_base, exts[54], s_54, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_54, s_55, 11);
    // [55] off=243 (0x0f3) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 243, s_55.rip, REG_R11, REG_RCX);
    let s_56 = lemma_step_adox_rr64(code, code_base, exts[55], s_55, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 43, s0, s_55, s_56, 12);
    let u0 = spec_reg64(s0, REG_R8);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let q_u = spec_reg64(s_45, REG_R15);
    assert((q_u as nat) == ((u0 as nat) * (m0_inv as nat)) % p64()) by {
        lemma_p384_pow_rels();
        assert((q_u as nat) + (spec_reg64(s_45, REG_RCX) as nat) * p64() == (u0 as nat) * (m0_inv as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            spec_reg64(s_45, REG_RCX) as int,
            q_u as int,
            p64() as int,
        );
    };
    assert((spec_reg64(s_49, REG_R8) as nat) % p64()
        == ((u0 as nat) + (q_u as nat) * (spec_read_u64_mem(s0.mem, m_ptr) as nat)) % p64()) by {
        lemma_p384_pow_rels();
        let p0l = spec_reg64(s_48, REG_R15);
        let p0h = spec_reg64(s_48, REG_RCX);
        let m0_u = spec_read_u64_mem(s0.mem, m_ptr);
        assert((p0l as nat) + (p0h as nat) * p64() == (q_u as nat) * (m0_u as nat));
        assert((spec_reg64(s_49, REG_R8) as nat) + b2n(s_49.flags.cf) * p64()
            == (u0 as nat) + (p0l as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            b2n(s_49.flags.cf) as int, spec_reg64(s_49, REG_R8) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            p0h as int, p0l as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, (q_u as nat * m0_u as nat) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, p0l as int, p64() as int);
    };
    lemma_mul3_lo_eq(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        spec_reg64(s_48, REG_R15), spec_reg64(s_48, REG_RCX), spec_reg64(s_51, REG_R15), spec_reg64(s_51, REG_RCX), spec_reg64(s_54, REG_R15), spec_reg64(s_54, REG_RCX),
        spec_reg64(s_49, REG_R8), spec_reg64(s_52, REG_R9), spec_reg64(s_55, REG_R10),
        spec_reg64(s_50, REG_R9), spec_reg64(s_53, REG_R10), spec_reg64(s_56, REG_R11),
        b2n(s_49.flags.cf), b2n(s_50.flags.of),
        b2n(s_52.flags.cf), b2n(s_53.flags.of),
        b2n(s_55.flags.cf), b2n(s_56.flags.of),
    );
    (s_56, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulm_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(249u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 56, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(303u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        (spec_reg64(s, REG_R11) as nat)
            + (spec_reg64(s, REG_R12) as nat) * p64()
            + (spec_reg64(s, REG_R13) as nat) * p128()
            + ((spec_reg64(s, REG_R14) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R11) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R12) as nat) * p64()
            + (spec_reg64(s0, REG_R13) as nat) * p128()
            + (spec_reg64(s0, REG_R14) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_56 = s0;
    lemma_mem_range_readable_subrange(s_56, m_ptr, 48, (m_ptr + 24u64) as u64, 8);
    // [56] off=249 (0x0f9) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 249, s_56.rip, REG_RCX, REG_R15, REG_RSI, 24i8, true);
    let s_57 = lemma_step_mulx_rm64(code, code_base, exts[56], s_56, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_56.mem, spec_reg64(s_56, REG_RSI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_56, REG_RSI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_56, s_57, 0);
    // [57] off=255 (0x0ff) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 255, s_57.rip, REG_R11, REG_R15);
    let s_58 = lemma_step_adcx_rr64(code, code_base, exts[57], s_57, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_57, s_58, 1);
    // [58] off=261 (0x105) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 261, s_58.rip, REG_R12, REG_RCX);
    let s_59 = lemma_step_adox_rr64(code, code_base, exts[58], s_58, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_58, s_59, 2);
    lemma_mem_range_readable_subrange(s_59, m_ptr, 48, (m_ptr + 32u64) as u64, 8);
    // [59] off=267 (0x10b) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 267, s_59.rip, REG_RCX, REG_R15, REG_RSI, 32i8, true);
    let s_60 = lemma_step_mulx_rm64(code, code_base, exts[59], s_59, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_59.mem, spec_reg64(s_59, REG_RSI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_59, REG_RSI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_59, s_60, 3);
    // [60] off=273 (0x111) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 273, s_60.rip, REG_R12, REG_R15);
    let s_61 = lemma_step_adcx_rr64(code, code_base, exts[60], s_60, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_60, s_61, 4);
    // [61] off=279 (0x117) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 279, s_61.rip, REG_R13, REG_RCX);
    let s_62 = lemma_step_adox_rr64(code, code_base, exts[61], s_61, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_61, s_62, 5);
    lemma_mem_range_readable_subrange(s_62, m_ptr, 48, (m_ptr + 40u64) as u64, 8);
    // [62] off=285 (0x11d) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 285, s_62.rip, REG_RCX, REG_R15, REG_RSI, 40i8, true);
    let s_63 = lemma_step_mulx_rm64(code, code_base, exts[62], s_62, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_62.mem, spec_reg64(s_62, REG_RSI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_62, REG_RSI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_62, s_63, 6);
    // [63] off=291 (0x123) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 291, s_63.rip, REG_R13, REG_R15);
    let s_64 = lemma_step_adcx_rr64(code, code_base, exts[63], s_63, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_63, s_64, 7);
    // [64] off=297 (0x129) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 297, s_64.rip, REG_R14, REG_RCX);
    let s_65 = lemma_step_adox_rr64(code, code_base, exts[64], s_64, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 56, s0, s_64, s_65, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_57, REG_R15), spec_reg64(s_57, REG_RCX), spec_reg64(s_60, REG_R15), spec_reg64(s_60, REG_RCX), spec_reg64(s_63, REG_R15), spec_reg64(s_63, REG_RCX),
        spec_reg64(s_58, REG_R11), spec_reg64(s_61, REG_R12), spec_reg64(s_64, REG_R13),
        spec_reg64(s_59, REG_R12), spec_reg64(s_62, REG_R13), spec_reg64(s_65, REG_R14),
        b2n(s_58.flags.cf), b2n(s_59.flags.of),
        b2n(s_61.flags.cf), b2n(s_62.flags.of),
        b2n(s_64.flags.cf), b2n(s_65.flags.of),
    );
    s_65
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulm_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(303u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 65, s0, 5) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(330u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R8) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(res.0, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(res.0, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(res.0, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        (spec_reg64(res.0, REG_R14) as nat) + (spec_reg64(res.0, REG_RAX) as nat) * p64()
            + (res.1 + res.2) * p128()
        == (spec_reg64(s0, REG_R14) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p64(),
{
    let s_65 = s0;
    // [65] off=303 (0x12f) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 305, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 303, s_65.rip, REG_R15, 0x0u32);
    let s_66 = lemma_step_mov_ri(code, code_base, exts[65], s_65, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 65, s0, s_65, s_66, 0);
    // [66] off=309 (0x135) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 309, s_66.rip, REG_R14, REG_R15);
    let s_67 = lemma_step_adcx_rr64(code, code_base, exts[66], s_66, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 65, s0, s_66, s_67, 1);
    // [67] off=315 (0x13b) len=6: adox   rax,r15
    lemma_decode_adox_rr64(code, 315, s_67.rip, REG_RAX, REG_R15);
    let s_68 = lemma_step_adox_rr64(code, code_base, exts[67], s_67, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 65, s0, s_67, s_68, 2);
    // [68] off=321 (0x141) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 321, s_68.rip, REG_RAX, REG_R15);
    let s_69 = lemma_step_adcx_rr64(code, code_base, exts[68], s_68, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 65, s0, s_68, s_69, 3);
    // [69] off=327 (0x147) len=3: xor    r8,r8
    lemma_decode_alu_rr64(code, 327, s_69.rip, 0x31u8, AluOp::Xor, REG_R8, REG_R8);
    let s_70 = lemma_step_alu_reg_dst(code, code_base, exts[69], s_69, 3usize, AluOp::Xor, Width::W64, true, REG_R8, Operand::Reg(REG_R8), spec_reg64(s_69, REG_R8), None);
    lemma_exec_snoc(code, code_base, exts, 65, s0, s_69, s_70, 4);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_67, REG_R14), b2n(s_67.flags.cf),
        spec_reg64(s_68, REG_RAX), b2n(s_68.flags.of),
        spec_reg64(s_69, REG_RAX), b2n(s_69.flags.cf),
    );
    (s_70, b2n(s_68.flags.of), b2n(s_69.flags.cf))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulm_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(249u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 56, s0, 14) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(330u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R8) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(res.0, REG_R10) == spec_reg64(s0, REG_R10),
        (spec_reg64(res.0, REG_R11) as nat) + (spec_reg64(res.0, REG_R12) as nat) * p64()
            + (spec_reg64(res.0, REG_R13) as nat) * p128() + (spec_reg64(res.0, REG_R14) as nat) * p192()
            + (spec_reg64(res.0, REG_RAX) as nat) * p256() + (res.1 + res.2) * p320()
        == (spec_reg64(s0, REG_R11) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R12) as nat) * p64() + (spec_reg64(s0, REG_R13) as nat) * p128()
            + (spec_reg64(s0, REG_R14) as nat) * p192() + (spec_reg64(s0, REG_RAX) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r0_mulm_hi_a(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r0_mulm_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 56, s0, s1, s2, 9, 5);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R14) as nat) + (spec_reg64(s2, REG_RAX) as nat) * p64()
        + (of7 + cf8) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R14) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_RAX) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    (s2, of7, cf8)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r0_mulm(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(182u64),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat;
            let u = val8(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && u < p448() + ai * b
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 43, s0, 27) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(330u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R8) == 0u64 && !res.0.flags.cf && !res.0.flags.of,
        val7(spec_reg64(res.0, REG_R9), spec_reg64(res.0, REG_R10), spec_reg64(res.0, REG_R11), spec_reg64(res.0, REG_R12), spec_reg64(res.0, REG_R13), spec_reg64(res.0, REG_R14), spec_reg64(res.0, REG_RAX)) * p64() == val8(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX))
            + (res.1 as nat) * val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)),
{
    let (s1, q_u) = lemma_cios_r0_mulm_lo(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r0_mulm_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 43, s0, s1, s2, 13, 14);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64);
    let m0 = spec_read_u64_mem(s0.mem, m_ptr);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let u0 = spec_reg64(s0, REG_R8);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_mulm_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)), val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), ai_u, val8(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX)), q_u);
    lemma_mul3_pair_combine(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX),
        spec_reg64(s1, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX),
        spec_reg64(s1, REG_R11), b2n(s1.flags.cf), b2n(s1.flags.of),
        of7, cf8,
    );
    lemma_cios_low_zero_shift(
        spec_reg64(s1, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX),
        u0, q_u, m0, m0_inv,
    );
    (s2, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_round_0(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(48u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_RAX) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && (t_in * 1nat) % m == ((0nat) * b) % m
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 20, s0, 50) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(330u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == 0u64 && !s.flags.cf && !s.flags.of,
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_out = val7(spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX));
            ((b < m && val7(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14)) < 2 * m) ==> t_out < 2 * m) && (t_out * p64()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat)) * b) % m
        }),
{
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14));
    let s1 = lemma_cios_r0_mulb(code, code_base, exts, s0);
    let (s2, q) = lemma_cios_r0_mulm(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 20, s0, s1, s2, 23, 27);
    let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64);
    lemma_p384_pow_rels();
    lemma_cios_round_invariant(
        val7(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14)), ai, b, q, m,
        val7(spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX)),
        0nat, 1nat,
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulb_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(330u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        !s0.flags.cf && !s0.flags.of,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 70, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(387u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        (spec_reg64(s, REG_R9) as nat)
            + (spec_reg64(s, REG_R10) as nat) * p64()
            + (spec_reg64(s, REG_R11) as nat) * p128()
            + ((spec_reg64(s, REG_R12) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R9) as nat)
            + (spec_reg64(s0, REG_R10) as nat) * p64()
            + (spec_reg64(s0, REG_R11) as nat) * p128()
            + (spec_reg64(s0, REG_R12) as nat) * p192()
            + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RDI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_70 = s0;
    lemma_mem_range_readable_subrange(s_70, a_ptr, 48, (a_ptr + 8u64) as u64, 8);
    // [70] off=330 (0x14a) len=4: mov    rdx,QWORD PTR [rbx+0x8]
    lemma_decode_mov_rm64_base_disp(code, 330, s_70.rip, REG_RDX, REG_RBX, 8i8, true);
    let s_71 = lemma_step_mov_rm64(code, code_base, exts[70], s_70, 4usize, REG_RDX, MemAddr { base: Some(REG_RBX), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_70, REG_RBX).wrapping_add((8i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_70, s_71, 0);
    lemma_mem_range_readable_subrange(s_71, b_ptr, 48, (b_ptr + 0u64) as u64, 8);
    // [71] off=334 (0x14e) len=5: mulx   rcx,r15,QWORD PTR [rdi]
    lemma_decode_mulx_rm64_base_disp(code, 334, s_71.rip, REG_RCX, REG_R15, REG_RDI, 0i8, false);
    let s_72 = lemma_step_mulx_rm64(code, code_base, exts[71], s_71, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_71.mem, spec_reg64(s_71, REG_RDI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_71, REG_RDI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_71, s_72, 1);
    // [72] off=339 (0x153) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 339, s_72.rip, REG_R9, REG_R15);
    let s_73 = lemma_step_adcx_rr64(code, code_base, exts[72], s_72, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_72, s_73, 2);
    // [73] off=345 (0x159) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 345, s_73.rip, REG_R10, REG_RCX);
    let s_74 = lemma_step_adox_rr64(code, code_base, exts[73], s_73, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_73, s_74, 3);
    lemma_mem_range_readable_subrange(s_74, b_ptr, 48, (b_ptr + 8u64) as u64, 8);
    // [74] off=351 (0x15f) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 351, s_74.rip, REG_RCX, REG_R15, REG_RDI, 8i8, true);
    let s_75 = lemma_step_mulx_rm64(code, code_base, exts[74], s_74, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_74.mem, spec_reg64(s_74, REG_RDI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_74, REG_RDI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_74, s_75, 4);
    // [75] off=357 (0x165) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 357, s_75.rip, REG_R10, REG_R15);
    let s_76 = lemma_step_adcx_rr64(code, code_base, exts[75], s_75, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_75, s_76, 5);
    // [76] off=363 (0x16b) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 363, s_76.rip, REG_R11, REG_RCX);
    let s_77 = lemma_step_adox_rr64(code, code_base, exts[76], s_76, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_76, s_77, 6);
    lemma_mem_range_readable_subrange(s_77, b_ptr, 48, (b_ptr + 16u64) as u64, 8);
    // [77] off=369 (0x171) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 369, s_77.rip, REG_RCX, REG_R15, REG_RDI, 16i8, true);
    let s_78 = lemma_step_mulx_rm64(code, code_base, exts[77], s_77, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_77.mem, spec_reg64(s_77, REG_RDI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_77, REG_RDI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_77, s_78, 7);
    // [78] off=375 (0x177) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 375, s_78.rip, REG_R11, REG_R15);
    let s_79 = lemma_step_adcx_rr64(code, code_base, exts[78], s_78, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_78, s_79, 8);
    // [79] off=381 (0x17d) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 381, s_79.rip, REG_R12, REG_RCX);
    let s_80 = lemma_step_adox_rr64(code, code_base, exts[79], s_79, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 70, s0, s_79, s_80, 9);
    lemma_mul3_lo_eq(
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64),
        spec_read_u64_mem(s0.mem, b_ptr),
        spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        spec_reg64(s_72, REG_R15), spec_reg64(s_72, REG_RCX), spec_reg64(s_75, REG_R15), spec_reg64(s_75, REG_RCX), spec_reg64(s_78, REG_R15), spec_reg64(s_78, REG_RCX),
        spec_reg64(s_73, REG_R9), spec_reg64(s_76, REG_R10), spec_reg64(s_79, REG_R11),
        spec_reg64(s_74, REG_R10), spec_reg64(s_77, REG_R11), spec_reg64(s_80, REG_R12),
        b2n(s_73.flags.cf), b2n(s_74.flags.of),
        b2n(s_76.flags.cf), b2n(s_77.flags.of),
        b2n(s_79.flags.cf), b2n(s_80.flags.of),
    );
    s_80
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulb_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(387u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 80, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(441u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        (spec_reg64(s, REG_R12) as nat)
            + (spec_reg64(s, REG_R13) as nat) * p64()
            + (spec_reg64(s, REG_R14) as nat) * p128()
            + ((spec_reg64(s, REG_RAX) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R12) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R13) as nat) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p128()
            + (spec_reg64(s0, REG_RAX) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_80 = s0;
    lemma_mem_range_readable_subrange(s_80, b_ptr, 48, (b_ptr + 24u64) as u64, 8);
    // [80] off=387 (0x183) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 387, s_80.rip, REG_RCX, REG_R15, REG_RDI, 24i8, true);
    let s_81 = lemma_step_mulx_rm64(code, code_base, exts[80], s_80, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_80.mem, spec_reg64(s_80, REG_RDI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_80, REG_RDI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_80, s_81, 0);
    // [81] off=393 (0x189) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 393, s_81.rip, REG_R12, REG_R15);
    let s_82 = lemma_step_adcx_rr64(code, code_base, exts[81], s_81, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_81, s_82, 1);
    // [82] off=399 (0x18f) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 399, s_82.rip, REG_R13, REG_RCX);
    let s_83 = lemma_step_adox_rr64(code, code_base, exts[82], s_82, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_82, s_83, 2);
    lemma_mem_range_readable_subrange(s_83, b_ptr, 48, (b_ptr + 32u64) as u64, 8);
    // [83] off=405 (0x195) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 405, s_83.rip, REG_RCX, REG_R15, REG_RDI, 32i8, true);
    let s_84 = lemma_step_mulx_rm64(code, code_base, exts[83], s_83, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_83.mem, spec_reg64(s_83, REG_RDI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_83, REG_RDI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_83, s_84, 3);
    // [84] off=411 (0x19b) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 411, s_84.rip, REG_R13, REG_R15);
    let s_85 = lemma_step_adcx_rr64(code, code_base, exts[84], s_84, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_84, s_85, 4);
    // [85] off=417 (0x1a1) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 417, s_85.rip, REG_R14, REG_RCX);
    let s_86 = lemma_step_adox_rr64(code, code_base, exts[85], s_85, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_85, s_86, 5);
    lemma_mem_range_readable_subrange(s_86, b_ptr, 48, (b_ptr + 40u64) as u64, 8);
    // [86] off=423 (0x1a7) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 423, s_86.rip, REG_RCX, REG_R15, REG_RDI, 40i8, true);
    let s_87 = lemma_step_mulx_rm64(code, code_base, exts[86], s_86, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_86.mem, spec_reg64(s_86, REG_RDI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_86, REG_RDI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_86, s_87, 6);
    // [87] off=429 (0x1ad) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 429, s_87.rip, REG_R14, REG_R15);
    let s_88 = lemma_step_adcx_rr64(code, code_base, exts[87], s_87, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_87, s_88, 7);
    // [88] off=435 (0x1b3) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 435, s_88.rip, REG_RAX, REG_RCX);
    let s_89 = lemma_step_adox_rr64(code, code_base, exts[88], s_88, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 80, s0, s_88, s_89, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_81, REG_R15), spec_reg64(s_81, REG_RCX), spec_reg64(s_84, REG_R15), spec_reg64(s_84, REG_RCX), spec_reg64(s_87, REG_R15), spec_reg64(s_87, REG_RCX),
        spec_reg64(s_82, REG_R12), spec_reg64(s_85, REG_R13), spec_reg64(s_88, REG_R14),
        spec_reg64(s_83, REG_R13), spec_reg64(s_86, REG_R14), spec_reg64(s_89, REG_RAX),
        b2n(s_82.flags.cf), b2n(s_83.flags.of),
        b2n(s_85.flags.cf), b2n(s_86.flags.of),
        b2n(s_88.flags.cf), b2n(s_89.flags.of),
    );
    s_89
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulb_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(441u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 89, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(465u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        (spec_reg64(s, REG_RAX) as nat) + (spec_reg64(s, REG_R8) as nat) * p64()
            + (b2n(s.flags.of) + b2n(s.flags.cf)) * p128()
        == (spec_reg64(s0, REG_RAX) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R8) as nat) * p64(),
{
    let s_89 = s0;
    // [89] off=441 (0x1b9) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 443, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 441, s_89.rip, REG_R15, 0x0u32);
    let s_90 = lemma_step_mov_ri(code, code_base, exts[89], s_89, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 89, s0, s_89, s_90, 0);
    // [90] off=447 (0x1bf) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 447, s_90.rip, REG_RAX, REG_R15);
    let s_91 = lemma_step_adcx_rr64(code, code_base, exts[90], s_90, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 89, s0, s_90, s_91, 1);
    // [91] off=453 (0x1c5) len=6: adox   r8,r15
    lemma_decode_adox_rr64(code, 453, s_91.rip, REG_R8, REG_R15);
    let s_92 = lemma_step_adox_rr64(code, code_base, exts[91], s_91, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 89, s0, s_91, s_92, 2);
    // [92] off=459 (0x1cb) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 459, s_92.rip, REG_R8, REG_R15);
    let s_93 = lemma_step_adcx_rr64(code, code_base, exts[92], s_92, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 89, s0, s_92, s_93, 3);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_91, REG_RAX), b2n(s_91.flags.cf),
        spec_reg64(s_92, REG_R8), b2n(s_92.flags.of),
        spec_reg64(s_93, REG_R8), b2n(s_93.flags.cf),
    );
    s_93
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulb_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(387u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 80, s0, 13) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(465u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        (spec_reg64(s, REG_R12) as nat) + (spec_reg64(s, REG_R13) as nat) * p64()
            + (spec_reg64(s, REG_R14) as nat) * p128() + (spec_reg64(s, REG_RAX) as nat) * p192()
            + (spec_reg64(s, REG_R8) as nat) * p256() + (b2n(s.flags.of) + b2n(s.flags.cf)) * p320()
        == (spec_reg64(s0, REG_R12) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R13) as nat) * p64() + (spec_reg64(s0, REG_R14) as nat) * p128()
            + (spec_reg64(s0, REG_RAX) as nat) * p192() + (spec_reg64(s0, REG_R8) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r1_mulb_hi_a(code, code_base, exts, s0);
    let s2 = lemma_cios_r1_mulb_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 80, s0, s1, s2, 9, 4);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_RAX) as nat) + (spec_reg64(s2, REG_R8) as nat) * p64()
        + (b2n(s2.flags.of) + b2n(s2.flags.cf)) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_RAX) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R8) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulb(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(330u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R8) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX));
            m > 0
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 70, s0, 23) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(465u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        !s.flags.cf && !s.flags.of,
        ({
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat;
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX));
            val8(spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8)) == t_in + ai * b
        }),
{
    let s1 = lemma_cios_r1_mulb_lo(code, code_base, exts, s0);
    let s2 = lemma_cios_r1_mulb_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 70, s0, s1, s2, 10, 13);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX));
    lemma_p384_mulb_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), val7(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX)), ai_u);
    lemma_mul3_pair_combine(
        ai_u,
        spec_read_u64_mem(s0.mem, (b_ptr + 0u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8),
        spec_reg64(s1, REG_R12), b2n(s1.flags.cf), b2n(s1.flags.of),
        b2n(s2.flags.of), b2n(s2.flags.cf),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulm_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(465u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        (((spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64()) == 0 || true,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 93, s0, 13) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(532u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == res.1,
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(res.0, REG_R8) == spec_reg64(s0, REG_R8),
        (res.1 as nat) == ((spec_reg64(s0, REG_R9) as nat) * (spec_reg64(s0, REG_RBP) as nat)) % p64(),
        (spec_reg64(res.0, REG_R9) as nat) % p64() == ((spec_reg64(s0, REG_R9) as nat) + (res.1 as nat) * (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)) % p64(),
        (spec_reg64(res.0, REG_R9) as nat)
            + (spec_reg64(res.0, REG_R10) as nat) * p64()
            + (spec_reg64(res.0, REG_R11) as nat) * p128()
            + ((spec_reg64(res.0, REG_R12) as nat) + b2n(res.0.flags.cf) + b2n(res.0.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R9) as nat)
            + (spec_reg64(s0, REG_R10) as nat) * p64()
            + (spec_reg64(s0, REG_R11) as nat) * p128()
            + (spec_reg64(s0, REG_R12) as nat) * p192()
            + (res.1 as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_93 = s0;
    // [93] off=465 (0x1d1) len=3: mov    rdx,r9
    lemma_decode_mov_rr64(code, 465, s_93.rip, REG_RDX, REG_R9);
    let s_94 = lemma_step_mov_rr64(code, code_base, exts[93], s_93, 3usize, REG_RDX, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_93, s_94, 0);
    // [94] off=468 (0x1d4) len=5: mulx   rcx,r15,rbp
    lemma_decode_mulx_rr64(code, 468, s_94.rip, REG_RCX, REG_R15, REG_RBP);
    let s_95 = lemma_step_mulx_rm64(code, code_base, exts[94], s_94, 5usize, REG_RCX, REG_R15, RegOrMem::Reg(REG_RBP), spec_reg64(s_94, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_94, s_95, 1);
    // [95] off=473 (0x1d9) len=3: mov    rdx,r15
    lemma_decode_mov_rr64(code, 473, s_95.rip, REG_RDX, REG_R15);
    let s_96 = lemma_step_mov_rr64(code, code_base, exts[95], s_95, 3usize, REG_RDX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_95, s_96, 2);
    // [96] off=476 (0x1dc) len=3: xor    r15d,r15d
    lemma_decode_xor_rr32(code, 476, s_96.rip, REG_R15, REG_R15);
    let s_97 = lemma_step_alu_reg_dst(code, code_base, exts[96], s_96, 3usize, AluOp::Xor, Width::W32, true, REG_R15, Operand::Reg(REG_R15), spec_read_reg_concrete(s_96.regs, REG_R15, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_96, s_97, 3);
    lemma_mem_range_readable_subrange(s_97, m_ptr, 48, (m_ptr + 0u64) as u64, 8);
    // [97] off=479 (0x1df) len=5: mulx   rcx,r15,QWORD PTR [rsi]
    lemma_decode_mulx_rm64_base_disp(code, 479, s_97.rip, REG_RCX, REG_R15, REG_RSI, 0i8, false);
    let s_98 = lemma_step_mulx_rm64(code, code_base, exts[97], s_97, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_97.mem, spec_reg64(s_97, REG_RSI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_97, REG_RSI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_97, s_98, 4);
    // [98] off=484 (0x1e4) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 484, s_98.rip, REG_R9, REG_R15);
    let s_99 = lemma_step_adcx_rr64(code, code_base, exts[98], s_98, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_98, s_99, 5);
    // [99] off=490 (0x1ea) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 490, s_99.rip, REG_R10, REG_RCX);
    let s_100 = lemma_step_adox_rr64(code, code_base, exts[99], s_99, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_99, s_100, 6);
    lemma_mem_range_readable_subrange(s_100, m_ptr, 48, (m_ptr + 8u64) as u64, 8);
    // [100] off=496 (0x1f0) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 496, s_100.rip, REG_RCX, REG_R15, REG_RSI, 8i8, true);
    let s_101 = lemma_step_mulx_rm64(code, code_base, exts[100], s_100, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_100.mem, spec_reg64(s_100, REG_RSI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_100, REG_RSI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_100, s_101, 7);
    // [101] off=502 (0x1f6) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 502, s_101.rip, REG_R10, REG_R15);
    let s_102 = lemma_step_adcx_rr64(code, code_base, exts[101], s_101, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_101, s_102, 8);
    // [102] off=508 (0x1fc) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 508, s_102.rip, REG_R11, REG_RCX);
    let s_103 = lemma_step_adox_rr64(code, code_base, exts[102], s_102, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_102, s_103, 9);
    lemma_mem_range_readable_subrange(s_103, m_ptr, 48, (m_ptr + 16u64) as u64, 8);
    // [103] off=514 (0x202) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 514, s_103.rip, REG_RCX, REG_R15, REG_RSI, 16i8, true);
    let s_104 = lemma_step_mulx_rm64(code, code_base, exts[103], s_103, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_103.mem, spec_reg64(s_103, REG_RSI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_103, REG_RSI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_103, s_104, 10);
    // [104] off=520 (0x208) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 520, s_104.rip, REG_R11, REG_R15);
    let s_105 = lemma_step_adcx_rr64(code, code_base, exts[104], s_104, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_104, s_105, 11);
    // [105] off=526 (0x20e) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 526, s_105.rip, REG_R12, REG_RCX);
    let s_106 = lemma_step_adox_rr64(code, code_base, exts[105], s_105, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_105, s_106, 12);
    let u0 = spec_reg64(s0, REG_R9);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let q_u = spec_reg64(s_95, REG_R15);
    assert((q_u as nat) == ((u0 as nat) * (m0_inv as nat)) % p64()) by {
        lemma_p384_pow_rels();
        assert((q_u as nat) + (spec_reg64(s_95, REG_RCX) as nat) * p64() == (u0 as nat) * (m0_inv as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            spec_reg64(s_95, REG_RCX) as int,
            q_u as int,
            p64() as int,
        );
    };
    assert((spec_reg64(s_99, REG_R9) as nat) % p64()
        == ((u0 as nat) + (q_u as nat) * (spec_read_u64_mem(s0.mem, m_ptr) as nat)) % p64()) by {
        lemma_p384_pow_rels();
        let p0l = spec_reg64(s_98, REG_R15);
        let p0h = spec_reg64(s_98, REG_RCX);
        let m0_u = spec_read_u64_mem(s0.mem, m_ptr);
        assert((p0l as nat) + (p0h as nat) * p64() == (q_u as nat) * (m0_u as nat));
        assert((spec_reg64(s_99, REG_R9) as nat) + b2n(s_99.flags.cf) * p64()
            == (u0 as nat) + (p0l as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            b2n(s_99.flags.cf) as int, spec_reg64(s_99, REG_R9) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            p0h as int, p0l as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, (q_u as nat * m0_u as nat) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, p0l as int, p64() as int);
    };
    lemma_mul3_lo_eq(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        spec_reg64(s_98, REG_R15), spec_reg64(s_98, REG_RCX), spec_reg64(s_101, REG_R15), spec_reg64(s_101, REG_RCX), spec_reg64(s_104, REG_R15), spec_reg64(s_104, REG_RCX),
        spec_reg64(s_99, REG_R9), spec_reg64(s_102, REG_R10), spec_reg64(s_105, REG_R11),
        spec_reg64(s_100, REG_R10), spec_reg64(s_103, REG_R11), spec_reg64(s_106, REG_R12),
        b2n(s_99.flags.cf), b2n(s_100.flags.of),
        b2n(s_102.flags.cf), b2n(s_103.flags.of),
        b2n(s_105.flags.cf), b2n(s_106.flags.of),
    );
    (s_106, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulm_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(532u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 106, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(586u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        (spec_reg64(s, REG_R12) as nat)
            + (spec_reg64(s, REG_R13) as nat) * p64()
            + (spec_reg64(s, REG_R14) as nat) * p128()
            + ((spec_reg64(s, REG_RAX) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R12) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R13) as nat) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p128()
            + (spec_reg64(s0, REG_RAX) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_106 = s0;
    lemma_mem_range_readable_subrange(s_106, m_ptr, 48, (m_ptr + 24u64) as u64, 8);
    // [106] off=532 (0x214) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 532, s_106.rip, REG_RCX, REG_R15, REG_RSI, 24i8, true);
    let s_107 = lemma_step_mulx_rm64(code, code_base, exts[106], s_106, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_106.mem, spec_reg64(s_106, REG_RSI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_106, REG_RSI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_106, s_107, 0);
    // [107] off=538 (0x21a) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 538, s_107.rip, REG_R12, REG_R15);
    let s_108 = lemma_step_adcx_rr64(code, code_base, exts[107], s_107, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_107, s_108, 1);
    // [108] off=544 (0x220) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 544, s_108.rip, REG_R13, REG_RCX);
    let s_109 = lemma_step_adox_rr64(code, code_base, exts[108], s_108, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_108, s_109, 2);
    lemma_mem_range_readable_subrange(s_109, m_ptr, 48, (m_ptr + 32u64) as u64, 8);
    // [109] off=550 (0x226) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 550, s_109.rip, REG_RCX, REG_R15, REG_RSI, 32i8, true);
    let s_110 = lemma_step_mulx_rm64(code, code_base, exts[109], s_109, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_109.mem, spec_reg64(s_109, REG_RSI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_109, REG_RSI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_109, s_110, 3);
    // [110] off=556 (0x22c) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 556, s_110.rip, REG_R13, REG_R15);
    let s_111 = lemma_step_adcx_rr64(code, code_base, exts[110], s_110, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_110, s_111, 4);
    // [111] off=562 (0x232) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 562, s_111.rip, REG_R14, REG_RCX);
    let s_112 = lemma_step_adox_rr64(code, code_base, exts[111], s_111, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_111, s_112, 5);
    lemma_mem_range_readable_subrange(s_112, m_ptr, 48, (m_ptr + 40u64) as u64, 8);
    // [112] off=568 (0x238) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 568, s_112.rip, REG_RCX, REG_R15, REG_RSI, 40i8, true);
    let s_113 = lemma_step_mulx_rm64(code, code_base, exts[112], s_112, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_112.mem, spec_reg64(s_112, REG_RSI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_112, REG_RSI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_112, s_113, 6);
    // [113] off=574 (0x23e) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 574, s_113.rip, REG_R14, REG_R15);
    let s_114 = lemma_step_adcx_rr64(code, code_base, exts[113], s_113, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_113, s_114, 7);
    // [114] off=580 (0x244) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 580, s_114.rip, REG_RAX, REG_RCX);
    let s_115 = lemma_step_adox_rr64(code, code_base, exts[114], s_114, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 106, s0, s_114, s_115, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_107, REG_R15), spec_reg64(s_107, REG_RCX), spec_reg64(s_110, REG_R15), spec_reg64(s_110, REG_RCX), spec_reg64(s_113, REG_R15), spec_reg64(s_113, REG_RCX),
        spec_reg64(s_108, REG_R12), spec_reg64(s_111, REG_R13), spec_reg64(s_114, REG_R14),
        spec_reg64(s_109, REG_R13), spec_reg64(s_112, REG_R14), spec_reg64(s_115, REG_RAX),
        b2n(s_108.flags.cf), b2n(s_109.flags.of),
        b2n(s_111.flags.cf), b2n(s_112.flags.of),
        b2n(s_114.flags.cf), b2n(s_115.flags.of),
    );
    s_115
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulm_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(586u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 115, s0, 5) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(613u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R9) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(res.0, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(res.0, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        (spec_reg64(res.0, REG_RAX) as nat) + (spec_reg64(res.0, REG_R8) as nat) * p64()
            + (res.1 + res.2) * p128()
        == (spec_reg64(s0, REG_RAX) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R8) as nat) * p64(),
{
    let s_115 = s0;
    // [115] off=586 (0x24a) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 588, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 586, s_115.rip, REG_R15, 0x0u32);
    let s_116 = lemma_step_mov_ri(code, code_base, exts[115], s_115, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_115, s_116, 0);
    // [116] off=592 (0x250) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 592, s_116.rip, REG_RAX, REG_R15);
    let s_117 = lemma_step_adcx_rr64(code, code_base, exts[116], s_116, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_116, s_117, 1);
    // [117] off=598 (0x256) len=6: adox   r8,r15
    lemma_decode_adox_rr64(code, 598, s_117.rip, REG_R8, REG_R15);
    let s_118 = lemma_step_adox_rr64(code, code_base, exts[117], s_117, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_117, s_118, 2);
    // [118] off=604 (0x25c) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 604, s_118.rip, REG_R8, REG_R15);
    let s_119 = lemma_step_adcx_rr64(code, code_base, exts[118], s_118, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_118, s_119, 3);
    // [119] off=610 (0x262) len=3: xor    r9,r9
    lemma_decode_alu_rr64(code, 610, s_119.rip, 0x31u8, AluOp::Xor, REG_R9, REG_R9);
    let s_120 = lemma_step_alu_reg_dst(code, code_base, exts[119], s_119, 3usize, AluOp::Xor, Width::W64, true, REG_R9, Operand::Reg(REG_R9), spec_reg64(s_119, REG_R9), None);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_119, s_120, 4);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_117, REG_RAX), b2n(s_117.flags.cf),
        spec_reg64(s_118, REG_R8), b2n(s_118.flags.of),
        spec_reg64(s_119, REG_R8), b2n(s_119.flags.cf),
    );
    (s_120, b2n(s_118.flags.of), b2n(s_119.flags.cf))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulm_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(532u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 106, s0, 14) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(613u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R9) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(res.0, REG_R11) == spec_reg64(s0, REG_R11),
        (spec_reg64(res.0, REG_R12) as nat) + (spec_reg64(res.0, REG_R13) as nat) * p64()
            + (spec_reg64(res.0, REG_R14) as nat) * p128() + (spec_reg64(res.0, REG_RAX) as nat) * p192()
            + (spec_reg64(res.0, REG_R8) as nat) * p256() + (res.1 + res.2) * p320()
        == (spec_reg64(s0, REG_R12) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R13) as nat) * p64() + (spec_reg64(s0, REG_R14) as nat) * p128()
            + (spec_reg64(s0, REG_RAX) as nat) * p192() + (spec_reg64(s0, REG_R8) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r1_mulm_hi_a(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r1_mulm_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 106, s0, s1, s2, 9, 5);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_RAX) as nat) + (spec_reg64(s2, REG_R8) as nat) * p64()
        + (of7 + cf8) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_RAX) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R8) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    (s2, of7, cf8)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r1_mulm(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(465u64),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat;
            let u = val8(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && u < p448() + ai * b
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 93, s0, 27) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(613u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R9) == 0u64 && !res.0.flags.cf && !res.0.flags.of,
        val7(spec_reg64(res.0, REG_R10), spec_reg64(res.0, REG_R11), spec_reg64(res.0, REG_R12), spec_reg64(res.0, REG_R13), spec_reg64(res.0, REG_R14), spec_reg64(res.0, REG_RAX), spec_reg64(res.0, REG_R8)) * p64() == val8(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8))
            + (res.1 as nat) * val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)),
{
    let (s1, q_u) = lemma_cios_r1_mulm_lo(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r1_mulm_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 93, s0, s1, s2, 13, 14);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64);
    let m0 = spec_read_u64_mem(s0.mem, m_ptr);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let u0 = spec_reg64(s0, REG_R9);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_mulm_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)), val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), ai_u, val8(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8)), q_u);
    lemma_mul3_pair_combine(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        spec_reg64(s1, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8),
        spec_reg64(s1, REG_R12), b2n(s1.flags.cf), b2n(s1.flags.of),
        of7, cf8,
    );
    lemma_cios_low_zero_shift(
        spec_reg64(s1, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8),
        u0, q_u, m0, m0_inv,
    );
    (s2, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_round_1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(330u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R8) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && (t_in * p64()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat)) * b) % m
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 70, s0, 50) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(613u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R9) == 0u64 && !s.flags.cf && !s.flags.of,
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_out = val7(spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8));
            ((b < m && val7(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX)) < 2 * m) ==> t_out < 2 * m) && (t_out * p128()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64()) * b) % m
        }),
{
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX));
    let s1 = lemma_cios_r1_mulb(code, code_base, exts, s0);
    let (s2, q) = lemma_cios_r1_mulm(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 70, s0, s1, s2, 23, 27);
    let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64);
    lemma_p384_pow_rels();
    lemma_cios_round_invariant(
        val7(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX)), ai, b, q, m,
        val7(spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8)),
        (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat), p64(),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulb_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(613u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        !s0.flags.cf && !s0.flags.of,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 120, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(670u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        (spec_reg64(s, REG_R10) as nat)
            + (spec_reg64(s, REG_R11) as nat) * p64()
            + (spec_reg64(s, REG_R12) as nat) * p128()
            + ((spec_reg64(s, REG_R13) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R10) as nat)
            + (spec_reg64(s0, REG_R11) as nat) * p64()
            + (spec_reg64(s0, REG_R12) as nat) * p128()
            + (spec_reg64(s0, REG_R13) as nat) * p192()
            + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RDI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_120 = s0;
    lemma_mem_range_readable_subrange(s_120, a_ptr, 48, (a_ptr + 16u64) as u64, 8);
    // [120] off=613 (0x265) len=4: mov    rdx,QWORD PTR [rbx+0x10]
    lemma_decode_mov_rm64_base_disp(code, 613, s_120.rip, REG_RDX, REG_RBX, 16i8, true);
    let s_121 = lemma_step_mov_rm64(code, code_base, exts[120], s_120, 4usize, REG_RDX, MemAddr { base: Some(REG_RBX), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_120, REG_RBX).wrapping_add((16i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_120, s_121, 0);
    lemma_mem_range_readable_subrange(s_121, b_ptr, 48, (b_ptr + 0u64) as u64, 8);
    // [121] off=617 (0x269) len=5: mulx   rcx,r15,QWORD PTR [rdi]
    lemma_decode_mulx_rm64_base_disp(code, 617, s_121.rip, REG_RCX, REG_R15, REG_RDI, 0i8, false);
    let s_122 = lemma_step_mulx_rm64(code, code_base, exts[121], s_121, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_121.mem, spec_reg64(s_121, REG_RDI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_121, REG_RDI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_121, s_122, 1);
    // [122] off=622 (0x26e) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 622, s_122.rip, REG_R10, REG_R15);
    let s_123 = lemma_step_adcx_rr64(code, code_base, exts[122], s_122, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_122, s_123, 2);
    // [123] off=628 (0x274) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 628, s_123.rip, REG_R11, REG_RCX);
    let s_124 = lemma_step_adox_rr64(code, code_base, exts[123], s_123, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_123, s_124, 3);
    lemma_mem_range_readable_subrange(s_124, b_ptr, 48, (b_ptr + 8u64) as u64, 8);
    // [124] off=634 (0x27a) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 634, s_124.rip, REG_RCX, REG_R15, REG_RDI, 8i8, true);
    let s_125 = lemma_step_mulx_rm64(code, code_base, exts[124], s_124, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_124.mem, spec_reg64(s_124, REG_RDI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_124, REG_RDI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_124, s_125, 4);
    // [125] off=640 (0x280) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 640, s_125.rip, REG_R11, REG_R15);
    let s_126 = lemma_step_adcx_rr64(code, code_base, exts[125], s_125, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_125, s_126, 5);
    // [126] off=646 (0x286) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 646, s_126.rip, REG_R12, REG_RCX);
    let s_127 = lemma_step_adox_rr64(code, code_base, exts[126], s_126, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_126, s_127, 6);
    lemma_mem_range_readable_subrange(s_127, b_ptr, 48, (b_ptr + 16u64) as u64, 8);
    // [127] off=652 (0x28c) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 652, s_127.rip, REG_RCX, REG_R15, REG_RDI, 16i8, true);
    let s_128 = lemma_step_mulx_rm64(code, code_base, exts[127], s_127, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_127.mem, spec_reg64(s_127, REG_RDI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_127, REG_RDI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_127, s_128, 7);
    // [128] off=658 (0x292) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 658, s_128.rip, REG_R12, REG_R15);
    let s_129 = lemma_step_adcx_rr64(code, code_base, exts[128], s_128, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_128, s_129, 8);
    // [129] off=664 (0x298) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 664, s_129.rip, REG_R13, REG_RCX);
    let s_130 = lemma_step_adox_rr64(code, code_base, exts[129], s_129, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 120, s0, s_129, s_130, 9);
    lemma_mul3_lo_eq(
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64),
        spec_read_u64_mem(s0.mem, b_ptr),
        spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13),
        spec_reg64(s_122, REG_R15), spec_reg64(s_122, REG_RCX), spec_reg64(s_125, REG_R15), spec_reg64(s_125, REG_RCX), spec_reg64(s_128, REG_R15), spec_reg64(s_128, REG_RCX),
        spec_reg64(s_123, REG_R10), spec_reg64(s_126, REG_R11), spec_reg64(s_129, REG_R12),
        spec_reg64(s_124, REG_R11), spec_reg64(s_127, REG_R12), spec_reg64(s_130, REG_R13),
        b2n(s_123.flags.cf), b2n(s_124.flags.of),
        b2n(s_126.flags.cf), b2n(s_127.flags.of),
        b2n(s_129.flags.cf), b2n(s_130.flags.of),
    );
    s_130
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulb_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(670u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 130, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(724u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        (spec_reg64(s, REG_R13) as nat)
            + (spec_reg64(s, REG_R14) as nat) * p64()
            + (spec_reg64(s, REG_RAX) as nat) * p128()
            + ((spec_reg64(s, REG_R8) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R13) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p128()
            + (spec_reg64(s0, REG_R8) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_130 = s0;
    lemma_mem_range_readable_subrange(s_130, b_ptr, 48, (b_ptr + 24u64) as u64, 8);
    // [130] off=670 (0x29e) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 670, s_130.rip, REG_RCX, REG_R15, REG_RDI, 24i8, true);
    let s_131 = lemma_step_mulx_rm64(code, code_base, exts[130], s_130, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_130.mem, spec_reg64(s_130, REG_RDI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_130, REG_RDI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_130, s_131, 0);
    // [131] off=676 (0x2a4) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 676, s_131.rip, REG_R13, REG_R15);
    let s_132 = lemma_step_adcx_rr64(code, code_base, exts[131], s_131, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_131, s_132, 1);
    // [132] off=682 (0x2aa) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 682, s_132.rip, REG_R14, REG_RCX);
    let s_133 = lemma_step_adox_rr64(code, code_base, exts[132], s_132, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_132, s_133, 2);
    lemma_mem_range_readable_subrange(s_133, b_ptr, 48, (b_ptr + 32u64) as u64, 8);
    // [133] off=688 (0x2b0) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 688, s_133.rip, REG_RCX, REG_R15, REG_RDI, 32i8, true);
    let s_134 = lemma_step_mulx_rm64(code, code_base, exts[133], s_133, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_133.mem, spec_reg64(s_133, REG_RDI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_133, REG_RDI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_133, s_134, 3);
    // [134] off=694 (0x2b6) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 694, s_134.rip, REG_R14, REG_R15);
    let s_135 = lemma_step_adcx_rr64(code, code_base, exts[134], s_134, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_134, s_135, 4);
    // [135] off=700 (0x2bc) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 700, s_135.rip, REG_RAX, REG_RCX);
    let s_136 = lemma_step_adox_rr64(code, code_base, exts[135], s_135, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_135, s_136, 5);
    lemma_mem_range_readable_subrange(s_136, b_ptr, 48, (b_ptr + 40u64) as u64, 8);
    // [136] off=706 (0x2c2) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 706, s_136.rip, REG_RCX, REG_R15, REG_RDI, 40i8, true);
    let s_137 = lemma_step_mulx_rm64(code, code_base, exts[136], s_136, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_136.mem, spec_reg64(s_136, REG_RDI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_136, REG_RDI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_136, s_137, 6);
    // [137] off=712 (0x2c8) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 712, s_137.rip, REG_RAX, REG_R15);
    let s_138 = lemma_step_adcx_rr64(code, code_base, exts[137], s_137, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_137, s_138, 7);
    // [138] off=718 (0x2ce) len=6: adox   r8,rcx
    lemma_decode_adox_rr64(code, 718, s_138.rip, REG_R8, REG_RCX);
    let s_139 = lemma_step_adox_rr64(code, code_base, exts[138], s_138, 6usize, REG_R8, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 130, s0, s_138, s_139, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_131, REG_R15), spec_reg64(s_131, REG_RCX), spec_reg64(s_134, REG_R15), spec_reg64(s_134, REG_RCX), spec_reg64(s_137, REG_R15), spec_reg64(s_137, REG_RCX),
        spec_reg64(s_132, REG_R13), spec_reg64(s_135, REG_R14), spec_reg64(s_138, REG_RAX),
        spec_reg64(s_133, REG_R14), spec_reg64(s_136, REG_RAX), spec_reg64(s_139, REG_R8),
        b2n(s_132.flags.cf), b2n(s_133.flags.of),
        b2n(s_135.flags.cf), b2n(s_136.flags.of),
        b2n(s_138.flags.cf), b2n(s_139.flags.of),
    );
    s_139
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulb_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(724u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 139, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(748u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        (spec_reg64(s, REG_R8) as nat) + (spec_reg64(s, REG_R9) as nat) * p64()
            + (b2n(s.flags.of) + b2n(s.flags.cf)) * p128()
        == (spec_reg64(s0, REG_R8) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R9) as nat) * p64(),
{
    let s_139 = s0;
    // [139] off=724 (0x2d4) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 726, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 724, s_139.rip, REG_R15, 0x0u32);
    let s_140 = lemma_step_mov_ri(code, code_base, exts[139], s_139, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 139, s0, s_139, s_140, 0);
    // [140] off=730 (0x2da) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 730, s_140.rip, REG_R8, REG_R15);
    let s_141 = lemma_step_adcx_rr64(code, code_base, exts[140], s_140, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 139, s0, s_140, s_141, 1);
    // [141] off=736 (0x2e0) len=6: adox   r9,r15
    lemma_decode_adox_rr64(code, 736, s_141.rip, REG_R9, REG_R15);
    let s_142 = lemma_step_adox_rr64(code, code_base, exts[141], s_141, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 139, s0, s_141, s_142, 2);
    // [142] off=742 (0x2e6) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 742, s_142.rip, REG_R9, REG_R15);
    let s_143 = lemma_step_adcx_rr64(code, code_base, exts[142], s_142, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 139, s0, s_142, s_143, 3);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_141, REG_R8), b2n(s_141.flags.cf),
        spec_reg64(s_142, REG_R9), b2n(s_142.flags.of),
        spec_reg64(s_143, REG_R9), b2n(s_143.flags.cf),
    );
    s_143
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulb_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(670u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 130, s0, 13) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(748u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        (spec_reg64(s, REG_R13) as nat) + (spec_reg64(s, REG_R14) as nat) * p64()
            + (spec_reg64(s, REG_RAX) as nat) * p128() + (spec_reg64(s, REG_R8) as nat) * p192()
            + (spec_reg64(s, REG_R9) as nat) * p256() + (b2n(s.flags.of) + b2n(s.flags.cf)) * p320()
        == (spec_reg64(s0, REG_R13) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p64() + (spec_reg64(s0, REG_RAX) as nat) * p128()
            + (spec_reg64(s0, REG_R8) as nat) * p192() + (spec_reg64(s0, REG_R9) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r2_mulb_hi_a(code, code_base, exts, s0);
    let s2 = lemma_cios_r2_mulb_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 130, s0, s1, s2, 9, 4);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R8) as nat) + (spec_reg64(s2, REG_R9) as nat) * p64()
        + (b2n(s2.flags.of) + b2n(s2.flags.cf)) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R8) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R9) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulb(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(613u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R9) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8));
            m > 0
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 120, s0, 23) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(748u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        !s.flags.cf && !s.flags.of,
        ({
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat;
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8));
            val8(spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8), spec_reg64(s, REG_R9)) == t_in + ai * b
        }),
{
    let s1 = lemma_cios_r2_mulb_lo(code, code_base, exts, s0);
    let s2 = lemma_cios_r2_mulb_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 120, s0, s1, s2, 10, 13);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8));
    lemma_p384_mulb_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), val7(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8)), ai_u);
    lemma_mul3_pair_combine(
        ai_u,
        spec_read_u64_mem(s0.mem, (b_ptr + 0u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9),
        spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9),
        spec_reg64(s1, REG_R13), b2n(s1.flags.cf), b2n(s1.flags.of),
        b2n(s2.flags.of), b2n(s2.flags.cf),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulm_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(748u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        (((spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64()) == 0 || true,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 143, s0, 13) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(815u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == res.1,
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(res.0, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        (res.1 as nat) == ((spec_reg64(s0, REG_R10) as nat) * (spec_reg64(s0, REG_RBP) as nat)) % p64(),
        (spec_reg64(res.0, REG_R10) as nat) % p64() == ((spec_reg64(s0, REG_R10) as nat) + (res.1 as nat) * (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)) % p64(),
        (spec_reg64(res.0, REG_R10) as nat)
            + (spec_reg64(res.0, REG_R11) as nat) * p64()
            + (spec_reg64(res.0, REG_R12) as nat) * p128()
            + ((spec_reg64(res.0, REG_R13) as nat) + b2n(res.0.flags.cf) + b2n(res.0.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R10) as nat)
            + (spec_reg64(s0, REG_R11) as nat) * p64()
            + (spec_reg64(s0, REG_R12) as nat) * p128()
            + (spec_reg64(s0, REG_R13) as nat) * p192()
            + (res.1 as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_143 = s0;
    // [143] off=748 (0x2ec) len=3: mov    rdx,r10
    lemma_decode_mov_rr64(code, 748, s_143.rip, REG_RDX, REG_R10);
    let s_144 = lemma_step_mov_rr64(code, code_base, exts[143], s_143, 3usize, REG_RDX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_143, s_144, 0);
    // [144] off=751 (0x2ef) len=5: mulx   rcx,r15,rbp
    lemma_decode_mulx_rr64(code, 751, s_144.rip, REG_RCX, REG_R15, REG_RBP);
    let s_145 = lemma_step_mulx_rm64(code, code_base, exts[144], s_144, 5usize, REG_RCX, REG_R15, RegOrMem::Reg(REG_RBP), spec_reg64(s_144, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_144, s_145, 1);
    // [145] off=756 (0x2f4) len=3: mov    rdx,r15
    lemma_decode_mov_rr64(code, 756, s_145.rip, REG_RDX, REG_R15);
    let s_146 = lemma_step_mov_rr64(code, code_base, exts[145], s_145, 3usize, REG_RDX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_145, s_146, 2);
    // [146] off=759 (0x2f7) len=3: xor    r15d,r15d
    lemma_decode_xor_rr32(code, 759, s_146.rip, REG_R15, REG_R15);
    let s_147 = lemma_step_alu_reg_dst(code, code_base, exts[146], s_146, 3usize, AluOp::Xor, Width::W32, true, REG_R15, Operand::Reg(REG_R15), spec_read_reg_concrete(s_146.regs, REG_R15, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_146, s_147, 3);
    lemma_mem_range_readable_subrange(s_147, m_ptr, 48, (m_ptr + 0u64) as u64, 8);
    // [147] off=762 (0x2fa) len=5: mulx   rcx,r15,QWORD PTR [rsi]
    lemma_decode_mulx_rm64_base_disp(code, 762, s_147.rip, REG_RCX, REG_R15, REG_RSI, 0i8, false);
    let s_148 = lemma_step_mulx_rm64(code, code_base, exts[147], s_147, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_147.mem, spec_reg64(s_147, REG_RSI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_147, REG_RSI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_147, s_148, 4);
    // [148] off=767 (0x2ff) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 767, s_148.rip, REG_R10, REG_R15);
    let s_149 = lemma_step_adcx_rr64(code, code_base, exts[148], s_148, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_148, s_149, 5);
    // [149] off=773 (0x305) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 773, s_149.rip, REG_R11, REG_RCX);
    let s_150 = lemma_step_adox_rr64(code, code_base, exts[149], s_149, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_149, s_150, 6);
    lemma_mem_range_readable_subrange(s_150, m_ptr, 48, (m_ptr + 8u64) as u64, 8);
    // [150] off=779 (0x30b) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 779, s_150.rip, REG_RCX, REG_R15, REG_RSI, 8i8, true);
    let s_151 = lemma_step_mulx_rm64(code, code_base, exts[150], s_150, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_150.mem, spec_reg64(s_150, REG_RSI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_150, REG_RSI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_150, s_151, 7);
    // [151] off=785 (0x311) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 785, s_151.rip, REG_R11, REG_R15);
    let s_152 = lemma_step_adcx_rr64(code, code_base, exts[151], s_151, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_151, s_152, 8);
    // [152] off=791 (0x317) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 791, s_152.rip, REG_R12, REG_RCX);
    let s_153 = lemma_step_adox_rr64(code, code_base, exts[152], s_152, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_152, s_153, 9);
    lemma_mem_range_readable_subrange(s_153, m_ptr, 48, (m_ptr + 16u64) as u64, 8);
    // [153] off=797 (0x31d) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 797, s_153.rip, REG_RCX, REG_R15, REG_RSI, 16i8, true);
    let s_154 = lemma_step_mulx_rm64(code, code_base, exts[153], s_153, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_153.mem, spec_reg64(s_153, REG_RSI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_153, REG_RSI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_153, s_154, 10);
    // [154] off=803 (0x323) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 803, s_154.rip, REG_R12, REG_R15);
    let s_155 = lemma_step_adcx_rr64(code, code_base, exts[154], s_154, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_154, s_155, 11);
    // [155] off=809 (0x329) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 809, s_155.rip, REG_R13, REG_RCX);
    let s_156 = lemma_step_adox_rr64(code, code_base, exts[155], s_155, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 143, s0, s_155, s_156, 12);
    let u0 = spec_reg64(s0, REG_R10);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let q_u = spec_reg64(s_145, REG_R15);
    assert((q_u as nat) == ((u0 as nat) * (m0_inv as nat)) % p64()) by {
        lemma_p384_pow_rels();
        assert((q_u as nat) + (spec_reg64(s_145, REG_RCX) as nat) * p64() == (u0 as nat) * (m0_inv as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            spec_reg64(s_145, REG_RCX) as int,
            q_u as int,
            p64() as int,
        );
    };
    assert((spec_reg64(s_149, REG_R10) as nat) % p64()
        == ((u0 as nat) + (q_u as nat) * (spec_read_u64_mem(s0.mem, m_ptr) as nat)) % p64()) by {
        lemma_p384_pow_rels();
        let p0l = spec_reg64(s_148, REG_R15);
        let p0h = spec_reg64(s_148, REG_RCX);
        let m0_u = spec_read_u64_mem(s0.mem, m_ptr);
        assert((p0l as nat) + (p0h as nat) * p64() == (q_u as nat) * (m0_u as nat));
        assert((spec_reg64(s_149, REG_R10) as nat) + b2n(s_149.flags.cf) * p64()
            == (u0 as nat) + (p0l as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            b2n(s_149.flags.cf) as int, spec_reg64(s_149, REG_R10) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            p0h as int, p0l as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, (q_u as nat * m0_u as nat) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, p0l as int, p64() as int);
    };
    lemma_mul3_lo_eq(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13),
        spec_reg64(s_148, REG_R15), spec_reg64(s_148, REG_RCX), spec_reg64(s_151, REG_R15), spec_reg64(s_151, REG_RCX), spec_reg64(s_154, REG_R15), spec_reg64(s_154, REG_RCX),
        spec_reg64(s_149, REG_R10), spec_reg64(s_152, REG_R11), spec_reg64(s_155, REG_R12),
        spec_reg64(s_150, REG_R11), spec_reg64(s_153, REG_R12), spec_reg64(s_156, REG_R13),
        b2n(s_149.flags.cf), b2n(s_150.flags.of),
        b2n(s_152.flags.cf), b2n(s_153.flags.of),
        b2n(s_155.flags.cf), b2n(s_156.flags.of),
    );
    (s_156, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulm_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(815u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 156, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(869u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        (spec_reg64(s, REG_R13) as nat)
            + (spec_reg64(s, REG_R14) as nat) * p64()
            + (spec_reg64(s, REG_RAX) as nat) * p128()
            + ((spec_reg64(s, REG_R8) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R13) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p128()
            + (spec_reg64(s0, REG_R8) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_156 = s0;
    lemma_mem_range_readable_subrange(s_156, m_ptr, 48, (m_ptr + 24u64) as u64, 8);
    // [156] off=815 (0x32f) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 815, s_156.rip, REG_RCX, REG_R15, REG_RSI, 24i8, true);
    let s_157 = lemma_step_mulx_rm64(code, code_base, exts[156], s_156, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_156.mem, spec_reg64(s_156, REG_RSI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_156, REG_RSI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_156, s_157, 0);
    // [157] off=821 (0x335) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 821, s_157.rip, REG_R13, REG_R15);
    let s_158 = lemma_step_adcx_rr64(code, code_base, exts[157], s_157, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_157, s_158, 1);
    // [158] off=827 (0x33b) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 827, s_158.rip, REG_R14, REG_RCX);
    let s_159 = lemma_step_adox_rr64(code, code_base, exts[158], s_158, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_158, s_159, 2);
    lemma_mem_range_readable_subrange(s_159, m_ptr, 48, (m_ptr + 32u64) as u64, 8);
    // [159] off=833 (0x341) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 833, s_159.rip, REG_RCX, REG_R15, REG_RSI, 32i8, true);
    let s_160 = lemma_step_mulx_rm64(code, code_base, exts[159], s_159, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_159.mem, spec_reg64(s_159, REG_RSI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_159, REG_RSI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_159, s_160, 3);
    // [160] off=839 (0x347) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 839, s_160.rip, REG_R14, REG_R15);
    let s_161 = lemma_step_adcx_rr64(code, code_base, exts[160], s_160, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_160, s_161, 4);
    // [161] off=845 (0x34d) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 845, s_161.rip, REG_RAX, REG_RCX);
    let s_162 = lemma_step_adox_rr64(code, code_base, exts[161], s_161, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_161, s_162, 5);
    lemma_mem_range_readable_subrange(s_162, m_ptr, 48, (m_ptr + 40u64) as u64, 8);
    // [162] off=851 (0x353) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 851, s_162.rip, REG_RCX, REG_R15, REG_RSI, 40i8, true);
    let s_163 = lemma_step_mulx_rm64(code, code_base, exts[162], s_162, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_162.mem, spec_reg64(s_162, REG_RSI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_162, REG_RSI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_162, s_163, 6);
    // [163] off=857 (0x359) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 857, s_163.rip, REG_RAX, REG_R15);
    let s_164 = lemma_step_adcx_rr64(code, code_base, exts[163], s_163, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_163, s_164, 7);
    // [164] off=863 (0x35f) len=6: adox   r8,rcx
    lemma_decode_adox_rr64(code, 863, s_164.rip, REG_R8, REG_RCX);
    let s_165 = lemma_step_adox_rr64(code, code_base, exts[164], s_164, 6usize, REG_R8, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 156, s0, s_164, s_165, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_157, REG_R15), spec_reg64(s_157, REG_RCX), spec_reg64(s_160, REG_R15), spec_reg64(s_160, REG_RCX), spec_reg64(s_163, REG_R15), spec_reg64(s_163, REG_RCX),
        spec_reg64(s_158, REG_R13), spec_reg64(s_161, REG_R14), spec_reg64(s_164, REG_RAX),
        spec_reg64(s_159, REG_R14), spec_reg64(s_162, REG_RAX), spec_reg64(s_165, REG_R8),
        b2n(s_158.flags.cf), b2n(s_159.flags.of),
        b2n(s_161.flags.cf), b2n(s_162.flags.of),
        b2n(s_164.flags.cf), b2n(s_165.flags.of),
    );
    s_165
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulm_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(869u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 165, s0, 5) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(896u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R10) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(res.0, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        (spec_reg64(res.0, REG_R8) as nat) + (spec_reg64(res.0, REG_R9) as nat) * p64()
            + (res.1 + res.2) * p128()
        == (spec_reg64(s0, REG_R8) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R9) as nat) * p64(),
{
    let s_165 = s0;
    // [165] off=869 (0x365) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 871, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 869, s_165.rip, REG_R15, 0x0u32);
    let s_166 = lemma_step_mov_ri(code, code_base, exts[165], s_165, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 165, s0, s_165, s_166, 0);
    // [166] off=875 (0x36b) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 875, s_166.rip, REG_R8, REG_R15);
    let s_167 = lemma_step_adcx_rr64(code, code_base, exts[166], s_166, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 165, s0, s_166, s_167, 1);
    // [167] off=881 (0x371) len=6: adox   r9,r15
    lemma_decode_adox_rr64(code, 881, s_167.rip, REG_R9, REG_R15);
    let s_168 = lemma_step_adox_rr64(code, code_base, exts[167], s_167, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 165, s0, s_167, s_168, 2);
    // [168] off=887 (0x377) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 887, s_168.rip, REG_R9, REG_R15);
    let s_169 = lemma_step_adcx_rr64(code, code_base, exts[168], s_168, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 165, s0, s_168, s_169, 3);
    // [169] off=893 (0x37d) len=3: xor    r10,r10
    lemma_decode_alu_rr64(code, 893, s_169.rip, 0x31u8, AluOp::Xor, REG_R10, REG_R10);
    let s_170 = lemma_step_alu_reg_dst(code, code_base, exts[169], s_169, 3usize, AluOp::Xor, Width::W64, true, REG_R10, Operand::Reg(REG_R10), spec_reg64(s_169, REG_R10), None);
    lemma_exec_snoc(code, code_base, exts, 165, s0, s_169, s_170, 4);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_167, REG_R8), b2n(s_167.flags.cf),
        spec_reg64(s_168, REG_R9), b2n(s_168.flags.of),
        spec_reg64(s_169, REG_R9), b2n(s_169.flags.cf),
    );
    (s_170, b2n(s_168.flags.of), b2n(s_169.flags.cf))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulm_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(815u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 156, s0, 14) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(896u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R10) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(res.0, REG_R12) == spec_reg64(s0, REG_R12),
        (spec_reg64(res.0, REG_R13) as nat) + (spec_reg64(res.0, REG_R14) as nat) * p64()
            + (spec_reg64(res.0, REG_RAX) as nat) * p128() + (spec_reg64(res.0, REG_R8) as nat) * p192()
            + (spec_reg64(res.0, REG_R9) as nat) * p256() + (res.1 + res.2) * p320()
        == (spec_reg64(s0, REG_R13) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p64() + (spec_reg64(s0, REG_RAX) as nat) * p128()
            + (spec_reg64(s0, REG_R8) as nat) * p192() + (spec_reg64(s0, REG_R9) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r2_mulm_hi_a(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r2_mulm_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 156, s0, s1, s2, 9, 5);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R8) as nat) + (spec_reg64(s2, REG_R9) as nat) * p64()
        + (of7 + cf8) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R8) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R9) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    (s2, of7, cf8)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r2_mulm(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(748u64),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat;
            let u = val8(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && u < p448() + ai * b
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 143, s0, 27) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(896u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R10) == 0u64 && !res.0.flags.cf && !res.0.flags.of,
        val7(spec_reg64(res.0, REG_R11), spec_reg64(res.0, REG_R12), spec_reg64(res.0, REG_R13), spec_reg64(res.0, REG_R14), spec_reg64(res.0, REG_RAX), spec_reg64(res.0, REG_R8), spec_reg64(res.0, REG_R9)) * p64() == val8(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9))
            + (res.1 as nat) * val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)),
{
    let (s1, q_u) = lemma_cios_r2_mulm_lo(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r2_mulm_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 143, s0, s1, s2, 13, 14);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64);
    let m0 = spec_read_u64_mem(s0.mem, m_ptr);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let u0 = spec_reg64(s0, REG_R10);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_mulm_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)), val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), ai_u, val8(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9)), q_u);
    lemma_mul3_pair_combine(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9),
        spec_reg64(s1, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9),
        spec_reg64(s1, REG_R13), b2n(s1.flags.cf), b2n(s1.flags.of),
        of7, cf8,
    );
    lemma_cios_low_zero_shift(
        spec_reg64(s1, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9),
        u0, q_u, m0, m0_inv,
    );
    (s2, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_round_2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(613u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R9) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && (t_in * p128()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64()) * b) % m
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 120, s0, 50) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(896u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R10) == 0u64 && !s.flags.cf && !s.flags.of,
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_out = val7(spec_reg64(s, REG_R11), spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8), spec_reg64(s, REG_R9));
            ((b < m && val7(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8)) < 2 * m) ==> t_out < 2 * m) && (t_out * p192()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128()) * b) % m
        }),
{
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8));
    let s1 = lemma_cios_r2_mulb(code, code_base, exts, s0);
    let (s2, q) = lemma_cios_r2_mulm(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 120, s0, s1, s2, 23, 27);
    let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64);
    lemma_p384_pow_rels();
    lemma_cios_round_invariant(
        val7(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8)), ai, b, q, m,
        val7(spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9)),
        (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64(), p128(),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulb_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(896u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        !s0.flags.cf && !s0.flags.of,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 170, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(953u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        (spec_reg64(s, REG_R11) as nat)
            + (spec_reg64(s, REG_R12) as nat) * p64()
            + (spec_reg64(s, REG_R13) as nat) * p128()
            + ((spec_reg64(s, REG_R14) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R11) as nat)
            + (spec_reg64(s0, REG_R12) as nat) * p64()
            + (spec_reg64(s0, REG_R13) as nat) * p128()
            + (spec_reg64(s0, REG_R14) as nat) * p192()
            + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RDI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_170 = s0;
    lemma_mem_range_readable_subrange(s_170, a_ptr, 48, (a_ptr + 24u64) as u64, 8);
    // [170] off=896 (0x380) len=4: mov    rdx,QWORD PTR [rbx+0x18]
    lemma_decode_mov_rm64_base_disp(code, 896, s_170.rip, REG_RDX, REG_RBX, 24i8, true);
    let s_171 = lemma_step_mov_rm64(code, code_base, exts[170], s_170, 4usize, REG_RDX, MemAddr { base: Some(REG_RBX), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_170, REG_RBX).wrapping_add((24i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_170, s_171, 0);
    lemma_mem_range_readable_subrange(s_171, b_ptr, 48, (b_ptr + 0u64) as u64, 8);
    // [171] off=900 (0x384) len=5: mulx   rcx,r15,QWORD PTR [rdi]
    lemma_decode_mulx_rm64_base_disp(code, 900, s_171.rip, REG_RCX, REG_R15, REG_RDI, 0i8, false);
    let s_172 = lemma_step_mulx_rm64(code, code_base, exts[171], s_171, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_171.mem, spec_reg64(s_171, REG_RDI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_171, REG_RDI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_171, s_172, 1);
    // [172] off=905 (0x389) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 905, s_172.rip, REG_R11, REG_R15);
    let s_173 = lemma_step_adcx_rr64(code, code_base, exts[172], s_172, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_172, s_173, 2);
    // [173] off=911 (0x38f) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 911, s_173.rip, REG_R12, REG_RCX);
    let s_174 = lemma_step_adox_rr64(code, code_base, exts[173], s_173, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_173, s_174, 3);
    lemma_mem_range_readable_subrange(s_174, b_ptr, 48, (b_ptr + 8u64) as u64, 8);
    // [174] off=917 (0x395) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 917, s_174.rip, REG_RCX, REG_R15, REG_RDI, 8i8, true);
    let s_175 = lemma_step_mulx_rm64(code, code_base, exts[174], s_174, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_174.mem, spec_reg64(s_174, REG_RDI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_174, REG_RDI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_174, s_175, 4);
    // [175] off=923 (0x39b) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 923, s_175.rip, REG_R12, REG_R15);
    let s_176 = lemma_step_adcx_rr64(code, code_base, exts[175], s_175, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_175, s_176, 5);
    // [176] off=929 (0x3a1) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 929, s_176.rip, REG_R13, REG_RCX);
    let s_177 = lemma_step_adox_rr64(code, code_base, exts[176], s_176, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_176, s_177, 6);
    lemma_mem_range_readable_subrange(s_177, b_ptr, 48, (b_ptr + 16u64) as u64, 8);
    // [177] off=935 (0x3a7) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 935, s_177.rip, REG_RCX, REG_R15, REG_RDI, 16i8, true);
    let s_178 = lemma_step_mulx_rm64(code, code_base, exts[177], s_177, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_177.mem, spec_reg64(s_177, REG_RDI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_177, REG_RDI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_177, s_178, 7);
    // [178] off=941 (0x3ad) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 941, s_178.rip, REG_R13, REG_R15);
    let s_179 = lemma_step_adcx_rr64(code, code_base, exts[178], s_178, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_178, s_179, 8);
    // [179] off=947 (0x3b3) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 947, s_179.rip, REG_R14, REG_RCX);
    let s_180 = lemma_step_adox_rr64(code, code_base, exts[179], s_179, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 170, s0, s_179, s_180, 9);
    lemma_mul3_lo_eq(
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64),
        spec_read_u64_mem(s0.mem, b_ptr),
        spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14),
        spec_reg64(s_172, REG_R15), spec_reg64(s_172, REG_RCX), spec_reg64(s_175, REG_R15), spec_reg64(s_175, REG_RCX), spec_reg64(s_178, REG_R15), spec_reg64(s_178, REG_RCX),
        spec_reg64(s_173, REG_R11), spec_reg64(s_176, REG_R12), spec_reg64(s_179, REG_R13),
        spec_reg64(s_174, REG_R12), spec_reg64(s_177, REG_R13), spec_reg64(s_180, REG_R14),
        b2n(s_173.flags.cf), b2n(s_174.flags.of),
        b2n(s_176.flags.cf), b2n(s_177.flags.of),
        b2n(s_179.flags.cf), b2n(s_180.flags.of),
    );
    s_180
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulb_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(953u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 180, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1007u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        (spec_reg64(s, REG_R14) as nat)
            + (spec_reg64(s, REG_RAX) as nat) * p64()
            + (spec_reg64(s, REG_R8) as nat) * p128()
            + ((spec_reg64(s, REG_R9) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R14) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p64()
            + (spec_reg64(s0, REG_R8) as nat) * p128()
            + (spec_reg64(s0, REG_R9) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_180 = s0;
    lemma_mem_range_readable_subrange(s_180, b_ptr, 48, (b_ptr + 24u64) as u64, 8);
    // [180] off=953 (0x3b9) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 953, s_180.rip, REG_RCX, REG_R15, REG_RDI, 24i8, true);
    let s_181 = lemma_step_mulx_rm64(code, code_base, exts[180], s_180, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_180.mem, spec_reg64(s_180, REG_RDI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_180, REG_RDI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_180, s_181, 0);
    // [181] off=959 (0x3bf) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 959, s_181.rip, REG_R14, REG_R15);
    let s_182 = lemma_step_adcx_rr64(code, code_base, exts[181], s_181, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_181, s_182, 1);
    // [182] off=965 (0x3c5) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 965, s_182.rip, REG_RAX, REG_RCX);
    let s_183 = lemma_step_adox_rr64(code, code_base, exts[182], s_182, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_182, s_183, 2);
    lemma_mem_range_readable_subrange(s_183, b_ptr, 48, (b_ptr + 32u64) as u64, 8);
    // [183] off=971 (0x3cb) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 971, s_183.rip, REG_RCX, REG_R15, REG_RDI, 32i8, true);
    let s_184 = lemma_step_mulx_rm64(code, code_base, exts[183], s_183, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_183.mem, spec_reg64(s_183, REG_RDI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_183, REG_RDI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_183, s_184, 3);
    // [184] off=977 (0x3d1) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 977, s_184.rip, REG_RAX, REG_R15);
    let s_185 = lemma_step_adcx_rr64(code, code_base, exts[184], s_184, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_184, s_185, 4);
    // [185] off=983 (0x3d7) len=6: adox   r8,rcx
    lemma_decode_adox_rr64(code, 983, s_185.rip, REG_R8, REG_RCX);
    let s_186 = lemma_step_adox_rr64(code, code_base, exts[185], s_185, 6usize, REG_R8, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_185, s_186, 5);
    lemma_mem_range_readable_subrange(s_186, b_ptr, 48, (b_ptr + 40u64) as u64, 8);
    // [186] off=989 (0x3dd) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 989, s_186.rip, REG_RCX, REG_R15, REG_RDI, 40i8, true);
    let s_187 = lemma_step_mulx_rm64(code, code_base, exts[186], s_186, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_186.mem, spec_reg64(s_186, REG_RDI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_186, REG_RDI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_186, s_187, 6);
    // [187] off=995 (0x3e3) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 995, s_187.rip, REG_R8, REG_R15);
    let s_188 = lemma_step_adcx_rr64(code, code_base, exts[187], s_187, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_187, s_188, 7);
    // [188] off=1001 (0x3e9) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 1001, s_188.rip, REG_R9, REG_RCX);
    let s_189 = lemma_step_adox_rr64(code, code_base, exts[188], s_188, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 180, s0, s_188, s_189, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_181, REG_R15), spec_reg64(s_181, REG_RCX), spec_reg64(s_184, REG_R15), spec_reg64(s_184, REG_RCX), spec_reg64(s_187, REG_R15), spec_reg64(s_187, REG_RCX),
        spec_reg64(s_182, REG_R14), spec_reg64(s_185, REG_RAX), spec_reg64(s_188, REG_R8),
        spec_reg64(s_183, REG_RAX), spec_reg64(s_186, REG_R8), spec_reg64(s_189, REG_R9),
        b2n(s_182.flags.cf), b2n(s_183.flags.of),
        b2n(s_185.flags.cf), b2n(s_186.flags.of),
        b2n(s_188.flags.cf), b2n(s_189.flags.of),
    );
    s_189
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulb_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1007u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 189, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1031u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        (spec_reg64(s, REG_R9) as nat) + (spec_reg64(s, REG_R10) as nat) * p64()
            + (b2n(s.flags.of) + b2n(s.flags.cf)) * p128()
        == (spec_reg64(s0, REG_R9) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p64(),
{
    let s_189 = s0;
    // [189] off=1007 (0x3ef) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 1009, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 1007, s_189.rip, REG_R15, 0x0u32);
    let s_190 = lemma_step_mov_ri(code, code_base, exts[189], s_189, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 189, s0, s_189, s_190, 0);
    // [190] off=1013 (0x3f5) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 1013, s_190.rip, REG_R9, REG_R15);
    let s_191 = lemma_step_adcx_rr64(code, code_base, exts[190], s_190, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 189, s0, s_190, s_191, 1);
    // [191] off=1019 (0x3fb) len=6: adox   r10,r15
    lemma_decode_adox_rr64(code, 1019, s_191.rip, REG_R10, REG_R15);
    let s_192 = lemma_step_adox_rr64(code, code_base, exts[191], s_191, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 189, s0, s_191, s_192, 2);
    // [192] off=1025 (0x401) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 1025, s_192.rip, REG_R10, REG_R15);
    let s_193 = lemma_step_adcx_rr64(code, code_base, exts[192], s_192, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 189, s0, s_192, s_193, 3);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_191, REG_R9), b2n(s_191.flags.cf),
        spec_reg64(s_192, REG_R10), b2n(s_192.flags.of),
        spec_reg64(s_193, REG_R10), b2n(s_193.flags.cf),
    );
    s_193
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulb_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(953u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 180, s0, 13) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1031u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        (spec_reg64(s, REG_R14) as nat) + (spec_reg64(s, REG_RAX) as nat) * p64()
            + (spec_reg64(s, REG_R8) as nat) * p128() + (spec_reg64(s, REG_R9) as nat) * p192()
            + (spec_reg64(s, REG_R10) as nat) * p256() + (b2n(s.flags.of) + b2n(s.flags.cf)) * p320()
        == (spec_reg64(s0, REG_R14) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p64() + (spec_reg64(s0, REG_R8) as nat) * p128()
            + (spec_reg64(s0, REG_R9) as nat) * p192() + (spec_reg64(s0, REG_R10) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r3_mulb_hi_a(code, code_base, exts, s0);
    let s2 = lemma_cios_r3_mulb_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 180, s0, s1, s2, 9, 4);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R9) as nat) + (spec_reg64(s2, REG_R10) as nat) * p64()
        + (b2n(s2.flags.of) + b2n(s2.flags.cf)) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R9) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R10) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulb(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(896u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R10) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9));
            m > 0
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 170, s0, 23) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1031u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        !s.flags.cf && !s.flags.of,
        ({
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat;
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9));
            val8(spec_reg64(s, REG_R11), spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10)) == t_in + ai * b
        }),
{
    let s1 = lemma_cios_r3_mulb_lo(code, code_base, exts, s0);
    let s2 = lemma_cios_r3_mulb_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 170, s0, s1, s2, 10, 13);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9));
    lemma_p384_mulb_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), val7(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9)), ai_u);
    lemma_mul3_pair_combine(
        ai_u,
        spec_read_u64_mem(s0.mem, (b_ptr + 0u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10),
        spec_reg64(s1, REG_R14), b2n(s1.flags.cf), b2n(s1.flags.of),
        b2n(s2.flags.of), b2n(s2.flags.cf),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulm_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1031u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        (((spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64()) == 0 || true,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 193, s0, 13) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1098u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == res.1,
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(res.0, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(res.0, REG_R10) == spec_reg64(s0, REG_R10),
        (res.1 as nat) == ((spec_reg64(s0, REG_R11) as nat) * (spec_reg64(s0, REG_RBP) as nat)) % p64(),
        (spec_reg64(res.0, REG_R11) as nat) % p64() == ((spec_reg64(s0, REG_R11) as nat) + (res.1 as nat) * (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)) % p64(),
        (spec_reg64(res.0, REG_R11) as nat)
            + (spec_reg64(res.0, REG_R12) as nat) * p64()
            + (spec_reg64(res.0, REG_R13) as nat) * p128()
            + ((spec_reg64(res.0, REG_R14) as nat) + b2n(res.0.flags.cf) + b2n(res.0.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R11) as nat)
            + (spec_reg64(s0, REG_R12) as nat) * p64()
            + (spec_reg64(s0, REG_R13) as nat) * p128()
            + (spec_reg64(s0, REG_R14) as nat) * p192()
            + (res.1 as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_193 = s0;
    // [193] off=1031 (0x407) len=3: mov    rdx,r11
    lemma_decode_mov_rr64(code, 1031, s_193.rip, REG_RDX, REG_R11);
    let s_194 = lemma_step_mov_rr64(code, code_base, exts[193], s_193, 3usize, REG_RDX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_193, s_194, 0);
    // [194] off=1034 (0x40a) len=5: mulx   rcx,r15,rbp
    lemma_decode_mulx_rr64(code, 1034, s_194.rip, REG_RCX, REG_R15, REG_RBP);
    let s_195 = lemma_step_mulx_rm64(code, code_base, exts[194], s_194, 5usize, REG_RCX, REG_R15, RegOrMem::Reg(REG_RBP), spec_reg64(s_194, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_194, s_195, 1);
    // [195] off=1039 (0x40f) len=3: mov    rdx,r15
    lemma_decode_mov_rr64(code, 1039, s_195.rip, REG_RDX, REG_R15);
    let s_196 = lemma_step_mov_rr64(code, code_base, exts[195], s_195, 3usize, REG_RDX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_195, s_196, 2);
    // [196] off=1042 (0x412) len=3: xor    r15d,r15d
    lemma_decode_xor_rr32(code, 1042, s_196.rip, REG_R15, REG_R15);
    let s_197 = lemma_step_alu_reg_dst(code, code_base, exts[196], s_196, 3usize, AluOp::Xor, Width::W32, true, REG_R15, Operand::Reg(REG_R15), spec_read_reg_concrete(s_196.regs, REG_R15, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_196, s_197, 3);
    lemma_mem_range_readable_subrange(s_197, m_ptr, 48, (m_ptr + 0u64) as u64, 8);
    // [197] off=1045 (0x415) len=5: mulx   rcx,r15,QWORD PTR [rsi]
    lemma_decode_mulx_rm64_base_disp(code, 1045, s_197.rip, REG_RCX, REG_R15, REG_RSI, 0i8, false);
    let s_198 = lemma_step_mulx_rm64(code, code_base, exts[197], s_197, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_197.mem, spec_reg64(s_197, REG_RSI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_197, REG_RSI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_197, s_198, 4);
    // [198] off=1050 (0x41a) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 1050, s_198.rip, REG_R11, REG_R15);
    let s_199 = lemma_step_adcx_rr64(code, code_base, exts[198], s_198, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_198, s_199, 5);
    // [199] off=1056 (0x420) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 1056, s_199.rip, REG_R12, REG_RCX);
    let s_200 = lemma_step_adox_rr64(code, code_base, exts[199], s_199, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_199, s_200, 6);
    lemma_mem_range_readable_subrange(s_200, m_ptr, 48, (m_ptr + 8u64) as u64, 8);
    // [200] off=1062 (0x426) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 1062, s_200.rip, REG_RCX, REG_R15, REG_RSI, 8i8, true);
    let s_201 = lemma_step_mulx_rm64(code, code_base, exts[200], s_200, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_200.mem, spec_reg64(s_200, REG_RSI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_200, REG_RSI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_200, s_201, 7);
    // [201] off=1068 (0x42c) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 1068, s_201.rip, REG_R12, REG_R15);
    let s_202 = lemma_step_adcx_rr64(code, code_base, exts[201], s_201, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_201, s_202, 8);
    // [202] off=1074 (0x432) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 1074, s_202.rip, REG_R13, REG_RCX);
    let s_203 = lemma_step_adox_rr64(code, code_base, exts[202], s_202, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_202, s_203, 9);
    lemma_mem_range_readable_subrange(s_203, m_ptr, 48, (m_ptr + 16u64) as u64, 8);
    // [203] off=1080 (0x438) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 1080, s_203.rip, REG_RCX, REG_R15, REG_RSI, 16i8, true);
    let s_204 = lemma_step_mulx_rm64(code, code_base, exts[203], s_203, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_203.mem, spec_reg64(s_203, REG_RSI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_203, REG_RSI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_203, s_204, 10);
    // [204] off=1086 (0x43e) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 1086, s_204.rip, REG_R13, REG_R15);
    let s_205 = lemma_step_adcx_rr64(code, code_base, exts[204], s_204, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_204, s_205, 11);
    // [205] off=1092 (0x444) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 1092, s_205.rip, REG_R14, REG_RCX);
    let s_206 = lemma_step_adox_rr64(code, code_base, exts[205], s_205, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 193, s0, s_205, s_206, 12);
    let u0 = spec_reg64(s0, REG_R11);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let q_u = spec_reg64(s_195, REG_R15);
    assert((q_u as nat) == ((u0 as nat) * (m0_inv as nat)) % p64()) by {
        lemma_p384_pow_rels();
        assert((q_u as nat) + (spec_reg64(s_195, REG_RCX) as nat) * p64() == (u0 as nat) * (m0_inv as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            spec_reg64(s_195, REG_RCX) as int,
            q_u as int,
            p64() as int,
        );
    };
    assert((spec_reg64(s_199, REG_R11) as nat) % p64()
        == ((u0 as nat) + (q_u as nat) * (spec_read_u64_mem(s0.mem, m_ptr) as nat)) % p64()) by {
        lemma_p384_pow_rels();
        let p0l = spec_reg64(s_198, REG_R15);
        let p0h = spec_reg64(s_198, REG_RCX);
        let m0_u = spec_read_u64_mem(s0.mem, m_ptr);
        assert((p0l as nat) + (p0h as nat) * p64() == (q_u as nat) * (m0_u as nat));
        assert((spec_reg64(s_199, REG_R11) as nat) + b2n(s_199.flags.cf) * p64()
            == (u0 as nat) + (p0l as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            b2n(s_199.flags.cf) as int, spec_reg64(s_199, REG_R11) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            p0h as int, p0l as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, (q_u as nat * m0_u as nat) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, p0l as int, p64() as int);
    };
    lemma_mul3_lo_eq(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14),
        spec_reg64(s_198, REG_R15), spec_reg64(s_198, REG_RCX), spec_reg64(s_201, REG_R15), spec_reg64(s_201, REG_RCX), spec_reg64(s_204, REG_R15), spec_reg64(s_204, REG_RCX),
        spec_reg64(s_199, REG_R11), spec_reg64(s_202, REG_R12), spec_reg64(s_205, REG_R13),
        spec_reg64(s_200, REG_R12), spec_reg64(s_203, REG_R13), spec_reg64(s_206, REG_R14),
        b2n(s_199.flags.cf), b2n(s_200.flags.of),
        b2n(s_202.flags.cf), b2n(s_203.flags.of),
        b2n(s_205.flags.cf), b2n(s_206.flags.of),
    );
    (s_206, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulm_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1098u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 206, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1152u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        (spec_reg64(s, REG_R14) as nat)
            + (spec_reg64(s, REG_RAX) as nat) * p64()
            + (spec_reg64(s, REG_R8) as nat) * p128()
            + ((spec_reg64(s, REG_R9) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R14) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p64()
            + (spec_reg64(s0, REG_R8) as nat) * p128()
            + (spec_reg64(s0, REG_R9) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_206 = s0;
    lemma_mem_range_readable_subrange(s_206, m_ptr, 48, (m_ptr + 24u64) as u64, 8);
    // [206] off=1098 (0x44a) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 1098, s_206.rip, REG_RCX, REG_R15, REG_RSI, 24i8, true);
    let s_207 = lemma_step_mulx_rm64(code, code_base, exts[206], s_206, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_206.mem, spec_reg64(s_206, REG_RSI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_206, REG_RSI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_206, s_207, 0);
    // [207] off=1104 (0x450) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 1104, s_207.rip, REG_R14, REG_R15);
    let s_208 = lemma_step_adcx_rr64(code, code_base, exts[207], s_207, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_207, s_208, 1);
    // [208] off=1110 (0x456) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 1110, s_208.rip, REG_RAX, REG_RCX);
    let s_209 = lemma_step_adox_rr64(code, code_base, exts[208], s_208, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_208, s_209, 2);
    lemma_mem_range_readable_subrange(s_209, m_ptr, 48, (m_ptr + 32u64) as u64, 8);
    // [209] off=1116 (0x45c) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 1116, s_209.rip, REG_RCX, REG_R15, REG_RSI, 32i8, true);
    let s_210 = lemma_step_mulx_rm64(code, code_base, exts[209], s_209, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_209.mem, spec_reg64(s_209, REG_RSI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_209, REG_RSI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_209, s_210, 3);
    // [210] off=1122 (0x462) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 1122, s_210.rip, REG_RAX, REG_R15);
    let s_211 = lemma_step_adcx_rr64(code, code_base, exts[210], s_210, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_210, s_211, 4);
    // [211] off=1128 (0x468) len=6: adox   r8,rcx
    lemma_decode_adox_rr64(code, 1128, s_211.rip, REG_R8, REG_RCX);
    let s_212 = lemma_step_adox_rr64(code, code_base, exts[211], s_211, 6usize, REG_R8, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_211, s_212, 5);
    lemma_mem_range_readable_subrange(s_212, m_ptr, 48, (m_ptr + 40u64) as u64, 8);
    // [212] off=1134 (0x46e) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 1134, s_212.rip, REG_RCX, REG_R15, REG_RSI, 40i8, true);
    let s_213 = lemma_step_mulx_rm64(code, code_base, exts[212], s_212, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_212.mem, spec_reg64(s_212, REG_RSI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_212, REG_RSI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_212, s_213, 6);
    // [213] off=1140 (0x474) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 1140, s_213.rip, REG_R8, REG_R15);
    let s_214 = lemma_step_adcx_rr64(code, code_base, exts[213], s_213, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_213, s_214, 7);
    // [214] off=1146 (0x47a) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 1146, s_214.rip, REG_R9, REG_RCX);
    let s_215 = lemma_step_adox_rr64(code, code_base, exts[214], s_214, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 206, s0, s_214, s_215, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_207, REG_R15), spec_reg64(s_207, REG_RCX), spec_reg64(s_210, REG_R15), spec_reg64(s_210, REG_RCX), spec_reg64(s_213, REG_R15), spec_reg64(s_213, REG_RCX),
        spec_reg64(s_208, REG_R14), spec_reg64(s_211, REG_RAX), spec_reg64(s_214, REG_R8),
        spec_reg64(s_209, REG_RAX), spec_reg64(s_212, REG_R8), spec_reg64(s_215, REG_R9),
        b2n(s_208.flags.cf), b2n(s_209.flags.of),
        b2n(s_211.flags.cf), b2n(s_212.flags.of),
        b2n(s_214.flags.cf), b2n(s_215.flags.of),
    );
    s_215
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulm_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1152u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 215, s0, 5) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1179u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R11) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(res.0, REG_R8) == spec_reg64(s0, REG_R8),
        (spec_reg64(res.0, REG_R9) as nat) + (spec_reg64(res.0, REG_R10) as nat) * p64()
            + (res.1 + res.2) * p128()
        == (spec_reg64(s0, REG_R9) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p64(),
{
    let s_215 = s0;
    // [215] off=1152 (0x480) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 1154, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 1152, s_215.rip, REG_R15, 0x0u32);
    let s_216 = lemma_step_mov_ri(code, code_base, exts[215], s_215, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 215, s0, s_215, s_216, 0);
    // [216] off=1158 (0x486) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 1158, s_216.rip, REG_R9, REG_R15);
    let s_217 = lemma_step_adcx_rr64(code, code_base, exts[216], s_216, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 215, s0, s_216, s_217, 1);
    // [217] off=1164 (0x48c) len=6: adox   r10,r15
    lemma_decode_adox_rr64(code, 1164, s_217.rip, REG_R10, REG_R15);
    let s_218 = lemma_step_adox_rr64(code, code_base, exts[217], s_217, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 215, s0, s_217, s_218, 2);
    // [218] off=1170 (0x492) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 1170, s_218.rip, REG_R10, REG_R15);
    let s_219 = lemma_step_adcx_rr64(code, code_base, exts[218], s_218, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 215, s0, s_218, s_219, 3);
    // [219] off=1176 (0x498) len=3: xor    r11,r11
    lemma_decode_alu_rr64(code, 1176, s_219.rip, 0x31u8, AluOp::Xor, REG_R11, REG_R11);
    let s_220 = lemma_step_alu_reg_dst(code, code_base, exts[219], s_219, 3usize, AluOp::Xor, Width::W64, true, REG_R11, Operand::Reg(REG_R11), spec_reg64(s_219, REG_R11), None);
    lemma_exec_snoc(code, code_base, exts, 215, s0, s_219, s_220, 4);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_217, REG_R9), b2n(s_217.flags.cf),
        spec_reg64(s_218, REG_R10), b2n(s_218.flags.of),
        spec_reg64(s_219, REG_R10), b2n(s_219.flags.cf),
    );
    (s_220, b2n(s_218.flags.of), b2n(s_219.flags.cf))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulm_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1098u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 206, s0, 14) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1179u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R11) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        (spec_reg64(res.0, REG_R14) as nat) + (spec_reg64(res.0, REG_RAX) as nat) * p64()
            + (spec_reg64(res.0, REG_R8) as nat) * p128() + (spec_reg64(res.0, REG_R9) as nat) * p192()
            + (spec_reg64(res.0, REG_R10) as nat) * p256() + (res.1 + res.2) * p320()
        == (spec_reg64(s0, REG_R14) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p64() + (spec_reg64(s0, REG_R8) as nat) * p128()
            + (spec_reg64(s0, REG_R9) as nat) * p192() + (spec_reg64(s0, REG_R10) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r3_mulm_hi_a(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r3_mulm_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 206, s0, s1, s2, 9, 5);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R9) as nat) + (spec_reg64(s2, REG_R10) as nat) * p64()
        + (of7 + cf8) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R9) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R10) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    (s2, of7, cf8)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r3_mulm(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1031u64),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat;
            let u = val8(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && u < p448() + ai * b
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 193, s0, 27) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1179u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R11) == 0u64 && !res.0.flags.cf && !res.0.flags.of,
        val7(spec_reg64(res.0, REG_R12), spec_reg64(res.0, REG_R13), spec_reg64(res.0, REG_R14), spec_reg64(res.0, REG_RAX), spec_reg64(res.0, REG_R8), spec_reg64(res.0, REG_R9), spec_reg64(res.0, REG_R10)) * p64() == val8(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10))
            + (res.1 as nat) * val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)),
{
    let (s1, q_u) = lemma_cios_r3_mulm_lo(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r3_mulm_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 193, s0, s1, s2, 13, 14);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64);
    let m0 = spec_read_u64_mem(s0.mem, m_ptr);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let u0 = spec_reg64(s0, REG_R11);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_mulm_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)), val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), ai_u, val8(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10)), q_u);
    lemma_mul3_pair_combine(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        spec_reg64(s1, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10),
        spec_reg64(s1, REG_R14), b2n(s1.flags.cf), b2n(s1.flags.of),
        of7, cf8,
    );
    lemma_cios_low_zero_shift(
        spec_reg64(s1, REG_R11), spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10),
        u0, q_u, m0, m0_inv,
    );
    (s2, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_round_3(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(896u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R10) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && (t_in * p192()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128()) * b) % m
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 170, s0, 50) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1179u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R11) == 0u64 && !s.flags.cf && !s.flags.of,
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_out = val7(spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10));
            ((b < m && val7(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9)) < 2 * m) ==> t_out < 2 * m) && (t_out * p256()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat) * p192()) * b) % m
        }),
{
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9));
    let s1 = lemma_cios_r3_mulb(code, code_base, exts, s0);
    let (s2, q) = lemma_cios_r3_mulm(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 170, s0, s1, s2, 23, 27);
    let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64);
    lemma_p384_pow_rels();
    lemma_cios_round_invariant(
        val7(spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9)), ai, b, q, m,
        val7(spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10)),
        (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128(), p192(),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulb_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1179u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        !s0.flags.cf && !s0.flags.of,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 220, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1236u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        (spec_reg64(s, REG_R12) as nat)
            + (spec_reg64(s, REG_R13) as nat) * p64()
            + (spec_reg64(s, REG_R14) as nat) * p128()
            + ((spec_reg64(s, REG_RAX) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R12) as nat)
            + (spec_reg64(s0, REG_R13) as nat) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p128()
            + (spec_reg64(s0, REG_RAX) as nat) * p192()
            + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64) as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RDI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_220 = s0;
    lemma_mem_range_readable_subrange(s_220, a_ptr, 48, (a_ptr + 32u64) as u64, 8);
    // [220] off=1179 (0x49b) len=4: mov    rdx,QWORD PTR [rbx+0x20]
    lemma_decode_mov_rm64_base_disp(code, 1179, s_220.rip, REG_RDX, REG_RBX, 32i8, true);
    let s_221 = lemma_step_mov_rm64(code, code_base, exts[220], s_220, 4usize, REG_RDX, MemAddr { base: Some(REG_RBX), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_220, REG_RBX).wrapping_add((32i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_220, s_221, 0);
    lemma_mem_range_readable_subrange(s_221, b_ptr, 48, (b_ptr + 0u64) as u64, 8);
    // [221] off=1183 (0x49f) len=5: mulx   rcx,r15,QWORD PTR [rdi]
    lemma_decode_mulx_rm64_base_disp(code, 1183, s_221.rip, REG_RCX, REG_R15, REG_RDI, 0i8, false);
    let s_222 = lemma_step_mulx_rm64(code, code_base, exts[221], s_221, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_221.mem, spec_reg64(s_221, REG_RDI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_221, REG_RDI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_221, s_222, 1);
    // [222] off=1188 (0x4a4) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 1188, s_222.rip, REG_R12, REG_R15);
    let s_223 = lemma_step_adcx_rr64(code, code_base, exts[222], s_222, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_222, s_223, 2);
    // [223] off=1194 (0x4aa) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 1194, s_223.rip, REG_R13, REG_RCX);
    let s_224 = lemma_step_adox_rr64(code, code_base, exts[223], s_223, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_223, s_224, 3);
    lemma_mem_range_readable_subrange(s_224, b_ptr, 48, (b_ptr + 8u64) as u64, 8);
    // [224] off=1200 (0x4b0) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 1200, s_224.rip, REG_RCX, REG_R15, REG_RDI, 8i8, true);
    let s_225 = lemma_step_mulx_rm64(code, code_base, exts[224], s_224, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_224.mem, spec_reg64(s_224, REG_RDI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_224, REG_RDI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_224, s_225, 4);
    // [225] off=1206 (0x4b6) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 1206, s_225.rip, REG_R13, REG_R15);
    let s_226 = lemma_step_adcx_rr64(code, code_base, exts[225], s_225, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_225, s_226, 5);
    // [226] off=1212 (0x4bc) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 1212, s_226.rip, REG_R14, REG_RCX);
    let s_227 = lemma_step_adox_rr64(code, code_base, exts[226], s_226, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_226, s_227, 6);
    lemma_mem_range_readable_subrange(s_227, b_ptr, 48, (b_ptr + 16u64) as u64, 8);
    // [227] off=1218 (0x4c2) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 1218, s_227.rip, REG_RCX, REG_R15, REG_RDI, 16i8, true);
    let s_228 = lemma_step_mulx_rm64(code, code_base, exts[227], s_227, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_227.mem, spec_reg64(s_227, REG_RDI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_227, REG_RDI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_227, s_228, 7);
    // [228] off=1224 (0x4c8) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 1224, s_228.rip, REG_R14, REG_R15);
    let s_229 = lemma_step_adcx_rr64(code, code_base, exts[228], s_228, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_228, s_229, 8);
    // [229] off=1230 (0x4ce) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 1230, s_229.rip, REG_RAX, REG_RCX);
    let s_230 = lemma_step_adox_rr64(code, code_base, exts[229], s_229, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 220, s0, s_229, s_230, 9);
    lemma_mul3_lo_eq(
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64),
        spec_read_u64_mem(s0.mem, b_ptr),
        spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX),
        spec_reg64(s_222, REG_R15), spec_reg64(s_222, REG_RCX), spec_reg64(s_225, REG_R15), spec_reg64(s_225, REG_RCX), spec_reg64(s_228, REG_R15), spec_reg64(s_228, REG_RCX),
        spec_reg64(s_223, REG_R12), spec_reg64(s_226, REG_R13), spec_reg64(s_229, REG_R14),
        spec_reg64(s_224, REG_R13), spec_reg64(s_227, REG_R14), spec_reg64(s_230, REG_RAX),
        b2n(s_223.flags.cf), b2n(s_224.flags.of),
        b2n(s_226.flags.cf), b2n(s_227.flags.of),
        b2n(s_229.flags.cf), b2n(s_230.flags.of),
    );
    s_230
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulb_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1236u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 230, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1290u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        (spec_reg64(s, REG_RAX) as nat)
            + (spec_reg64(s, REG_R8) as nat) * p64()
            + (spec_reg64(s, REG_R9) as nat) * p128()
            + ((spec_reg64(s, REG_R10) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_RAX) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R8) as nat) * p64()
            + (spec_reg64(s0, REG_R9) as nat) * p128()
            + (spec_reg64(s0, REG_R10) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_230 = s0;
    lemma_mem_range_readable_subrange(s_230, b_ptr, 48, (b_ptr + 24u64) as u64, 8);
    // [230] off=1236 (0x4d4) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 1236, s_230.rip, REG_RCX, REG_R15, REG_RDI, 24i8, true);
    let s_231 = lemma_step_mulx_rm64(code, code_base, exts[230], s_230, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_230.mem, spec_reg64(s_230, REG_RDI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_230, REG_RDI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_230, s_231, 0);
    // [231] off=1242 (0x4da) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 1242, s_231.rip, REG_RAX, REG_R15);
    let s_232 = lemma_step_adcx_rr64(code, code_base, exts[231], s_231, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_231, s_232, 1);
    // [232] off=1248 (0x4e0) len=6: adox   r8,rcx
    lemma_decode_adox_rr64(code, 1248, s_232.rip, REG_R8, REG_RCX);
    let s_233 = lemma_step_adox_rr64(code, code_base, exts[232], s_232, 6usize, REG_R8, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_232, s_233, 2);
    lemma_mem_range_readable_subrange(s_233, b_ptr, 48, (b_ptr + 32u64) as u64, 8);
    // [233] off=1254 (0x4e6) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 1254, s_233.rip, REG_RCX, REG_R15, REG_RDI, 32i8, true);
    let s_234 = lemma_step_mulx_rm64(code, code_base, exts[233], s_233, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_233.mem, spec_reg64(s_233, REG_RDI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_233, REG_RDI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_233, s_234, 3);
    // [234] off=1260 (0x4ec) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 1260, s_234.rip, REG_R8, REG_R15);
    let s_235 = lemma_step_adcx_rr64(code, code_base, exts[234], s_234, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_234, s_235, 4);
    // [235] off=1266 (0x4f2) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 1266, s_235.rip, REG_R9, REG_RCX);
    let s_236 = lemma_step_adox_rr64(code, code_base, exts[235], s_235, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_235, s_236, 5);
    lemma_mem_range_readable_subrange(s_236, b_ptr, 48, (b_ptr + 40u64) as u64, 8);
    // [236] off=1272 (0x4f8) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 1272, s_236.rip, REG_RCX, REG_R15, REG_RDI, 40i8, true);
    let s_237 = lemma_step_mulx_rm64(code, code_base, exts[236], s_236, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_236.mem, spec_reg64(s_236, REG_RDI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_236, REG_RDI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_236, s_237, 6);
    // [237] off=1278 (0x4fe) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 1278, s_237.rip, REG_R9, REG_R15);
    let s_238 = lemma_step_adcx_rr64(code, code_base, exts[237], s_237, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_237, s_238, 7);
    // [238] off=1284 (0x504) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 1284, s_238.rip, REG_R10, REG_RCX);
    let s_239 = lemma_step_adox_rr64(code, code_base, exts[238], s_238, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 230, s0, s_238, s_239, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_231, REG_R15), spec_reg64(s_231, REG_RCX), spec_reg64(s_234, REG_R15), spec_reg64(s_234, REG_RCX), spec_reg64(s_237, REG_R15), spec_reg64(s_237, REG_RCX),
        spec_reg64(s_232, REG_RAX), spec_reg64(s_235, REG_R8), spec_reg64(s_238, REG_R9),
        spec_reg64(s_233, REG_R8), spec_reg64(s_236, REG_R9), spec_reg64(s_239, REG_R10),
        b2n(s_232.flags.cf), b2n(s_233.flags.of),
        b2n(s_235.flags.cf), b2n(s_236.flags.of),
        b2n(s_238.flags.cf), b2n(s_239.flags.of),
    );
    s_239
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulb_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1290u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 239, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1314u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        (spec_reg64(s, REG_R10) as nat) + (spec_reg64(s, REG_R11) as nat) * p64()
            + (b2n(s.flags.of) + b2n(s.flags.cf)) * p128()
        == (spec_reg64(s0, REG_R10) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R11) as nat) * p64(),
{
    let s_239 = s0;
    // [239] off=1290 (0x50a) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 1292, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 1290, s_239.rip, REG_R15, 0x0u32);
    let s_240 = lemma_step_mov_ri(code, code_base, exts[239], s_239, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 239, s0, s_239, s_240, 0);
    // [240] off=1296 (0x510) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 1296, s_240.rip, REG_R10, REG_R15);
    let s_241 = lemma_step_adcx_rr64(code, code_base, exts[240], s_240, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 239, s0, s_240, s_241, 1);
    // [241] off=1302 (0x516) len=6: adox   r11,r15
    lemma_decode_adox_rr64(code, 1302, s_241.rip, REG_R11, REG_R15);
    let s_242 = lemma_step_adox_rr64(code, code_base, exts[241], s_241, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 239, s0, s_241, s_242, 2);
    // [242] off=1308 (0x51c) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 1308, s_242.rip, REG_R11, REG_R15);
    let s_243 = lemma_step_adcx_rr64(code, code_base, exts[242], s_242, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 239, s0, s_242, s_243, 3);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_241, REG_R10), b2n(s_241.flags.cf),
        spec_reg64(s_242, REG_R11), b2n(s_242.flags.of),
        spec_reg64(s_243, REG_R11), b2n(s_243.flags.cf),
    );
    s_243
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulb_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1236u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 230, s0, 13) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1314u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        (spec_reg64(s, REG_RAX) as nat) + (spec_reg64(s, REG_R8) as nat) * p64()
            + (spec_reg64(s, REG_R9) as nat) * p128() + (spec_reg64(s, REG_R10) as nat) * p192()
            + (spec_reg64(s, REG_R11) as nat) * p256() + (b2n(s.flags.of) + b2n(s.flags.cf)) * p320()
        == (spec_reg64(s0, REG_RAX) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R8) as nat) * p64() + (spec_reg64(s0, REG_R9) as nat) * p128()
            + (spec_reg64(s0, REG_R10) as nat) * p192() + (spec_reg64(s0, REG_R11) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r4_mulb_hi_a(code, code_base, exts, s0);
    let s2 = lemma_cios_r4_mulb_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 230, s0, s1, s2, 9, 4);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R10) as nat) + (spec_reg64(s2, REG_R11) as nat) * p64()
        + (b2n(s2.flags.of) + b2n(s2.flags.cf)) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R10) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R11) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulb(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1179u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R11) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10));
            m > 0
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 220, s0, 23) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1314u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        !s.flags.cf && !s.flags.of,
        ({
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64) as nat;
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10));
            val8(spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11)) == t_in + ai * b
        }),
{
    let s1 = lemma_cios_r4_mulb_lo(code, code_base, exts, s0);
    let s2 = lemma_cios_r4_mulb_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 220, s0, s1, s2, 10, 13);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10));
    lemma_p384_mulb_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), val7(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10)), ai_u);
    lemma_mul3_pair_combine(
        ai_u,
        spec_read_u64_mem(s0.mem, (b_ptr + 0u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        spec_reg64(s2, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11),
        spec_reg64(s1, REG_RAX), b2n(s1.flags.cf), b2n(s1.flags.of),
        b2n(s2.flags.of), b2n(s2.flags.cf),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulm_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1314u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        (((spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64()) == 0 || true,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 243, s0, 13) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1381u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == res.1,
        spec_reg64(res.0, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(res.0, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(res.0, REG_R11) == spec_reg64(s0, REG_R11),
        (res.1 as nat) == ((spec_reg64(s0, REG_R12) as nat) * (spec_reg64(s0, REG_RBP) as nat)) % p64(),
        (spec_reg64(res.0, REG_R12) as nat) % p64() == ((spec_reg64(s0, REG_R12) as nat) + (res.1 as nat) * (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)) % p64(),
        (spec_reg64(res.0, REG_R12) as nat)
            + (spec_reg64(res.0, REG_R13) as nat) * p64()
            + (spec_reg64(res.0, REG_R14) as nat) * p128()
            + ((spec_reg64(res.0, REG_RAX) as nat) + b2n(res.0.flags.cf) + b2n(res.0.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R12) as nat)
            + (spec_reg64(s0, REG_R13) as nat) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p128()
            + (spec_reg64(s0, REG_RAX) as nat) * p192()
            + (res.1 as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_243 = s0;
    // [243] off=1314 (0x522) len=3: mov    rdx,r12
    lemma_decode_mov_rr64(code, 1314, s_243.rip, REG_RDX, REG_R12);
    let s_244 = lemma_step_mov_rr64(code, code_base, exts[243], s_243, 3usize, REG_RDX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_243, s_244, 0);
    // [244] off=1317 (0x525) len=5: mulx   rcx,r15,rbp
    lemma_decode_mulx_rr64(code, 1317, s_244.rip, REG_RCX, REG_R15, REG_RBP);
    let s_245 = lemma_step_mulx_rm64(code, code_base, exts[244], s_244, 5usize, REG_RCX, REG_R15, RegOrMem::Reg(REG_RBP), spec_reg64(s_244, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_244, s_245, 1);
    // [245] off=1322 (0x52a) len=3: mov    rdx,r15
    lemma_decode_mov_rr64(code, 1322, s_245.rip, REG_RDX, REG_R15);
    let s_246 = lemma_step_mov_rr64(code, code_base, exts[245], s_245, 3usize, REG_RDX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_245, s_246, 2);
    // [246] off=1325 (0x52d) len=3: xor    r15d,r15d
    lemma_decode_xor_rr32(code, 1325, s_246.rip, REG_R15, REG_R15);
    let s_247 = lemma_step_alu_reg_dst(code, code_base, exts[246], s_246, 3usize, AluOp::Xor, Width::W32, true, REG_R15, Operand::Reg(REG_R15), spec_read_reg_concrete(s_246.regs, REG_R15, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_246, s_247, 3);
    lemma_mem_range_readable_subrange(s_247, m_ptr, 48, (m_ptr + 0u64) as u64, 8);
    // [247] off=1328 (0x530) len=5: mulx   rcx,r15,QWORD PTR [rsi]
    lemma_decode_mulx_rm64_base_disp(code, 1328, s_247.rip, REG_RCX, REG_R15, REG_RSI, 0i8, false);
    let s_248 = lemma_step_mulx_rm64(code, code_base, exts[247], s_247, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_247.mem, spec_reg64(s_247, REG_RSI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_247, REG_RSI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_247, s_248, 4);
    // [248] off=1333 (0x535) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 1333, s_248.rip, REG_R12, REG_R15);
    let s_249 = lemma_step_adcx_rr64(code, code_base, exts[248], s_248, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_248, s_249, 5);
    // [249] off=1339 (0x53b) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 1339, s_249.rip, REG_R13, REG_RCX);
    let s_250 = lemma_step_adox_rr64(code, code_base, exts[249], s_249, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_249, s_250, 6);
    lemma_mem_range_readable_subrange(s_250, m_ptr, 48, (m_ptr + 8u64) as u64, 8);
    // [250] off=1345 (0x541) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 1345, s_250.rip, REG_RCX, REG_R15, REG_RSI, 8i8, true);
    let s_251 = lemma_step_mulx_rm64(code, code_base, exts[250], s_250, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_250.mem, spec_reg64(s_250, REG_RSI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_250, REG_RSI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_250, s_251, 7);
    // [251] off=1351 (0x547) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 1351, s_251.rip, REG_R13, REG_R15);
    let s_252 = lemma_step_adcx_rr64(code, code_base, exts[251], s_251, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_251, s_252, 8);
    // [252] off=1357 (0x54d) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 1357, s_252.rip, REG_R14, REG_RCX);
    let s_253 = lemma_step_adox_rr64(code, code_base, exts[252], s_252, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_252, s_253, 9);
    lemma_mem_range_readable_subrange(s_253, m_ptr, 48, (m_ptr + 16u64) as u64, 8);
    // [253] off=1363 (0x553) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 1363, s_253.rip, REG_RCX, REG_R15, REG_RSI, 16i8, true);
    let s_254 = lemma_step_mulx_rm64(code, code_base, exts[253], s_253, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_253.mem, spec_reg64(s_253, REG_RSI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_253, REG_RSI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_253, s_254, 10);
    // [254] off=1369 (0x559) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 1369, s_254.rip, REG_R14, REG_R15);
    let s_255 = lemma_step_adcx_rr64(code, code_base, exts[254], s_254, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_254, s_255, 11);
    // [255] off=1375 (0x55f) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 1375, s_255.rip, REG_RAX, REG_RCX);
    let s_256 = lemma_step_adox_rr64(code, code_base, exts[255], s_255, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_255, s_256, 12);
    let u0 = spec_reg64(s0, REG_R12);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let q_u = spec_reg64(s_245, REG_R15);
    assert((q_u as nat) == ((u0 as nat) * (m0_inv as nat)) % p64()) by {
        lemma_p384_pow_rels();
        assert((q_u as nat) + (spec_reg64(s_245, REG_RCX) as nat) * p64() == (u0 as nat) * (m0_inv as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            spec_reg64(s_245, REG_RCX) as int,
            q_u as int,
            p64() as int,
        );
    };
    assert((spec_reg64(s_249, REG_R12) as nat) % p64()
        == ((u0 as nat) + (q_u as nat) * (spec_read_u64_mem(s0.mem, m_ptr) as nat)) % p64()) by {
        lemma_p384_pow_rels();
        let p0l = spec_reg64(s_248, REG_R15);
        let p0h = spec_reg64(s_248, REG_RCX);
        let m0_u = spec_read_u64_mem(s0.mem, m_ptr);
        assert((p0l as nat) + (p0h as nat) * p64() == (q_u as nat) * (m0_u as nat));
        assert((spec_reg64(s_249, REG_R12) as nat) + b2n(s_249.flags.cf) * p64()
            == (u0 as nat) + (p0l as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            b2n(s_249.flags.cf) as int, spec_reg64(s_249, REG_R12) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            p0h as int, p0l as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, (q_u as nat * m0_u as nat) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, p0l as int, p64() as int);
    };
    lemma_mul3_lo_eq(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX),
        spec_reg64(s_248, REG_R15), spec_reg64(s_248, REG_RCX), spec_reg64(s_251, REG_R15), spec_reg64(s_251, REG_RCX), spec_reg64(s_254, REG_R15), spec_reg64(s_254, REG_RCX),
        spec_reg64(s_249, REG_R12), spec_reg64(s_252, REG_R13), spec_reg64(s_255, REG_R14),
        spec_reg64(s_250, REG_R13), spec_reg64(s_253, REG_R14), spec_reg64(s_256, REG_RAX),
        b2n(s_249.flags.cf), b2n(s_250.flags.of),
        b2n(s_252.flags.cf), b2n(s_253.flags.of),
        b2n(s_255.flags.cf), b2n(s_256.flags.of),
    );
    (s_256, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulm_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1381u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 256, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1435u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        (spec_reg64(s, REG_RAX) as nat)
            + (spec_reg64(s, REG_R8) as nat) * p64()
            + (spec_reg64(s, REG_R9) as nat) * p128()
            + ((spec_reg64(s, REG_R10) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_RAX) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R8) as nat) * p64()
            + (spec_reg64(s0, REG_R9) as nat) * p128()
            + (spec_reg64(s0, REG_R10) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_256 = s0;
    lemma_mem_range_readable_subrange(s_256, m_ptr, 48, (m_ptr + 24u64) as u64, 8);
    // [256] off=1381 (0x565) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 1381, s_256.rip, REG_RCX, REG_R15, REG_RSI, 24i8, true);
    let s_257 = lemma_step_mulx_rm64(code, code_base, exts[256], s_256, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_256.mem, spec_reg64(s_256, REG_RSI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_256, REG_RSI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_256, s_257, 0);
    // [257] off=1387 (0x56b) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 1387, s_257.rip, REG_RAX, REG_R15);
    let s_258 = lemma_step_adcx_rr64(code, code_base, exts[257], s_257, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_257, s_258, 1);
    // [258] off=1393 (0x571) len=6: adox   r8,rcx
    lemma_decode_adox_rr64(code, 1393, s_258.rip, REG_R8, REG_RCX);
    let s_259 = lemma_step_adox_rr64(code, code_base, exts[258], s_258, 6usize, REG_R8, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_258, s_259, 2);
    lemma_mem_range_readable_subrange(s_259, m_ptr, 48, (m_ptr + 32u64) as u64, 8);
    // [259] off=1399 (0x577) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 1399, s_259.rip, REG_RCX, REG_R15, REG_RSI, 32i8, true);
    let s_260 = lemma_step_mulx_rm64(code, code_base, exts[259], s_259, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_259.mem, spec_reg64(s_259, REG_RSI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_259, REG_RSI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_259, s_260, 3);
    // [260] off=1405 (0x57d) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 1405, s_260.rip, REG_R8, REG_R15);
    let s_261 = lemma_step_adcx_rr64(code, code_base, exts[260], s_260, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_260, s_261, 4);
    // [261] off=1411 (0x583) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 1411, s_261.rip, REG_R9, REG_RCX);
    let s_262 = lemma_step_adox_rr64(code, code_base, exts[261], s_261, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_261, s_262, 5);
    lemma_mem_range_readable_subrange(s_262, m_ptr, 48, (m_ptr + 40u64) as u64, 8);
    // [262] off=1417 (0x589) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 1417, s_262.rip, REG_RCX, REG_R15, REG_RSI, 40i8, true);
    let s_263 = lemma_step_mulx_rm64(code, code_base, exts[262], s_262, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_262.mem, spec_reg64(s_262, REG_RSI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_262, REG_RSI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_262, s_263, 6);
    // [263] off=1423 (0x58f) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 1423, s_263.rip, REG_R9, REG_R15);
    let s_264 = lemma_step_adcx_rr64(code, code_base, exts[263], s_263, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_263, s_264, 7);
    // [264] off=1429 (0x595) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 1429, s_264.rip, REG_R10, REG_RCX);
    let s_265 = lemma_step_adox_rr64(code, code_base, exts[264], s_264, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 256, s0, s_264, s_265, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_257, REG_R15), spec_reg64(s_257, REG_RCX), spec_reg64(s_260, REG_R15), spec_reg64(s_260, REG_RCX), spec_reg64(s_263, REG_R15), spec_reg64(s_263, REG_RCX),
        spec_reg64(s_258, REG_RAX), spec_reg64(s_261, REG_R8), spec_reg64(s_264, REG_R9),
        spec_reg64(s_259, REG_R8), spec_reg64(s_262, REG_R9), spec_reg64(s_265, REG_R10),
        b2n(s_258.flags.cf), b2n(s_259.flags.of),
        b2n(s_261.flags.cf), b2n(s_262.flags.of),
        b2n(s_264.flags.cf), b2n(s_265.flags.of),
    );
    s_265
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulm_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1435u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 265, s0, 5) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1462u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R12) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(res.0, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        (spec_reg64(res.0, REG_R10) as nat) + (spec_reg64(res.0, REG_R11) as nat) * p64()
            + (res.1 + res.2) * p128()
        == (spec_reg64(s0, REG_R10) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R11) as nat) * p64(),
{
    let s_265 = s0;
    // [265] off=1435 (0x59b) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 1437, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 1435, s_265.rip, REG_R15, 0x0u32);
    let s_266 = lemma_step_mov_ri(code, code_base, exts[265], s_265, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 265, s0, s_265, s_266, 0);
    // [266] off=1441 (0x5a1) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 1441, s_266.rip, REG_R10, REG_R15);
    let s_267 = lemma_step_adcx_rr64(code, code_base, exts[266], s_266, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 265, s0, s_266, s_267, 1);
    // [267] off=1447 (0x5a7) len=6: adox   r11,r15
    lemma_decode_adox_rr64(code, 1447, s_267.rip, REG_R11, REG_R15);
    let s_268 = lemma_step_adox_rr64(code, code_base, exts[267], s_267, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 265, s0, s_267, s_268, 2);
    // [268] off=1453 (0x5ad) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 1453, s_268.rip, REG_R11, REG_R15);
    let s_269 = lemma_step_adcx_rr64(code, code_base, exts[268], s_268, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 265, s0, s_268, s_269, 3);
    // [269] off=1459 (0x5b3) len=3: xor    r12,r12
    lemma_decode_alu_rr64(code, 1459, s_269.rip, 0x31u8, AluOp::Xor, REG_R12, REG_R12);
    let s_270 = lemma_step_alu_reg_dst(code, code_base, exts[269], s_269, 3usize, AluOp::Xor, Width::W64, true, REG_R12, Operand::Reg(REG_R12), spec_reg64(s_269, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 265, s0, s_269, s_270, 4);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_267, REG_R10), b2n(s_267.flags.cf),
        spec_reg64(s_268, REG_R11), b2n(s_268.flags.of),
        spec_reg64(s_269, REG_R11), b2n(s_269.flags.cf),
    );
    (s_270, b2n(s_268.flags.of), b2n(s_269.flags.cf))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulm_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1381u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 256, s0, 14) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1462u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R12) == 0u64,
        !res.0.flags.cf && !res.0.flags.of,
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        (spec_reg64(res.0, REG_RAX) as nat) + (spec_reg64(res.0, REG_R8) as nat) * p64()
            + (spec_reg64(res.0, REG_R9) as nat) * p128() + (spec_reg64(res.0, REG_R10) as nat) * p192()
            + (spec_reg64(res.0, REG_R11) as nat) * p256() + (res.1 + res.2) * p320()
        == (spec_reg64(s0, REG_RAX) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R8) as nat) * p64() + (spec_reg64(s0, REG_R9) as nat) * p128()
            + (spec_reg64(s0, REG_R10) as nat) * p192() + (spec_reg64(s0, REG_R11) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r4_mulm_hi_a(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r4_mulm_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 256, s0, s1, s2, 9, 5);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R10) as nat) + (spec_reg64(s2, REG_R11) as nat) * p64()
        + (of7 + cf8) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R10) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R11) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    (s2, of7, cf8)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r4_mulm(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1314u64),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64) as nat;
            let u = val8(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && u < p448() + ai * b
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 243, s0, 27) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1462u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R12) == 0u64 && !res.0.flags.cf && !res.0.flags.of,
        val7(spec_reg64(res.0, REG_R13), spec_reg64(res.0, REG_R14), spec_reg64(res.0, REG_RAX), spec_reg64(res.0, REG_R8), spec_reg64(res.0, REG_R9), spec_reg64(res.0, REG_R10), spec_reg64(res.0, REG_R11)) * p64() == val8(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
            + (res.1 as nat) * val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)),
{
    let (s1, q_u) = lemma_cios_r4_mulm_lo(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r4_mulm_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 243, s0, s1, s2, 13, 14);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64);
    let m0 = spec_read_u64_mem(s0.mem, m_ptr);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let u0 = spec_reg64(s0, REG_R12);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_mulm_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)), val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), ai_u, val8(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11)), q_u);
    lemma_mul3_pair_combine(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        spec_reg64(s1, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11),
        spec_reg64(s1, REG_RAX), b2n(s1.flags.cf), b2n(s1.flags.of),
        of7, cf8,
    );
    lemma_cios_low_zero_shift(
        spec_reg64(s1, REG_R12), spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11),
        u0, q_u, m0, m0_inv,
    );
    (s2, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_round_4(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1179u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R11) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && (t_in * p256()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat) * p192()) * b) % m
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 220, s0, 50) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1462u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R12) == 0u64 && !s.flags.cf && !s.flags.of,
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_out = val7(spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11));
            ((b < m && val7(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10)) < 2 * m) ==> t_out < 2 * m) && (t_out * p320()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat) * p192() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64) as nat) * p256()) * b) % m
        }),
{
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10));
    let s1 = lemma_cios_r4_mulb(code, code_base, exts, s0);
    let (s2, q) = lemma_cios_r4_mulm(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 220, s0, s1, s2, 23, 27);
    let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64);
    lemma_p384_pow_rels();
    lemma_cios_round_invariant(
        val7(spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10)), ai, b, q, m,
        val7(spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11)),
        (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat) * p192(), p256(),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulb_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1462u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        !s0.flags.cf && !s0.flags.of,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 270, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1519u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        (spec_reg64(s, REG_R13) as nat)
            + (spec_reg64(s, REG_R14) as nat) * p64()
            + (spec_reg64(s, REG_RAX) as nat) * p128()
            + ((spec_reg64(s, REG_R8) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R13) as nat)
            + (spec_reg64(s0, REG_R14) as nat) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p128()
            + (spec_reg64(s0, REG_R8) as nat) * p192()
            + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64) as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RDI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_270 = s0;
    lemma_mem_range_readable_subrange(s_270, a_ptr, 48, (a_ptr + 40u64) as u64, 8);
    // [270] off=1462 (0x5b6) len=4: mov    rdx,QWORD PTR [rbx+0x28]
    lemma_decode_mov_rm64_base_disp(code, 1462, s_270.rip, REG_RDX, REG_RBX, 40i8, true);
    let s_271 = lemma_step_mov_rm64(code, code_base, exts[270], s_270, 4usize, REG_RDX, MemAddr { base: Some(REG_RBX), index: None, disp: 40i64, rip_rel: false }, spec_reg64(s_270, REG_RBX).wrapping_add((40i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_270, s_271, 0);
    lemma_mem_range_readable_subrange(s_271, b_ptr, 48, (b_ptr + 0u64) as u64, 8);
    // [271] off=1466 (0x5ba) len=5: mulx   rcx,r15,QWORD PTR [rdi]
    lemma_decode_mulx_rm64_base_disp(code, 1466, s_271.rip, REG_RCX, REG_R15, REG_RDI, 0i8, false);
    let s_272 = lemma_step_mulx_rm64(code, code_base, exts[271], s_271, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_271.mem, spec_reg64(s_271, REG_RDI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_271, REG_RDI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_271, s_272, 1);
    // [272] off=1471 (0x5bf) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 1471, s_272.rip, REG_R13, REG_R15);
    let s_273 = lemma_step_adcx_rr64(code, code_base, exts[272], s_272, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_272, s_273, 2);
    // [273] off=1477 (0x5c5) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 1477, s_273.rip, REG_R14, REG_RCX);
    let s_274 = lemma_step_adox_rr64(code, code_base, exts[273], s_273, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_273, s_274, 3);
    lemma_mem_range_readable_subrange(s_274, b_ptr, 48, (b_ptr + 8u64) as u64, 8);
    // [274] off=1483 (0x5cb) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 1483, s_274.rip, REG_RCX, REG_R15, REG_RDI, 8i8, true);
    let s_275 = lemma_step_mulx_rm64(code, code_base, exts[274], s_274, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_274.mem, spec_reg64(s_274, REG_RDI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_274, REG_RDI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_274, s_275, 4);
    // [275] off=1489 (0x5d1) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 1489, s_275.rip, REG_R14, REG_R15);
    let s_276 = lemma_step_adcx_rr64(code, code_base, exts[275], s_275, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_275, s_276, 5);
    // [276] off=1495 (0x5d7) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 1495, s_276.rip, REG_RAX, REG_RCX);
    let s_277 = lemma_step_adox_rr64(code, code_base, exts[276], s_276, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_276, s_277, 6);
    lemma_mem_range_readable_subrange(s_277, b_ptr, 48, (b_ptr + 16u64) as u64, 8);
    // [277] off=1501 (0x5dd) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 1501, s_277.rip, REG_RCX, REG_R15, REG_RDI, 16i8, true);
    let s_278 = lemma_step_mulx_rm64(code, code_base, exts[277], s_277, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_277.mem, spec_reg64(s_277, REG_RDI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_277, REG_RDI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_277, s_278, 7);
    // [278] off=1507 (0x5e3) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 1507, s_278.rip, REG_RAX, REG_R15);
    let s_279 = lemma_step_adcx_rr64(code, code_base, exts[278], s_278, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_278, s_279, 8);
    // [279] off=1513 (0x5e9) len=6: adox   r8,rcx
    lemma_decode_adox_rr64(code, 1513, s_279.rip, REG_R8, REG_RCX);
    let s_280 = lemma_step_adox_rr64(code, code_base, exts[279], s_279, 6usize, REG_R8, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 270, s0, s_279, s_280, 9);
    lemma_mul3_lo_eq(
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64),
        spec_read_u64_mem(s0.mem, b_ptr),
        spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        spec_reg64(s_272, REG_R15), spec_reg64(s_272, REG_RCX), spec_reg64(s_275, REG_R15), spec_reg64(s_275, REG_RCX), spec_reg64(s_278, REG_R15), spec_reg64(s_278, REG_RCX),
        spec_reg64(s_273, REG_R13), spec_reg64(s_276, REG_R14), spec_reg64(s_279, REG_RAX),
        spec_reg64(s_274, REG_R14), spec_reg64(s_277, REG_RAX), spec_reg64(s_280, REG_R8),
        b2n(s_273.flags.cf), b2n(s_274.flags.of),
        b2n(s_276.flags.cf), b2n(s_277.flags.of),
        b2n(s_279.flags.cf), b2n(s_280.flags.of),
    );
    s_280
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulb_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1519u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 280, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1573u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        (spec_reg64(s, REG_R8) as nat)
            + (spec_reg64(s, REG_R9) as nat) * p64()
            + (spec_reg64(s, REG_R10) as nat) * p128()
            + ((spec_reg64(s, REG_R11) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R8) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let b_ptr = spec_reg64(s0, REG_RDI);
    let s_280 = s0;
    lemma_mem_range_readable_subrange(s_280, b_ptr, 48, (b_ptr + 24u64) as u64, 8);
    // [280] off=1519 (0x5ef) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 1519, s_280.rip, REG_RCX, REG_R15, REG_RDI, 24i8, true);
    let s_281 = lemma_step_mulx_rm64(code, code_base, exts[280], s_280, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_280.mem, spec_reg64(s_280, REG_RDI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_280, REG_RDI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_280, s_281, 0);
    // [281] off=1525 (0x5f5) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 1525, s_281.rip, REG_R8, REG_R15);
    let s_282 = lemma_step_adcx_rr64(code, code_base, exts[281], s_281, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_281, s_282, 1);
    // [282] off=1531 (0x5fb) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 1531, s_282.rip, REG_R9, REG_RCX);
    let s_283 = lemma_step_adox_rr64(code, code_base, exts[282], s_282, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_282, s_283, 2);
    lemma_mem_range_readable_subrange(s_283, b_ptr, 48, (b_ptr + 32u64) as u64, 8);
    // [283] off=1537 (0x601) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 1537, s_283.rip, REG_RCX, REG_R15, REG_RDI, 32i8, true);
    let s_284 = lemma_step_mulx_rm64(code, code_base, exts[283], s_283, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_283.mem, spec_reg64(s_283, REG_RDI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_283, REG_RDI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_283, s_284, 3);
    // [284] off=1543 (0x607) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 1543, s_284.rip, REG_R9, REG_R15);
    let s_285 = lemma_step_adcx_rr64(code, code_base, exts[284], s_284, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_284, s_285, 4);
    // [285] off=1549 (0x60d) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 1549, s_285.rip, REG_R10, REG_RCX);
    let s_286 = lemma_step_adox_rr64(code, code_base, exts[285], s_285, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_285, s_286, 5);
    lemma_mem_range_readable_subrange(s_286, b_ptr, 48, (b_ptr + 40u64) as u64, 8);
    // [286] off=1555 (0x613) len=6: mulx   rcx,r15,QWORD PTR [rdi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 1555, s_286.rip, REG_RCX, REG_R15, REG_RDI, 40i8, true);
    let s_287 = lemma_step_mulx_rm64(code, code_base, exts[286], s_286, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RDI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_286.mem, spec_reg64(s_286, REG_RDI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_286, REG_RDI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_286, s_287, 6);
    // [287] off=1561 (0x619) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 1561, s_287.rip, REG_R10, REG_R15);
    let s_288 = lemma_step_adcx_rr64(code, code_base, exts[287], s_287, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_287, s_288, 7);
    // [288] off=1567 (0x61f) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 1567, s_288.rip, REG_R11, REG_RCX);
    let s_289 = lemma_step_adox_rr64(code, code_base, exts[288], s_288, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 280, s0, s_288, s_289, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_281, REG_R15), spec_reg64(s_281, REG_RCX), spec_reg64(s_284, REG_R15), spec_reg64(s_284, REG_RCX), spec_reg64(s_287, REG_R15), spec_reg64(s_287, REG_RCX),
        spec_reg64(s_282, REG_R8), spec_reg64(s_285, REG_R9), spec_reg64(s_288, REG_R10),
        spec_reg64(s_283, REG_R9), spec_reg64(s_286, REG_R10), spec_reg64(s_289, REG_R11),
        b2n(s_282.flags.cf), b2n(s_283.flags.of),
        b2n(s_285.flags.cf), b2n(s_286.flags.of),
        b2n(s_288.flags.cf), b2n(s_289.flags.of),
    );
    s_289
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulb_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1573u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 289, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1597u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        (spec_reg64(s, REG_R11) as nat) + (spec_reg64(s, REG_R12) as nat) * p64()
            + (b2n(s.flags.of) + b2n(s.flags.cf)) * p128()
        == (spec_reg64(s0, REG_R11) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R12) as nat) * p64(),
{
    let s_289 = s0;
    // [289] off=1573 (0x625) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 1575, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 1573, s_289.rip, REG_R15, 0x0u32);
    let s_290 = lemma_step_mov_ri(code, code_base, exts[289], s_289, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 289, s0, s_289, s_290, 0);
    // [290] off=1579 (0x62b) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 1579, s_290.rip, REG_R11, REG_R15);
    let s_291 = lemma_step_adcx_rr64(code, code_base, exts[290], s_290, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 289, s0, s_290, s_291, 1);
    // [291] off=1585 (0x631) len=6: adox   r12,r15
    lemma_decode_adox_rr64(code, 1585, s_291.rip, REG_R12, REG_R15);
    let s_292 = lemma_step_adox_rr64(code, code_base, exts[291], s_291, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 289, s0, s_291, s_292, 2);
    // [292] off=1591 (0x637) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 1591, s_292.rip, REG_R12, REG_R15);
    let s_293 = lemma_step_adcx_rr64(code, code_base, exts[292], s_292, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 289, s0, s_292, s_293, 3);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_291, REG_R11), b2n(s_291.flags.cf),
        spec_reg64(s_292, REG_R12), b2n(s_292.flags.of),
        spec_reg64(s_293, REG_R12), b2n(s_293.flags.cf),
    );
    s_293
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulb_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1519u64),
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 280, s0, 13) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1597u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        (spec_reg64(s, REG_R8) as nat) + (spec_reg64(s, REG_R9) as nat) * p64()
            + (spec_reg64(s, REG_R10) as nat) * p128() + (spec_reg64(s, REG_R11) as nat) * p192()
            + (spec_reg64(s, REG_R12) as nat) * p256() + (b2n(s.flags.of) + b2n(s.flags.cf)) * p320()
        == (spec_reg64(s0, REG_R8) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R9) as nat) * p64() + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192() + (spec_reg64(s0, REG_R12) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r5_mulb_hi_a(code, code_base, exts, s0);
    let s2 = lemma_cios_r5_mulb_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 280, s0, s1, s2, 9, 4);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R11) as nat) + (spec_reg64(s2, REG_R12) as nat) * p64()
        + (b2n(s2.flags.of) + b2n(s2.flags.cf)) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R11) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R12) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulb(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1462u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R12) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11));
            m > 0
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 270, s0, 23) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1597u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        !s.flags.cf && !s.flags.of,
        ({
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64) as nat;
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11));
            val8(spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12)) == t_in + ai * b
        }),
{
    let s1 = lemma_cios_r5_mulb_lo(code, code_base, exts, s0);
    let s2 = lemma_cios_r5_mulb_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 270, s0, s1, s2, 10, 13);
    let b_ptr = spec_reg64(s0, REG_RDI);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11));
    lemma_p384_mulb_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), val7(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11)), ai_u);
    lemma_mul3_pair_combine(
        ai_u,
        spec_read_u64_mem(s0.mem, (b_ptr + 0u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (b_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        spec_reg64(s2, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12),
        spec_reg64(s1, REG_R8), b2n(s1.flags.cf), b2n(s1.flags.of),
        b2n(s2.flags.of), b2n(s2.flags.cf),
    );
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_cios_r5_mulm_lo(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1597u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        (((spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64()) == 0 || true,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
    ensures
        spec_exec_n_from(code, code_base, exts, 293, s0, 13) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1664u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == res.1,
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(res.0, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(res.0, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(res.0, REG_R12) == spec_reg64(s0, REG_R12),
        (res.1 as nat) == ((spec_reg64(s0, REG_R13) as nat) * (spec_reg64(s0, REG_RBP) as nat)) % p64(),
        (spec_reg64(res.0, REG_R13) as nat) % p64() == ((spec_reg64(s0, REG_R13) as nat) + (res.1 as nat) * (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)) % p64(),
        (spec_reg64(res.0, REG_R13) as nat)
            + (spec_reg64(res.0, REG_R14) as nat) * p64()
            + (spec_reg64(res.0, REG_RAX) as nat) * p128()
            + ((spec_reg64(res.0, REG_R8) as nat) + b2n(res.0.flags.cf) + b2n(res.0.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R13) as nat)
            + (spec_reg64(s0, REG_R14) as nat) * p64()
            + (spec_reg64(s0, REG_RAX) as nat) * p128()
            + (spec_reg64(s0, REG_R8) as nat) * p192()
            + (res.1 as nat) * (
                (spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64) as nat) * p128()
            ),
{
    let a_ptr = spec_reg64(s0, REG_RBX);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_293 = s0;
    // [293] off=1597 (0x63d) len=3: mov    rdx,r13
    lemma_decode_mov_rr64(code, 1597, s_293.rip, REG_RDX, REG_R13);
    let s_294 = lemma_step_mov_rr64(code, code_base, exts[293], s_293, 3usize, REG_RDX, REG_R13);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_293, s_294, 0);
    // [294] off=1600 (0x640) len=5: mulx   rcx,r15,rbp
    lemma_decode_mulx_rr64(code, 1600, s_294.rip, REG_RCX, REG_R15, REG_RBP);
    let s_295 = lemma_step_mulx_rm64(code, code_base, exts[294], s_294, 5usize, REG_RCX, REG_R15, RegOrMem::Reg(REG_RBP), spec_reg64(s_294, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_294, s_295, 1);
    // [295] off=1605 (0x645) len=3: mov    rdx,r15
    lemma_decode_mov_rr64(code, 1605, s_295.rip, REG_RDX, REG_R15);
    let s_296 = lemma_step_mov_rr64(code, code_base, exts[295], s_295, 3usize, REG_RDX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_295, s_296, 2);
    // [296] off=1608 (0x648) len=3: xor    r15d,r15d
    lemma_decode_xor_rr32(code, 1608, s_296.rip, REG_R15, REG_R15);
    let s_297 = lemma_step_alu_reg_dst(code, code_base, exts[296], s_296, 3usize, AluOp::Xor, Width::W32, true, REG_R15, Operand::Reg(REG_R15), spec_read_reg_concrete(s_296.regs, REG_R15, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_296, s_297, 3);
    lemma_mem_range_readable_subrange(s_297, m_ptr, 48, (m_ptr + 0u64) as u64, 8);
    // [297] off=1611 (0x64b) len=5: mulx   rcx,r15,QWORD PTR [rsi]
    lemma_decode_mulx_rm64_base_disp(code, 1611, s_297.rip, REG_RCX, REG_R15, REG_RSI, 0i8, false);
    let s_298 = lemma_step_mulx_rm64(code, code_base, exts[297], s_297, 5usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_297.mem, spec_reg64(s_297, REG_RSI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_297, REG_RSI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_297, s_298, 4);
    // [298] off=1616 (0x650) len=6: adcx   r13,r15
    lemma_decode_adcx_rr64(code, 1616, s_298.rip, REG_R13, REG_R15);
    let s_299 = lemma_step_adcx_rr64(code, code_base, exts[298], s_298, 6usize, REG_R13, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_298, s_299, 5);
    // [299] off=1622 (0x656) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 1622, s_299.rip, REG_R14, REG_RCX);
    let s_300 = lemma_step_adox_rr64(code, code_base, exts[299], s_299, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_299, s_300, 6);
    lemma_mem_range_readable_subrange(s_300, m_ptr, 48, (m_ptr + 8u64) as u64, 8);
    // [300] off=1628 (0x65c) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x8]
    lemma_decode_mulx_rm64_base_disp(code, 1628, s_300.rip, REG_RCX, REG_R15, REG_RSI, 8i8, true);
    let s_301 = lemma_step_mulx_rm64(code, code_base, exts[300], s_300, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_300.mem, spec_reg64(s_300, REG_RSI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_300, REG_RSI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_300, s_301, 7);
    // [301] off=1634 (0x662) len=6: adcx   r14,r15
    lemma_decode_adcx_rr64(code, 1634, s_301.rip, REG_R14, REG_R15);
    let s_302 = lemma_step_adcx_rr64(code, code_base, exts[301], s_301, 6usize, REG_R14, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_301, s_302, 8);
    // [302] off=1640 (0x668) len=6: adox   rax,rcx
    lemma_decode_adox_rr64(code, 1640, s_302.rip, REG_RAX, REG_RCX);
    let s_303 = lemma_step_adox_rr64(code, code_base, exts[302], s_302, 6usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_302, s_303, 9);
    lemma_mem_range_readable_subrange(s_303, m_ptr, 48, (m_ptr + 16u64) as u64, 8);
    // [303] off=1646 (0x66e) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x10]
    lemma_decode_mulx_rm64_base_disp(code, 1646, s_303.rip, REG_RCX, REG_R15, REG_RSI, 16i8, true);
    let s_304 = lemma_step_mulx_rm64(code, code_base, exts[303], s_303, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_303.mem, spec_reg64(s_303, REG_RSI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_303, REG_RSI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_303, s_304, 10);
    // [304] off=1652 (0x674) len=6: adcx   rax,r15
    lemma_decode_adcx_rr64(code, 1652, s_304.rip, REG_RAX, REG_R15);
    let s_305 = lemma_step_adcx_rr64(code, code_base, exts[304], s_304, 6usize, REG_RAX, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_304, s_305, 11);
    // [305] off=1658 (0x67a) len=6: adox   r8,rcx
    lemma_decode_adox_rr64(code, 1658, s_305.rip, REG_R8, REG_RCX);
    let s_306 = lemma_step_adox_rr64(code, code_base, exts[305], s_305, 6usize, REG_R8, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 293, s0, s_305, s_306, 12);
    let u0 = spec_reg64(s0, REG_R13);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let q_u = spec_reg64(s_295, REG_R15);
    assert((q_u as nat) == ((u0 as nat) * (m0_inv as nat)) % p64()) by {
        lemma_p384_pow_rels();
        assert((q_u as nat) + (spec_reg64(s_295, REG_RCX) as nat) * p64() == (u0 as nat) * (m0_inv as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            spec_reg64(s_295, REG_RCX) as int,
            q_u as int,
            p64() as int,
        );
    };
    assert((spec_reg64(s_299, REG_R13) as nat) % p64()
        == ((u0 as nat) + (q_u as nat) * (spec_read_u64_mem(s0.mem, m_ptr) as nat)) % p64()) by {
        lemma_p384_pow_rels();
        let p0l = spec_reg64(s_298, REG_R15);
        let p0h = spec_reg64(s_298, REG_RCX);
        let m0_u = spec_read_u64_mem(s0.mem, m_ptr);
        assert((p0l as nat) + (p0h as nat) * p64() == (q_u as nat) * (m0_u as nat));
        assert((spec_reg64(s_299, REG_R13) as nat) + b2n(s_299.flags.cf) * p64()
            == (u0 as nat) + (p0l as nat));
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            b2n(s_299.flags.cf) as int, spec_reg64(s_299, REG_R13) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(
            p0h as int, p0l as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, (q_u as nat * m0_u as nat) as int, p64() as int);
        vstd::arithmetic::div_mod::lemma_add_mod_noop(
            u0 as int, p0l as int, p64() as int);
    };
    lemma_mul3_lo_eq(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        spec_reg64(s_298, REG_R15), spec_reg64(s_298, REG_RCX), spec_reg64(s_301, REG_R15), spec_reg64(s_301, REG_RCX), spec_reg64(s_304, REG_R15), spec_reg64(s_304, REG_RCX),
        spec_reg64(s_299, REG_R13), spec_reg64(s_302, REG_R14), spec_reg64(s_305, REG_RAX),
        spec_reg64(s_300, REG_R14), spec_reg64(s_303, REG_RAX), spec_reg64(s_306, REG_R8),
        b2n(s_299.flags.cf), b2n(s_300.flags.of),
        b2n(s_302.flags.cf), b2n(s_303.flags.of),
        b2n(s_305.flags.cf), b2n(s_306.flags.of),
    );
    (s_306, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulm_hi_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1664u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 306, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1718u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        (spec_reg64(s, REG_R8) as nat)
            + (spec_reg64(s, REG_R9) as nat) * p64()
            + (spec_reg64(s, REG_R10) as nat) * p128()
            + ((spec_reg64(s, REG_R11) as nat) + b2n(s.flags.cf) + b2n(s.flags.of) * p64()) * p192()
        == (spec_reg64(s0, REG_R8) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_306 = s0;
    lemma_mem_range_readable_subrange(s_306, m_ptr, 48, (m_ptr + 24u64) as u64, 8);
    // [306] off=1664 (0x680) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x18]
    lemma_decode_mulx_rm64_base_disp(code, 1664, s_306.rip, REG_RCX, REG_R15, REG_RSI, 24i8, true);
    let s_307 = lemma_step_mulx_rm64(code, code_base, exts[306], s_306, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_306.mem, spec_reg64(s_306, REG_RSI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_306, REG_RSI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_306, s_307, 0);
    // [307] off=1670 (0x686) len=6: adcx   r8,r15
    lemma_decode_adcx_rr64(code, 1670, s_307.rip, REG_R8, REG_R15);
    let s_308 = lemma_step_adcx_rr64(code, code_base, exts[307], s_307, 6usize, REG_R8, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_307, s_308, 1);
    // [308] off=1676 (0x68c) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 1676, s_308.rip, REG_R9, REG_RCX);
    let s_309 = lemma_step_adox_rr64(code, code_base, exts[308], s_308, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_308, s_309, 2);
    lemma_mem_range_readable_subrange(s_309, m_ptr, 48, (m_ptr + 32u64) as u64, 8);
    // [309] off=1682 (0x692) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x20]
    lemma_decode_mulx_rm64_base_disp(code, 1682, s_309.rip, REG_RCX, REG_R15, REG_RSI, 32i8, true);
    let s_310 = lemma_step_mulx_rm64(code, code_base, exts[309], s_309, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_309.mem, spec_reg64(s_309, REG_RSI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_309, REG_RSI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_309, s_310, 3);
    // [310] off=1688 (0x698) len=6: adcx   r9,r15
    lemma_decode_adcx_rr64(code, 1688, s_310.rip, REG_R9, REG_R15);
    let s_311 = lemma_step_adcx_rr64(code, code_base, exts[310], s_310, 6usize, REG_R9, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_310, s_311, 4);
    // [311] off=1694 (0x69e) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 1694, s_311.rip, REG_R10, REG_RCX);
    let s_312 = lemma_step_adox_rr64(code, code_base, exts[311], s_311, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_311, s_312, 5);
    lemma_mem_range_readable_subrange(s_312, m_ptr, 48, (m_ptr + 40u64) as u64, 8);
    // [312] off=1700 (0x6a4) len=6: mulx   rcx,r15,QWORD PTR [rsi+0x28]
    lemma_decode_mulx_rm64_base_disp(code, 1700, s_312.rip, REG_RCX, REG_R15, REG_RSI, 40i8, true);
    let s_313 = lemma_step_mulx_rm64(code, code_base, exts[312], s_312, 6usize, REG_RCX, REG_R15, RegOrMem::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_312.mem, spec_reg64(s_312, REG_RSI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_312, REG_RSI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_312, s_313, 6);
    // [313] off=1706 (0x6aa) len=6: adcx   r10,r15
    lemma_decode_adcx_rr64(code, 1706, s_313.rip, REG_R10, REG_R15);
    let s_314 = lemma_step_adcx_rr64(code, code_base, exts[313], s_313, 6usize, REG_R10, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_313, s_314, 7);
    // [314] off=1712 (0x6b0) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 1712, s_314.rip, REG_R11, REG_RCX);
    let s_315 = lemma_step_adox_rr64(code, code_base, exts[314], s_314, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 306, s0, s_314, s_315, 8);
    lemma_mul3_mid_eq(
        spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_307, REG_R15), spec_reg64(s_307, REG_RCX), spec_reg64(s_310, REG_R15), spec_reg64(s_310, REG_RCX), spec_reg64(s_313, REG_R15), spec_reg64(s_313, REG_RCX),
        spec_reg64(s_308, REG_R8), spec_reg64(s_311, REG_R9), spec_reg64(s_314, REG_R10),
        spec_reg64(s_309, REG_R9), spec_reg64(s_312, REG_R10), spec_reg64(s_315, REG_R11),
        b2n(s_308.flags.cf), b2n(s_309.flags.of),
        b2n(s_311.flags.cf), b2n(s_312.flags.of),
        b2n(s_314.flags.cf), b2n(s_315.flags.of),
    );
    s_315
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulm_hi_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1718u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 315, s0, 5) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1745u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == spec_reg64(res.0, REG_R14),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(res.0, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(res.0, REG_R10) == spec_reg64(s0, REG_R10),
        (spec_reg64(res.0, REG_R11) as nat) + (spec_reg64(res.0, REG_R12) as nat) * p64()
            + (res.1 + res.2) * p128()
        == (spec_reg64(s0, REG_R11) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R12) as nat) * p64(),
{
    let s_315 = s0;
    // [315] off=1718 (0x6b6) len=6: mov    r15d,0x0
    lemma_read_u32_le_bytes(code, 1720, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 1718, s_315.rip, REG_R15, 0x0u32);
    let s_316 = lemma_step_mov_ri(code, code_base, exts[315], s_315, 6usize, Width::W32, true, REG_R15, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 315, s0, s_315, s_316, 0);
    // [316] off=1724 (0x6bc) len=6: adcx   r11,r15
    lemma_decode_adcx_rr64(code, 1724, s_316.rip, REG_R11, REG_R15);
    let s_317 = lemma_step_adcx_rr64(code, code_base, exts[316], s_316, 6usize, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 315, s0, s_316, s_317, 1);
    // [317] off=1730 (0x6c2) len=6: adox   r12,r15
    lemma_decode_adox_rr64(code, 1730, s_317.rip, REG_R12, REG_R15);
    let s_318 = lemma_step_adox_rr64(code, code_base, exts[317], s_317, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 315, s0, s_317, s_318, 2);
    // [318] off=1736 (0x6c8) len=6: adcx   r12,r15
    lemma_decode_adcx_rr64(code, 1736, s_318.rip, REG_R12, REG_R15);
    let s_319 = lemma_step_adcx_rr64(code, code_base, exts[318], s_318, 6usize, REG_R12, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 315, s0, s_318, s_319, 3);
    // [319] off=1742 (0x6ce) len=3: mov    rdx,r14
    lemma_decode_mov_rr64(code, 1742, s_319.rip, REG_RDX, REG_R14);
    let s_320 = lemma_step_mov_rr64(code, code_base, exts[319], s_319, 3usize, REG_RDX, REG_R14);
    lemma_exec_snoc(code, code_base, exts, 315, s0, s_319, s_320, 4);
    lemma_mul3_tail_eq(
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        spec_reg64(s_317, REG_R11), b2n(s_317.flags.cf),
        spec_reg64(s_318, REG_R12), b2n(s_318.flags.of),
        spec_reg64(s_319, REG_R12), b2n(s_319.flags.cf),
    );
    (s_320, b2n(s_318.flags.of), b2n(s_319.flags.cf))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulm_hi(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, nat))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1664u64),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 306, s0, 14) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1745u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == spec_reg64(res.0, REG_R14),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_RAX) == spec_reg64(s0, REG_RAX),
        (spec_reg64(res.0, REG_R8) as nat) + (spec_reg64(res.0, REG_R9) as nat) * p64()
            + (spec_reg64(res.0, REG_R10) as nat) * p128() + (spec_reg64(res.0, REG_R11) as nat) * p192()
            + (spec_reg64(res.0, REG_R12) as nat) * p256() + (res.1 + res.2) * p320()
        == (spec_reg64(s0, REG_R8) as nat) + b2n(s0.flags.cf) + b2n(s0.flags.of) * p64()
            + (spec_reg64(s0, REG_R9) as nat) * p64() + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192() + (spec_reg64(s0, REG_R12) as nat) * p256()
            + (spec_reg64(s0, REG_RDX) as nat) * (
                (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64) as nat)
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64) as nat) * p64()
                + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64) as nat) * p128()
            ),
{
    let s1 = lemma_cios_r5_mulm_hi_a(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r5_mulm_hi_b(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 306, s0, s1, s2, 9, 5);
    lemma_p384_pow_rels();
    assert(p192() * p64() == p256() && p192() * p128() == p320()) by (compute_only);
    let tail_lhs: nat = (spec_reg64(s2, REG_R11) as nat) + (spec_reg64(s2, REG_R12) as nat) * p64()
        + (of7 + cf8) * p128();
    let tail_rhs: nat = (spec_reg64(s1, REG_R11) as nat) + b2n(s1.flags.cf) + b2n(s1.flags.of) * p64()
        + (spec_reg64(s0, REG_R12) as nat) * p64();
    assert(tail_lhs * p192() == tail_rhs * p192());
    (s2, of7, cf8)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_r5_mulm(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, u64))
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1597u64),
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64) as nat;
            let u = val8(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && u < p448() + ai * b
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 293, s0, 27) == Some(res.0),
        res.0.regs.len() == 128,
        res.0.ymm == s0.ymm,
        res.0.rip == code_base.wrapping_add(1745u64),
        res.0.mem == s0.mem,
        spec_perms_eq(s0, res.0),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_RDX) == spec_reg64(res.0, REG_R14),
        val7(spec_reg64(res.0, REG_R14), spec_reg64(res.0, REG_RAX), spec_reg64(res.0, REG_R8), spec_reg64(res.0, REG_R9), spec_reg64(res.0, REG_R10), spec_reg64(res.0, REG_R11), spec_reg64(res.0, REG_R12)) * p64() == val8(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12))
            + (res.1 as nat) * val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)),
{
    let (s1, q_u) = lemma_cios_r5_mulm_lo(code, code_base, exts, s0);
    let (s2, of7, cf8) = lemma_cios_r5_mulm_hi(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 293, s0, s1, s2, 13, 14);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let ai_u = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64);
    let m0 = spec_read_u64_mem(s0.mem, m_ptr);
    let m0_inv = spec_reg64(s0, REG_RBP);
    let u0 = spec_reg64(s0, REG_R13);
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    lemma_val6_lt_p384(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    lemma_p384_mulm_bound_uncond(val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64)), val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64)), ai_u, val8(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12)), q_u);
    lemma_mul3_pair_combine(
        q_u,
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64), spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        spec_reg64(s1, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12),
        spec_reg64(s1, REG_R8), b2n(s1.flags.cf), b2n(s1.flags.of),
        of7, cf8,
    );
    lemma_cios_low_zero_shift(
        spec_reg64(s1, REG_R13), spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12),
        u0, q_u, m0, m0_inv,
    );
    (s2, q_u)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_round_5(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1462u64),
        !s0.flags.cf && !s0.flags.of,
        spec_reg64(s0, REG_R12) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RBX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m0 = spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI));
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_in = val7(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11));
            m > 0
                && ((m0 as nat) * (spec_reg64(s0, REG_RBP) as nat) + 1) % p64() == 0
                && (t_in * p320()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat) * p192() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64) as nat) * p256()) * b) % m
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 270, s0, 50) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1745u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBX) == spec_reg64(s0, REG_RBX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_RDX) == spec_reg64(s, REG_R14),
        ({
            let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
            let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
            let t_out = val7(spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12));
            ((b < m && val7(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11)) < 2 * m) ==> t_out < 2 * m) && (t_out * p384()) % m == (((spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat) * p192() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64) as nat) * p256() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64) as nat) * p320()) * b) % m
        }),
{
    lemma_p384_val7_lt_p448(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11));
    let s1 = lemma_cios_r5_mulb(code, code_base, exts, s0);
    let (s2, q) = lemma_cios_r5_mulm(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 270, s0, s1, s2, 23, 27);
    let m = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64));
    let b = val6(spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 0u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 8u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 16u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 24u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 32u64) as u64), spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDI) + 40u64) as u64));
    let ai = spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 40u64) as u64);
    lemma_p384_pow_rels();
    lemma_cios_round_invariant(
        val7(spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11)), ai, b, q, m,
        val7(spec_reg64(s2, REG_R14), spec_reg64(s2, REG_RAX), spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), spec_reg64(s2, REG_R12)),
        (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 0u64) as u64) as nat) + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 8u64) as u64) as nat) * p64() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 16u64) as u64) as nat) * p128() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 24u64) as u64) as nat) * p192() + (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RBX) + 32u64) as u64) as nat) * p256(), p320(),
    );
    s2
}


#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_final_sub_sbb(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1745u64),
        spec_reg64(s0, REG_RDX) == spec_reg64(s0, REG_R14),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 320, s0, 12) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1787u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RAX) == spec_reg64(s0, REG_RAX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        val7(
            spec_reg64(s, REG_RDX), spec_reg64(s, REG_RCX), spec_reg64(s, REG_RBX),
            spec_reg64(s, REG_RBP), spec_reg64(s, REG_RDI), spec_reg64(s, REG_R15), spec_reg64(s, REG_R12),
        ) + val6(
            spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)),
            spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64),
            spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64),
            spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64),
            spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64),
            spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64),
        ) == val7(
            spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
            spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        ) + (if s.flags.cf { 1nat } else { 0nat }) * p448(),
{
    let m_ptr = spec_reg64(s0, REG_RSI);
    let s_320 = s0;
    // [320] off=1745 (0x6d1) len=3: mov    rcx,rax
    lemma_decode_mov_rr64(code, 1745, s_320.rip, REG_RCX, REG_RAX);
    let s_321 = lemma_step_mov_rr64(code, code_base, exts[320], s_320, 3usize, REG_RCX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_320, s_321, 0);
    // [321] off=1748 (0x6d4) len=3: mov    rbx,r8
    lemma_decode_mov_rr64(code, 1748, s_321.rip, REG_RBX, REG_R8);
    let s_322 = lemma_step_mov_rr64(code, code_base, exts[321], s_321, 3usize, REG_RBX, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_321, s_322, 1);
    // [322] off=1751 (0x6d7) len=3: mov    rbp,r9
    lemma_decode_mov_rr64(code, 1751, s_322.rip, REG_RBP, REG_R9);
    let s_323 = lemma_step_mov_rr64(code, code_base, exts[322], s_322, 3usize, REG_RBP, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_322, s_323, 2);
    // [323] off=1754 (0x6da) len=3: mov    rdi,r10
    lemma_decode_mov_rr64(code, 1754, s_323.rip, REG_RDI, REG_R10);
    let s_324 = lemma_step_mov_rr64(code, code_base, exts[323], s_323, 3usize, REG_RDI, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_323, s_324, 3);
    // [324] off=1757 (0x6dd) len=3: mov    r15,r11
    lemma_decode_mov_rr64(code, 1757, s_324.rip, REG_R15, REG_R11);
    let s_325 = lemma_step_mov_rr64(code, code_base, exts[324], s_324, 3usize, REG_R15, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_324, s_325, 4);
    lemma_mem_range_readable_subrange(s_325, m_ptr, 48, (m_ptr + 0u64) as u64, 8);
    // [325] off=1760 (0x6e0) len=3: sub    rdx,QWORD PTR [rsi]
    lemma_decode_alu_rm64_base_disp(code, 1760, s_325.rip, 0x2bu8, AluOp::Sub, REG_RDX, REG_RSI, 0i8, false);
    let s_326 = lemma_step_alu_reg_dst(code, code_base, exts[325], s_325, 3usize, AluOp::Sub, Width::W64, true, REG_RDX, Operand::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }), spec_read_u64_mem(s_325.mem, spec_reg64(s_325, REG_RSI).wrapping_add((0i64) as u64)), Some((spec_reg64(s_325, REG_RSI).wrapping_add((0i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_325, s_326, 5);
    lemma_mem_range_readable_subrange(s_326, m_ptr, 48, (m_ptr + 8u64) as u64, 8);
    // [326] off=1763 (0x6e3) len=4: sbb    rcx,QWORD PTR [rsi+0x8]
    lemma_decode_alu_rm64_base_disp(code, 1763, s_326.rip, 0x1bu8, AluOp::Sbb, REG_RCX, REG_RSI, 8i8, true);
    let s_327 = lemma_step_alu_reg_dst(code, code_base, exts[326], s_326, 4usize, AluOp::Sbb, Width::W64, true, REG_RCX, Operand::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_326.mem, spec_reg64(s_326, REG_RSI).wrapping_add((8i64) as u64)), Some((spec_reg64(s_326, REG_RSI).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_326, s_327, 6);
    lemma_mem_range_readable_subrange(s_327, m_ptr, 48, (m_ptr + 16u64) as u64, 8);
    // [327] off=1767 (0x6e7) len=4: sbb    rbx,QWORD PTR [rsi+0x10]
    lemma_decode_alu_rm64_base_disp(code, 1767, s_327.rip, 0x1bu8, AluOp::Sbb, REG_RBX, REG_RSI, 16i8, true);
    let s_328 = lemma_step_alu_reg_dst(code, code_base, exts[327], s_327, 4usize, AluOp::Sbb, Width::W64, true, REG_RBX, Operand::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_327.mem, spec_reg64(s_327, REG_RSI).wrapping_add((16i64) as u64)), Some((spec_reg64(s_327, REG_RSI).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_327, s_328, 7);
    lemma_mem_range_readable_subrange(s_328, m_ptr, 48, (m_ptr + 24u64) as u64, 8);
    // [328] off=1771 (0x6eb) len=4: sbb    rbp,QWORD PTR [rsi+0x18]
    lemma_decode_alu_rm64_base_disp(code, 1771, s_328.rip, 0x1bu8, AluOp::Sbb, REG_RBP, REG_RSI, 24i8, true);
    let s_329 = lemma_step_alu_reg_dst(code, code_base, exts[328], s_328, 4usize, AluOp::Sbb, Width::W64, true, REG_RBP, Operand::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_328.mem, spec_reg64(s_328, REG_RSI).wrapping_add((24i64) as u64)), Some((spec_reg64(s_328, REG_RSI).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_328, s_329, 8);
    lemma_mem_range_readable_subrange(s_329, m_ptr, 48, (m_ptr + 32u64) as u64, 8);
    // [329] off=1775 (0x6ef) len=4: sbb    rdi,QWORD PTR [rsi+0x20]
    lemma_decode_alu_rm64_base_disp(code, 1775, s_329.rip, 0x1bu8, AluOp::Sbb, REG_RDI, REG_RSI, 32i8, true);
    let s_330 = lemma_step_alu_reg_dst(code, code_base, exts[329], s_329, 4usize, AluOp::Sbb, Width::W64, true, REG_RDI, Operand::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_329.mem, spec_reg64(s_329, REG_RSI).wrapping_add((32i64) as u64)), Some((spec_reg64(s_329, REG_RSI).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_329, s_330, 9);
    lemma_mem_range_readable_subrange(s_330, m_ptr, 48, (m_ptr + 40u64) as u64, 8);
    // [330] off=1779 (0x6f3) len=4: sbb    r15,QWORD PTR [rsi+0x28]
    lemma_decode_alu_rm64_base_disp(code, 1779, s_330.rip, 0x1bu8, AluOp::Sbb, REG_R15, REG_RSI, 40i8, true);
    let s_331 = lemma_step_alu_reg_dst(code, code_base, exts[330], s_330, 4usize, AluOp::Sbb, Width::W64, true, REG_R15, Operand::Mem(MemAddr { base: Some(REG_RSI), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_330.mem, spec_reg64(s_330, REG_RSI).wrapping_add((40i64) as u64)), Some((spec_reg64(s_330, REG_RSI).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_330, s_331, 10);
    // [331] off=1783 (0x6f7) len=4: sbb    r12,0x0
    lemma_decode_sbb_r64_zero(code, 1783, s_331.rip, REG_R12);
    let s_332 = lemma_step_alu_reg_dst(code, code_base, exts[331], s_331, 4usize, AluOp::Sbb, Width::W64, true, REG_R12, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 320, s0, s_331, s_332, 11);
    lemma_sub7_borrow_chain(
        spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
        spec_reg64(s_326, REG_RDX), b2n(s_326.flags.cf),
        spec_reg64(s_327, REG_RCX), b2n(s_327.flags.cf),
        spec_reg64(s_328, REG_RBX), b2n(s_328.flags.cf),
        spec_reg64(s_329, REG_RBP), b2n(s_329.flags.cf),
        spec_reg64(s_330, REG_RDI), b2n(s_330.flags.cf),
        spec_reg64(s_331, REG_R15), b2n(s_331.flags.cf),
        spec_reg64(s_332, REG_R12), b2n(s_332.flags.cf),
    );
    s_332
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_final_sub_cmov(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1787u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 332, s0, 6) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1811u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R14) == if s0.flags.cf { spec_reg64(s0, REG_R14) } else { spec_reg64(s0, REG_RDX) },
        spec_reg64(s, REG_RAX) == if s0.flags.cf { spec_reg64(s0, REG_RAX) } else { spec_reg64(s0, REG_RCX) },
        spec_reg64(s, REG_R8) == if s0.flags.cf { spec_reg64(s0, REG_R8) } else { spec_reg64(s0, REG_RBX) },
        spec_reg64(s, REG_R9) == if s0.flags.cf { spec_reg64(s0, REG_R9) } else { spec_reg64(s0, REG_RBP) },
        spec_reg64(s, REG_R10) == if s0.flags.cf { spec_reg64(s0, REG_R10) } else { spec_reg64(s0, REG_RDI) },
        spec_reg64(s, REG_R11) == if s0.flags.cf { spec_reg64(s0, REG_R11) } else { spec_reg64(s0, REG_R15) },
{
    let s_332 = s0;
    // [332] off=1787 (0x6fb) len=4: cmovae r14,rdx
    lemma_decode_cmovcc_rr64(code, 1787, s_332.rip, 3u8, REG_R14, REG_RDX);
    let s_333 = lemma_step_cmovcc_rr64(code, code_base, exts[332], s_332, 4usize, 3u8, REG_R14, REG_RDX);
    lemma_exec_snoc(code, code_base, exts, 332, s0, s_332, s_333, 0);
    // [333] off=1791 (0x6ff) len=4: cmovae rax,rcx
    lemma_decode_cmovcc_rr64(code, 1791, s_333.rip, 3u8, REG_RAX, REG_RCX);
    let s_334 = lemma_step_cmovcc_rr64(code, code_base, exts[333], s_333, 4usize, 3u8, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 332, s0, s_333, s_334, 1);
    // [334] off=1795 (0x703) len=4: cmovae r8,rbx
    lemma_decode_cmovcc_rr64(code, 1795, s_334.rip, 3u8, REG_R8, REG_RBX);
    let s_335 = lemma_step_cmovcc_rr64(code, code_base, exts[334], s_334, 4usize, 3u8, REG_R8, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, 332, s0, s_334, s_335, 2);
    // [335] off=1799 (0x707) len=4: cmovae r9,rbp
    lemma_decode_cmovcc_rr64(code, 1799, s_335.rip, 3u8, REG_R9, REG_RBP);
    let s_336 = lemma_step_cmovcc_rr64(code, code_base, exts[335], s_335, 4usize, 3u8, REG_R9, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, 332, s0, s_335, s_336, 3);
    // [336] off=1803 (0x70b) len=4: cmovae r10,rdi
    lemma_decode_cmovcc_rr64(code, 1803, s_336.rip, 3u8, REG_R10, REG_RDI);
    let s_337 = lemma_step_cmovcc_rr64(code, code_base, exts[336], s_336, 4usize, 3u8, REG_R10, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 332, s0, s_336, s_337, 4);
    // [337] off=1807 (0x70f) len=4: cmovae r11,r15
    lemma_decode_cmovcc_rr64(code, 1807, s_337.rip, 3u8, REG_R11, REG_R15);
    let s_338 = lemma_step_cmovcc_rr64(code, code_base, exts[337], s_337, 4usize, 3u8, REG_R11, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 332, s0, s_337, s_338, 5);
    s_338
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_final_sub(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1745u64),
        spec_reg64(s0, REG_RDX) == spec_reg64(s0, REG_R14),
        (spec_reg64(s0, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 48),
        ({
            let m = val6(
                spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64),
            );
            let t = val7(
                spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
                spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
            );
            m > 0
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 320, s0, 18) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1811u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        ({
            let m = val6(
                spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSI)),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 8u64) as u64),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 16u64) as u64),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 24u64) as u64),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 32u64) as u64),
                spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSI) + 40u64) as u64),
            );
            let t = val7(
                spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
                spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
            );
            let out = val6(
                spec_reg64(s, REG_R14), spec_reg64(s, REG_RAX), spec_reg64(s, REG_R8),
                spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11),
            );
            t < 2 * m ==> (out < m && out % m == t % m)
        }),
{
    let s1 = lemma_mont_final_sub_sbb(code, code_base, exts, s0);
    let s2 = lemma_mont_final_sub_cmov(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 320, s0, s1, s2, 12, 6);
    let m_ptr = spec_reg64(s0, REG_RSI);
    let m = val6(
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
    );
    lemma_val6_lt_p384(
        spec_read_u64_mem(s0.mem, m_ptr),
        spec_read_u64_mem(s0.mem, (m_ptr + 8u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 16u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 24u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 32u64) as u64),
        spec_read_u64_mem(s0.mem, (m_ptr + 40u64) as u64),
    );
    lemma_p384_val7_lt_p448(
        spec_reg64(s1, REG_RDX), spec_reg64(s1, REG_RCX), spec_reg64(s1, REG_RBX),
        spec_reg64(s1, REG_RBP), spec_reg64(s1, REG_RDI), spec_reg64(s1, REG_R15), spec_reg64(s1, REG_R12),
    );
    let t_v = val7(
        spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
    );
    if t_v < 2 * m {
        lemma_cios_final_sub_math(
            t_v,
            m,
            val7(spec_reg64(s1, REG_RDX), spec_reg64(s1, REG_RCX), spec_reg64(s1, REG_RBX),
                 spec_reg64(s1, REG_RBP), spec_reg64(s1, REG_RDI), spec_reg64(s1, REG_R15), spec_reg64(s1, REG_R12)),
            s1.flags.cf,
        );
        if !s1.flags.cf {
            lemma_p384_val7_hi_zero(
                spec_reg64(s1, REG_RDX), spec_reg64(s1, REG_RCX), spec_reg64(s1, REG_RBX),
                spec_reg64(s1, REG_RBP), spec_reg64(s1, REG_RDI), spec_reg64(s1, REG_R15), spec_reg64(s1, REG_R12),
            );
        } else {
            lemma_p384_val7_hi_zero(
                spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_R8),
                spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
            );
        }
    }
    s2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_store(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, out_ptr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1811u64),
        (spec_reg64(s0, REG_RSP) as nat) + 112 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 104u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 104u64) as u64) == out_ptr,
        spec_mem_range_writable(s0, out_ptr, 48),
    ensures
        spec_exec_n_from(code, code_base, exts, 338, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1839u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_read_u64_mem(s.mem, out_ptr) == spec_reg64(s0, REG_R14),
        spec_read_u64_mem(s.mem, (out_ptr + 8u64) as u64) == spec_reg64(s0, REG_RAX),
        spec_read_u64_mem(s.mem, (out_ptr + 16u64) as u64) == spec_reg64(s0, REG_R8),
        spec_read_u64_mem(s.mem, (out_ptr + 24u64) as u64) == spec_reg64(s0, REG_R9),
        spec_read_u64_mem(s.mem, (out_ptr + 32u64) as u64) == spec_reg64(s0, REG_R10),
        spec_read_u64_mem(s.mem, (out_ptr + 40u64) as u64) == spec_reg64(s0, REG_R11),
        spec_mem_eq_outside(s0.mem, s.mem, out_ptr, 48),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_338 = s0;
    lemma_mem_range_readable_subrange(s_338, (sb + 104u64) as u64, 8, (sb + 104u64) as u64, 8);
    lemma_decode_mov_rm64_rsp_disp(code, 1811, s_338.rip, REG_RDX, 104i8, true);
    let s_339 = lemma_step_mov_rm64(code, code_base, exts[338], s_338, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 104i64, rip_rel: false }, spec_reg64(s_338, REG_RSP).wrapping_add(104u64));
    lemma_exec_snoc(code, code_base, exts, 338, s0, s_338, s_339, 0);

    lemma_mem_range_writable_subrange(s_339, out_ptr, 48, (out_ptr + 0u64) as u64, 8);
    // [339] off=1816 (0x718) len=3: mov    QWORD PTR [rdx],r14
    lemma_decode_mov_mr64_base_disp(code, 1816, s_339.rip, REG_RDX, 0i8, REG_R14, false);
    let s_340 = lemma_step_mov_mr64(code, code_base, exts[339], s_339, 3usize, MemAddr { base: Some(REG_RDX), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_339, REG_RDX).wrapping_add((0i64) as u64), REG_R14);
    lemma_exec_snoc(code, code_base, exts, 339, s_339, s_339, s_340, 0);
    lemma_mem_eq_outside_write_u64(s_339.mem, (out_ptr + 0u64) as u64, spec_reg64(s_339, REG_R14), out_ptr, 48);
    lemma_mem_eq_outside_trans(s_339.mem, s_339.mem, s_340.mem, out_ptr, 48);
    lemma_mem_range_writable_subrange(s_340, out_ptr, 48, (out_ptr + 8u64) as u64, 8);
    // [340] off=1819 (0x71b) len=4: mov    QWORD PTR [rdx+0x8],rax
    lemma_decode_mov_mr64_base_disp(code, 1819, s_340.rip, REG_RDX, 8i8, REG_RAX, true);
    let s_341 = lemma_step_mov_mr64(code, code_base, exts[340], s_340, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_340, REG_RDX).wrapping_add((8i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 339, s_339, s_340, s_341, 1);
    lemma_mem_eq_outside_write_u64(s_340.mem, (out_ptr + 8u64) as u64, spec_reg64(s_340, REG_RAX), out_ptr, 48);
    lemma_mem_eq_outside_trans(s_339.mem, s_340.mem, s_341.mem, out_ptr, 48);
    lemma_mem_range_writable_subrange(s_341, out_ptr, 48, (out_ptr + 16u64) as u64, 8);
    // [341] off=1823 (0x71f) len=4: mov    QWORD PTR [rdx+0x10],r8
    lemma_decode_mov_mr64_base_disp(code, 1823, s_341.rip, REG_RDX, 16i8, REG_R8, true);
    let s_342 = lemma_step_mov_mr64(code, code_base, exts[341], s_341, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_341, REG_RDX).wrapping_add((16i64) as u64), REG_R8);
    lemma_exec_snoc(code, code_base, exts, 339, s_339, s_341, s_342, 2);
    lemma_mem_eq_outside_write_u64(s_341.mem, (out_ptr + 16u64) as u64, spec_reg64(s_341, REG_R8), out_ptr, 48);
    lemma_mem_eq_outside_trans(s_339.mem, s_341.mem, s_342.mem, out_ptr, 48);
    lemma_mem_range_writable_subrange(s_342, out_ptr, 48, (out_ptr + 24u64) as u64, 8);
    // [342] off=1827 (0x723) len=4: mov    QWORD PTR [rdx+0x18],r9
    lemma_decode_mov_mr64_base_disp(code, 1827, s_342.rip, REG_RDX, 24i8, REG_R9, true);
    let s_343 = lemma_step_mov_mr64(code, code_base, exts[342], s_342, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_342, REG_RDX).wrapping_add((24i64) as u64), REG_R9);
    lemma_exec_snoc(code, code_base, exts, 339, s_339, s_342, s_343, 3);
    lemma_mem_eq_outside_write_u64(s_342.mem, (out_ptr + 24u64) as u64, spec_reg64(s_342, REG_R9), out_ptr, 48);
    lemma_mem_eq_outside_trans(s_339.mem, s_342.mem, s_343.mem, out_ptr, 48);
    lemma_mem_range_writable_subrange(s_343, out_ptr, 48, (out_ptr + 32u64) as u64, 8);
    // [343] off=1831 (0x727) len=4: mov    QWORD PTR [rdx+0x20],r10
    lemma_decode_mov_mr64_base_disp(code, 1831, s_343.rip, REG_RDX, 32i8, REG_R10, true);
    let s_344 = lemma_step_mov_mr64(code, code_base, exts[343], s_343, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_343, REG_RDX).wrapping_add((32i64) as u64), REG_R10);
    lemma_exec_snoc(code, code_base, exts, 339, s_339, s_343, s_344, 4);
    lemma_mem_eq_outside_write_u64(s_343.mem, (out_ptr + 32u64) as u64, spec_reg64(s_343, REG_R10), out_ptr, 48);
    lemma_mem_eq_outside_trans(s_339.mem, s_343.mem, s_344.mem, out_ptr, 48);
    lemma_mem_range_writable_subrange(s_344, out_ptr, 48, (out_ptr + 40u64) as u64, 8);
    // [344] off=1835 (0x72b) len=4: mov    QWORD PTR [rdx+0x28],r11
    lemma_decode_mov_mr64_base_disp(code, 1835, s_344.rip, REG_RDX, 40i8, REG_R11, true);
    let s_345 = lemma_step_mov_mr64(code, code_base, exts[344], s_344, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 40i64, rip_rel: false }, spec_reg64(s_344, REG_RDX).wrapping_add((40i64) as u64), REG_R11);
    lemma_exec_snoc(code, code_base, exts, 339, s_339, s_344, s_345, 5);
    lemma_mem_eq_outside_write_u64(s_344.mem, (out_ptr + 40u64) as u64, spec_reg64(s_344, REG_R11), out_ptr, 48);
    lemma_mem_eq_outside_trans(s_339.mem, s_344.mem, s_345.mem, out_ptr, 48);
    lemma_exec_seq(code, code_base, exts, 338, s0, s_339, s_345, 1, 6);
    lemma_read_write_mem64_same(s_339.mem, out_ptr, spec_reg64(s0, REG_R14));
    lemma_read_write_mem64_disjoint(s_340.mem, (out_ptr + 8u64) as u64, out_ptr, spec_reg64(s0, REG_RAX));
    lemma_read_write_mem64_disjoint(s_341.mem, (out_ptr + 16u64) as u64, out_ptr, spec_reg64(s0, REG_R8));
    lemma_read_write_mem64_disjoint(s_342.mem, (out_ptr + 24u64) as u64, out_ptr, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_343.mem, (out_ptr + 32u64) as u64, out_ptr, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_344.mem, (out_ptr + 40u64) as u64, out_ptr, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_340.mem, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_RAX));
    lemma_read_write_mem64_disjoint(s_341.mem, (out_ptr + 16u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_R8));
    lemma_read_write_mem64_disjoint(s_342.mem, (out_ptr + 24u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_343.mem, (out_ptr + 32u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_344.mem, (out_ptr + 40u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_341.mem, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_R8));
    lemma_read_write_mem64_disjoint(s_342.mem, (out_ptr + 24u64) as u64, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_343.mem, (out_ptr + 32u64) as u64, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_344.mem, (out_ptr + 40u64) as u64, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_342.mem, (out_ptr + 24u64) as u64, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_343.mem, (out_ptr + 32u64) as u64, (out_ptr + 24u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_344.mem, (out_ptr + 40u64) as u64, (out_ptr + 24u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_343.mem, (out_ptr + 32u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_344.mem, (out_ptr + 40u64) as u64, (out_ptr + 32u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_344.mem, (out_ptr + 40u64) as u64, spec_reg64(s0, REG_R11));
    s_345
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_epilogue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1839u64),
        (spec_reg64(s0, REG_RSP) as nat) + 72 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 72),
    ensures
        spec_exec_n_from(code, code_base, exts, 345, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_add(72u64),
        s.rip == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 64u64) as u64),
        spec_reg64(s, REG_R15) == spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)),
        spec_reg64(s, REG_R14) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 8u64) as u64),
        spec_reg64(s, REG_R13) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 16u64) as u64),
        spec_reg64(s, REG_R12) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 24u64) as u64),
        spec_reg64(s, REG_RSI) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 32u64) as u64),
        spec_reg64(s, REG_RDI) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64),
        spec_reg64(s, REG_RBP) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 48u64) as u64),
        spec_reg64(s, REG_RBX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 56u64) as u64),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_345 = s0;
    lemma_mem_range_readable_subrange(s_345, sb, 72, spec_reg64(s_345, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1839, s_345.rip, REG_R15);
    let s_346 = lemma_step_pop_reg(code, code_base, exts[345], s_345, 2usize, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_345, s_346, 0);
    lemma_mem_range_readable_subrange(s_346, sb, 72, spec_reg64(s_346, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1841, s_346.rip, REG_R14);
    let s_347 = lemma_step_pop_reg(code, code_base, exts[346], s_346, 2usize, REG_R14);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_346, s_347, 1);
    lemma_mem_range_readable_subrange(s_347, sb, 72, spec_reg64(s_347, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1843, s_347.rip, REG_R13);
    let s_348 = lemma_step_pop_reg(code, code_base, exts[347], s_347, 2usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_347, s_348, 2);
    lemma_mem_range_readable_subrange(s_348, sb, 72, spec_reg64(s_348, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1845, s_348.rip, REG_R12);
    let s_349 = lemma_step_pop_reg(code, code_base, exts[348], s_348, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_348, s_349, 3);
    lemma_mem_range_readable_subrange(s_349, sb, 72, spec_reg64(s_349, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1847, s_349.rip, REG_RSI);
    let s_350 = lemma_step_pop_reg(code, code_base, exts[349], s_349, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_349, s_350, 4);
    lemma_mem_range_readable_subrange(s_350, sb, 72, spec_reg64(s_350, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1848, s_350.rip, REG_RDI);
    let s_351 = lemma_step_pop_reg(code, code_base, exts[350], s_350, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_350, s_351, 5);
    lemma_mem_range_readable_subrange(s_351, sb, 72, spec_reg64(s_351, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1849, s_351.rip, REG_RBP);
    let s_352 = lemma_step_pop_reg(code, code_base, exts[351], s_351, 1usize, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_351, s_352, 6);
    lemma_mem_range_readable_subrange(s_352, sb, 72, spec_reg64(s_352, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1850, s_352.rip, REG_RBX);
    let s_353 = lemma_step_pop_reg(code, code_base, exts[352], s_352, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_352, s_353, 7);
    lemma_mem_range_readable_subrange(s_353, sb, 72, spec_reg64(s_353, REG_RSP), 8);
    lemma_decode_ret(code, 1851, s_353.rip);
    let s_354 = lemma_step_ret(code, code_base, exts[353], s_353, 1usize);
    lemma_exec_snoc(code, code_base, exts, 345, s0, s_353, s_354, 8);
    s_354
}

pub open spec fn spec_read_u64_array_6(mem: Map<u64, u8>, addr: u64) -> U384x64 {
    [
        spec_read_u64_mem(mem, addr),
        spec_read_u64_mem(mem, (addr + 8u64) as u64),
        spec_read_u64_mem(mem, (addr + 16u64) as u64),
        spec_read_u64_mem(mem, (addr + 24u64) as u64),
        spec_read_u64_mem(mem, (addr + 32u64) as u64),
        spec_read_u64_mem(mem, (addr + 40u64) as u64),
    ]
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_rounds_0_2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s1: SpecConcreteState,
) -> (r2: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        s1.regs.len() == 128,
        s1.rip == code_base.wrapping_add(48u64),
        !s1.flags.cf && !s1.flags.of,
        spec_reg64(s1, REG_R8) == 0u64,
        spec_reg64(s1, REG_R9) == 0u64,
        spec_reg64(s1, REG_R10) == 0u64,
        spec_reg64(s1, REG_R11) == 0u64,
        spec_reg64(s1, REG_R12) == 0u64,
        spec_reg64(s1, REG_R13) == 0u64,
        spec_reg64(s1, REG_R14) == 0u64,
        spec_reg64(s1, REG_RAX) == 0u64,
        (spec_reg64(s1, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s1, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s1, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s1, spec_reg64(s1, REG_RBX), 48),
        spec_mem_range_readable(s1, spec_reg64(s1, REG_RDI), 48),
        spec_mem_range_readable(s1, spec_reg64(s1, REG_RSI), 48),
        ({
            let m = spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RSI));
            let b = spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RDI));
            spec_u384x64_val(&m) > 0
                && ((m@[0] as nat) * (spec_reg64(s1, REG_RBP) as nat) + 1) % p64() == 0
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 20, s1, 150) == Some(r2),
        r2.regs.len() == 128,
        r2.ymm == s1.ymm,
        r2.rip == code_base.wrapping_add(896u64),
        r2.mem == s1.mem,
        spec_perms_eq(s1, r2),
        spec_reg64(r2, REG_RSP) == spec_reg64(s1, REG_RSP),
        spec_reg64(r2, REG_RBX) == spec_reg64(s1, REG_RBX),
        spec_reg64(r2, REG_RDI) == spec_reg64(s1, REG_RDI),
        spec_reg64(r2, REG_RSI) == spec_reg64(s1, REG_RSI),
        spec_reg64(r2, REG_RBP) == spec_reg64(s1, REG_RBP),
        !r2.flags.cf && !r2.flags.of,
        spec_reg64(r2, REG_R10) == 0u64,
        ({
            let a = spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RBX));
            let b = spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RDI));
            let m = spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RSI));
            let t_out = val7(
                spec_reg64(r2, REG_R11), spec_reg64(r2, REG_R12), spec_reg64(r2, REG_R13),
                spec_reg64(r2, REG_R14), spec_reg64(r2, REG_RAX), spec_reg64(r2, REG_R8),
                spec_reg64(r2, REG_R9),
            );
            (spec_u384x64_val(&b) < spec_u384x64_val(&m) ==> t_out < 2 * spec_u384x64_val(&m))
                && (t_out * p192()) % spec_u384x64_val(&m)
                    == (((a@[0] as nat) + (a@[1] as nat) * p64() + (a@[2] as nat) * p128()) * spec_u384x64_val(&b)) % spec_u384x64_val(&m)
        }),
{
    let a = spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RBX));
    let b = spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RDI));
    let m = spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RSI));
    lemma_val6_eq_u384x64_val(b);
    lemma_val6_eq_u384x64_val(m);
    let r0 = lemma_cios_round_0(code, code_base, exts, s1);
    let r1 = lemma_cios_round_1(code, code_base, exts, r0);
    lemma_exec_seq(code, code_base, exts, 20, s1, r0, r1, 50, 50);
    let r2 = lemma_cios_round_2(code, code_base, exts, r1);
    lemma_exec_seq(code, code_base, exts, 20, s1, r1, r2, 100, 50);
    r2
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cios_rounds_3_5(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, r2: SpecConcreteState,
) -> (r5: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        r2.regs.len() == 128,
        r2.rip == code_base.wrapping_add(896u64),
        !r2.flags.cf && !r2.flags.of,
        spec_reg64(r2, REG_R10) == 0u64,
        (spec_reg64(r2, REG_RBX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(r2, REG_RDI) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(r2, REG_RSI) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(r2, spec_reg64(r2, REG_RBX), 48),
        spec_mem_range_readable(r2, spec_reg64(r2, REG_RDI), 48),
        spec_mem_range_readable(r2, spec_reg64(r2, REG_RSI), 48),
        ({
            let a = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RBX));
            let b = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RDI));
            let m = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RSI));
            let t_in = val7(
                spec_reg64(r2, REG_R11), spec_reg64(r2, REG_R12), spec_reg64(r2, REG_R13),
                spec_reg64(r2, REG_R14), spec_reg64(r2, REG_RAX), spec_reg64(r2, REG_R8),
                spec_reg64(r2, REG_R9),
            );
            spec_u384x64_val(&m) > 0
                && ((m@[0] as nat) * (spec_reg64(r2, REG_RBP) as nat) + 1) % p64() == 0
                && (t_in * p192()) % spec_u384x64_val(&m)
                    == (((a@[0] as nat) + (a@[1] as nat) * p64() + (a@[2] as nat) * p128()) * spec_u384x64_val(&b)) % spec_u384x64_val(&m)
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 170, r2, 150) == Some(r5),
        r5.regs.len() == 128,
        r5.ymm == r2.ymm,
        r5.rip == code_base.wrapping_add(1745u64),
        r5.mem == r2.mem,
        spec_perms_eq(r2, r5),
        spec_reg64(r5, REG_RSP) == spec_reg64(r2, REG_RSP),
        spec_reg64(r5, REG_RBX) == spec_reg64(r2, REG_RBX),
        spec_reg64(r5, REG_RDI) == spec_reg64(r2, REG_RDI),
        spec_reg64(r5, REG_RSI) == spec_reg64(r2, REG_RSI),
        spec_reg64(r5, REG_RBP) == spec_reg64(r2, REG_RBP),
        spec_reg64(r5, REG_RDX) == spec_reg64(r5, REG_R14),
        ({
            let a = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RBX));
            let b = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RDI));
            let m = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RSI));
            let t_out = val7(
                spec_reg64(r5, REG_R14), spec_reg64(r5, REG_RAX), spec_reg64(r5, REG_R8),
                spec_reg64(r5, REG_R9), spec_reg64(r5, REG_R10), spec_reg64(r5, REG_R11),
                spec_reg64(r5, REG_R12),
            );
            ((spec_u384x64_val(&b) < spec_u384x64_val(&m)
                && val7(
                    spec_reg64(r2, REG_R11), spec_reg64(r2, REG_R12), spec_reg64(r2, REG_R13),
                    spec_reg64(r2, REG_R14), spec_reg64(r2, REG_RAX), spec_reg64(r2, REG_R8),
                    spec_reg64(r2, REG_R9),
                ) < 2 * spec_u384x64_val(&m)) ==> t_out < 2 * spec_u384x64_val(&m))
                && (t_out * p384()) % spec_u384x64_val(&m)
                    == (spec_u384x64_val(&a) * spec_u384x64_val(&b)) % spec_u384x64_val(&m)
        }),
{
    let a = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RBX));
    let b = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RDI));
    let m = spec_read_u64_array_6(r2.mem, spec_reg64(r2, REG_RSI));
    lemma_val6_eq_u384x64_val(a);
    lemma_val6_eq_u384x64_val(b);
    lemma_val6_eq_u384x64_val(m);
    let r3 = lemma_cios_round_3(code, code_base, exts, r2);
    let r4 = lemma_cios_round_4(code, code_base, exts, r3);
    lemma_exec_seq(code, code_base, exts, 170, r2, r3, r4, 50, 50);
    let r5 = lemma_cios_round_5(code, code_base, exts, r4);
    lemma_exec_seq(code, code_base, exts, 170, r2, r4, r5, 100, 50);
    r5
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_stage_prologue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
    ret_addr: u64, out_ptr: u64,
) -> (s1: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        spec_win64_entry(s0, code_base, ret_addr, 64),
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64) == out_ptr,
        (spec_reg64(s0, REG_RCX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_R8) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R8), 48),
        spec_mem_range_writable(s0, out_ptr, 48),
        spec_ranges_disjoint(out_ptr, 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 112),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 64),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 64),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 64),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 20) == Some(s1),
        s1.regs.len() == 128,
        s1.ymm == s0.ymm,
        s1.rip == code_base.wrapping_add(48u64),
        spec_perms_eq(s0, s1),
        !s1.flags.cf && !s1.flags.of,
        spec_reg64(s1, REG_RSP) == (spec_reg64(s0, REG_RSP) - 64u64) as u64,
        spec_reg64(s1, REG_RBX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s1, REG_RDI) == spec_reg64(s0, REG_RDX),
        spec_reg64(s1, REG_RSI) == spec_reg64(s0, REG_R8),
        spec_reg64(s1, REG_RBP) == spec_reg64(s0, REG_R9),
        spec_reg64(s1, REG_R8) == 0u64,
        spec_reg64(s1, REG_R9) == 0u64,
        spec_reg64(s1, REG_R10) == 0u64,
        spec_reg64(s1, REG_R11) == 0u64,
        spec_reg64(s1, REG_R12) == 0u64,
        spec_reg64(s1, REG_R13) == 0u64,
        spec_reg64(s1, REG_R14) == 0u64,
        spec_reg64(s1, REG_RAX) == 0u64,
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) - 16u64) as u64) == spec_reg64(s0, REG_RBP),
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) - 24u64) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) - 40u64) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) - 48u64) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) - 56u64) as u64) == spec_reg64(s0, REG_R14),
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) - 64u64) as u64) == spec_reg64(s0, REG_R15),
        spec_read_u64_mem(s1.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64) == out_ptr,
        spec_read_u64_mem(s1.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RBX)) == spec_read_u64_array_6(s0.mem, spec_reg64(s0, REG_RCX)),
        spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RDI)) == spec_read_u64_array_6(s0.mem, spec_reg64(s0, REG_RDX)),
        spec_read_u64_array_6(s1.mem, spec_reg64(s1, REG_RSI)) == spec_read_u64_array_6(s0.mem, spec_reg64(s0, REG_R8)),
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) - 64u64) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat))
                ==> s1.mem[addr] == s0.mem[addr],
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 64u64) as u64;
    lemma_mem_range_writable_subrange(s0, sb, 64, (rsp0 - 32u64) as u64, 32);
    let s0a = lemma_mont_phase0a(code, code_base, exts, s0);
    lemma_mem_range_writable_subrange(s0a, sb, 64, sb, 32);
    let s0b = lemma_mont_phase0b(code, code_base, exts, s0a);
    lemma_exec_seq(code, code_base, exts, 0, s0, s0a, s0b, 4, 4);
    let s1 = lemma_mont_phase0c(code, code_base, exts, s0b);
    lemma_exec_seq(code, code_base, exts, 0, s0, s0b, s1, 8, 12);
    lemma_mem_eq_outside_mono(s0.mem, s0a.mem, (rsp0 - 32u64) as u64, 32, sb, 64);
    lemma_mem_eq_outside_mono(s0a.mem, s0b.mem, sb, 32, sb, 64);
    lemma_mem_eq_outside_trans(s0.mem, s0a.mem, s0b.mem, sb, 64);
    s1
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_mont_stage_finish(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, r5: SpecConcreteState,
    ret_addr: u64, out_ptr: u64, m: U384x64,
) -> (s_end: SpecConcreteState)
    requires
        code == UWS_U384_MONT_MUL_BMI2_ADX_BYTES@,
        spec_win64_entry(s0, code_base, ret_addr, 64),
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        r5.regs.len() == 128,
        r5.ymm == s0.ymm,
        r5.rip == code_base.wrapping_add(1745u64),
        spec_perms_eq(s0, r5),
        spec_reg64(r5, REG_RSP) == (spec_reg64(s0, REG_RSP) - 64u64) as u64,
        spec_reg64(r5, REG_RSI) == spec_reg64(s0, REG_R8),
        spec_reg64(r5, REG_RDX) == spec_reg64(r5, REG_R14),
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_R8) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(r5, (spec_reg64(s0, REG_RSP) + 40u64) as u64, 8),
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64) == out_ptr,
        spec_read_u64_mem(r5.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) - 16u64) as u64) == spec_reg64(s0, REG_RBP),
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) - 24u64) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) - 40u64) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) - 48u64) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) - 56u64) as u64) == spec_reg64(s0, REG_R14),
        spec_read_u64_mem(r5.mem, (spec_reg64(s0, REG_RSP) - 64u64) as u64) == spec_reg64(s0, REG_R15),
        spec_mem_range_readable(r5, spec_reg64(s0, REG_R8), 48),
        spec_mem_range_writable(r5, out_ptr, 48),
        spec_ranges_disjoint(out_ptr, 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 112),
        m == spec_read_u64_array_6(r5.mem, spec_reg64(s0, REG_R8)),
        spec_u384x64_val(&m) > 0,
    ensures
        spec_exec_n_from(code, code_base, exts, 320, r5, 34) == Some(s_end),
        s_end.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s_end),
        s_end.ymm == s0.ymm,
        spec_perms_eq(s0, s_end),
        ({
            let out = spec_read_u64_array_6(s_end.mem, out_ptr);
            let t_in = val7(
                spec_reg64(r5, REG_R14), spec_reg64(r5, REG_RAX), spec_reg64(r5, REG_R8),
                spec_reg64(r5, REG_R9), spec_reg64(r5, REG_R10), spec_reg64(r5, REG_R11),
                spec_reg64(r5, REG_R12),
            );
            t_in < 2 * spec_u384x64_val(&m) ==> (
                spec_u384x64_val(&out) < spec_u384x64_val(&m)
                    && spec_u384x64_val(&out) % spec_u384x64_val(&m) == t_in % spec_u384x64_val(&m)
            )
        }),
        forall|addr: u64|
            !((out_ptr as nat) <= (addr as nat) && (addr as nat) < (out_ptr as nat) + 48)
                ==> s_end.mem[addr] == r5.mem[addr],
{
    let sb = (spec_reg64(s0, REG_RSP) - 64u64) as u64;
    lemma_val6_eq_u384x64_val(m);
    let s_sub = lemma_mont_final_sub(code, code_base, exts, r5);
    let s_st = lemma_mont_store(code, code_base, exts, s_sub, out_ptr);
    lemma_exec_seq(code, code_base, exts, 320, r5, s_sub, s_st, 18, 7);
    lemma_mem_range_readable_subrange(s_st, sb, 64, sb, 64);
    lemma_mem_range_readable_concat(s_st, sb, 64, 8);
    let s_end = lemma_mont_epilogue(code, code_base, exts, s_st);
    lemma_exec_seq(code, code_base, exts, 320, r5, s_st, s_end, 25, 9);
    let out = spec_read_u64_array_6(s_end.mem, out_ptr);
    lemma_val6_eq_u384x64_val(out);
    s_end
}

/// Full machine-code functional equivalence theorem for `uws_u384_mont_mul_bmi2_adx`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_uws_u384_mont_mul_bmi2_adx_equiv(
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
    out_ptr: u64,
) -> (s_end: SpecConcreteState)
    requires
        spec_win64_entry(s0, code_base, ret_addr, 64),
        code_base as nat + 1852 <= u64::MAX as nat + 1,
        exts.len() >= 354,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64) == out_ptr,
        (spec_reg64(s0, REG_RCX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDX) as nat) + 48 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_R8) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 48),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R8), 48),
        spec_mem_range_writable(s0, out_ptr, 48),
        spec_ranges_disjoint(out_ptr, 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 112),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 64),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 64),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), 48, (spec_reg64(s0, REG_RSP) - 64u64) as u64, 64),
        ({
            let m = spec_read_u64_array_6(s0.mem, spec_reg64(s0, REG_R8));
            spec_u384x64_val(&m) > 0
                && ((m@[0] as nat) * (spec_reg64(s0, REG_R9) as nat) + 1) % pow_64() == 0
        }),
    ensures
        spec_exec_n(UWS_U384_MONT_MUL_BMI2_ADX_BYTES@, code_base, exts, s0, 354) == Some(s_end),
        s_end.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s_end),
        s_end.ymm == s0.ymm,
        spec_perms_eq(s0, s_end),
        ({
            let a = spec_read_u64_array_6(s0.mem, spec_reg64(s0, REG_RCX));
            let b = spec_read_u64_array_6(s0.mem, spec_reg64(s0, REG_RDX));
            let m = spec_read_u64_array_6(s0.mem, spec_reg64(s0, REG_R8));
            let out = spec_read_u64_array_6(s_end.mem, out_ptr);
            spec_u384x64_val(&b) < spec_u384x64_val(&m) ==> (
                spec_u384x64_val(&out) < spec_u384x64_val(&m)
                    && (spec_u384x64_val(&out) * pow_384()) % spec_u384x64_val(&m)
                        == (spec_u384x64_val(&a) * spec_u384x64_val(&b)) % spec_u384x64_val(&m)
            )
        }),
        forall|addr: u64|
            !((out_ptr as nat) <= (addr as nat) && (addr as nat) < (out_ptr as nat) + 48)
            && !(((spec_reg64(s0, REG_RSP) - 64u64) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat))
                ==> s_end.mem[addr] == s0.mem[addr],
{
    let code = UWS_U384_MONT_MUL_BMI2_ADX_BYTES@;
    let m = spec_read_u64_array_6(s0.mem, spec_reg64(s0, REG_R8));
    lemma_p384_pow_rels();
    let s1 = lemma_mont_stage_prologue(code, code_base, exts, s0, ret_addr, out_ptr);
    let r2 = lemma_cios_rounds_0_2(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1, r2, 20, 150);
    let r5 = lemma_cios_rounds_3_5(code, code_base, exts, r2);
    lemma_exec_seq(code, code_base, exts, 0, s0, r2, r5, 170, 150);
    let s_end = lemma_mont_stage_finish(code, code_base, exts, s0, r5, ret_addr, out_ptr, m);
    lemma_exec_seq(code, code_base, exts, 0, s0, r5, s_end, 320, 34);
    let out = spec_read_u64_array_6(s_end.mem, out_ptr);
    let t5 = val7(
        spec_reg64(r5, REG_R14), spec_reg64(r5, REG_RAX), spec_reg64(r5, REG_R8),
        spec_reg64(r5, REG_R9), spec_reg64(r5, REG_R10), spec_reg64(r5, REG_R11),
        spec_reg64(r5, REG_R12),
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        spec_u384x64_val(&out) as int,
        pow_384() as int,
        spec_u384x64_val(&m) as int,
    );
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(
        t5 as int,
        pow_384() as int,
        spec_u384x64_val(&m) as int,
    );
    s_end
}

} // verus!
