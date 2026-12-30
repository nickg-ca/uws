//! Verus machine-code functional-equivalence proof for `uws_x25519_fe_mul_bmi2_adx`
//! (`263` instructions, `1111` bytes) directly over `uws-x86-ct`.
//!
//! Matches `uws_tls::simd_hs::x25519_fe_mul_bmi2_adx`:
//! - Requires `fe_bounded(&a, FE_LIMB_MAX) && fe_bounded(&b, FE_LIMB_MAX)` and valid win64 ABI entry.
//! - Quantifies over arbitrary `exts: Seq<ExtStepInput>` (`exts.len() >= 263`).
//! - Proves `fe_bounded(&out, FE_RED_MAX)` and
//!   `spec_fe_val(&out) % prime_25519() == (spec_fe_val(&a) * spec_fe_val(&b)) % prime_25519()`.
//! - Proves win64 callee-saved GPR preservation, zero SIMD register modification,
//!   72-byte secret stack scratch zeroization, exact return target, and memory framing.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::{spec_ranges_disjoint, *};
use crate::kernel_bytes::UWS_X25519_FE_MUL_BMI2_ADX_BYTES;
use crate::x25519_math::{
    lemma_add4_carry_chain, lemma_mul19_shifts, lemma_mul38_combine, lemma_mul38_shifts,
    lemma_mul4_combine, lemma_mul4_row0, lemma_mul4_row0_tail, lemma_mul4_row3_add,
    lemma_mul4_row_add, lemma_mul4_shift_acc, lemma_mul4_stitch_012, lemma_pack_5x51_math, lemma_pow_rels, lemma_reduce38_math,
    lemma_split_u64, lemma_unpack_4x64_to_5x51_math, p64, p128, p192, p256, p320, p384, p448,
    val4, val8,
};
use uws_tls::x25519::{FE_LIMB_MAX, FE_RED_MAX, Fe51, fe_bounded, prime_25519, spec_fe_val};
use uws_x86_ct::isa::model::*;

pub const X25519_MUL_INSTS: usize = 263;

proof fn lemma_mul_phase0a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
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
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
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

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_mul_phase0b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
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

proof fn lemma_mul_phase0c(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(12u64),
        spec_reg64(s0, REG_RSP) >= 72u64,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) - 72u64) as u64, 72),
    ensures
        spec_exec_n_from(code, code_base, exts, 8, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(27u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == (spec_reg64(s0, REG_RSP) - 72u64) as u64,
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDX),
        spec_read_u64_mem(s.mem, (spec_reg64(s, REG_RSP) + 64u64) as u64) == spec_reg64(s0, REG_R8),
        spec_mem_eq_outside(s0.mem, s.mem, (spec_reg64(s0, REG_RSP) - 72u64) as u64, 72),
{
    let sb = (spec_reg64(s0, REG_RSP) - 72u64) as u64;
    let s_8 = s0;
    lemma_decode_addsub_r64_imm8(code, 12, s_8.rip, 5u8, AluOp::Sub, REG_RSP, 0x48u8);
    let s_9 = lemma_step_alu_reg_dst(code, code_base, exts[8], s_8, 4usize, AluOp::Sub, Width::W64, true, REG_RSP, Operand::Imm(0x48u64), 0x48u64, None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_8, s_9, 0);
    assert(!s_9.flags.cf);
    assert(spec_reg64(s_9, REG_RSP) == sb);
    lemma_mem_range_writable_subrange(s_9, sb, 72, (sb + 64u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 16, s_9.rip, 64i8, REG_R8, true);
    let s_10 = lemma_step_mov_mr64(code, code_base, exts[9], s_9, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 64i64, rip_rel: false }, spec_reg64(s_9, REG_RSP).wrapping_add(64u64), REG_R8);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_9, s_10, 1);
    lemma_mem_eq_outside_write_u64(s_9.mem, (sb + 64u64) as u64, spec_reg64(s_9, REG_R8), sb, 72);
    lemma_read_write_mem64_same(s_9.mem, (sb + 64u64) as u64, spec_reg64(s_9, REG_R8));
    lemma_decode_mov_rr64(code, 21, s_10.rip, REG_RSI, REG_RCX);
    let s_11 = lemma_step_mov_rr64(code, code_base, exts[10], s_10, 3usize, REG_RSI, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_10, s_11, 2);
    lemma_decode_mov_rr64(code, 24, s_11.rip, REG_RDI, REG_RDX);
    let s_12 = lemma_step_mov_rr64(code, code_base, exts[11], s_11, 3usize, REG_RDI, REG_RDX);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_11, s_12, 3);
    s_12
}


proof fn lemma_mul_pack_a_load(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(27u64),
        (spec_reg64(s0, REG_RSI) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, 12, s0, 5) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(46u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R8) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[0],
        spec_reg64(s, REG_R9) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[1],
        spec_reg64(s, REG_R10) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[2],
        spec_reg64(s, REG_R11) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[3],
        spec_reg64(s, REG_R12) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[4],
{
    let ptr = spec_reg64(s0, REG_RSI);
    let s_12 = s0;
    lemma_mem_range_readable_subrange(s_12, ptr, 40, (ptr + 0u64) as u64, 8);
    // [12] off=27 (0x01b) len=3: mov    r8,QWORD PTR [rsi]
    lemma_decode_mov_rm64_base_disp(code, 27, s_12.rip, REG_R8, REG_RSI, 0i8, false);
    let s_13 = lemma_step_mov_rm64(code, code_base, exts[12], s_12, 3usize, REG_R8, MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_12, REG_RSI).wrapping_add((0i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 12, s0, s_12, s_13, 0);
    lemma_mem_range_readable_subrange(s_13, ptr, 40, (ptr + 8u64) as u64, 8);
    // [13] off=30 (0x01e) len=4: mov    r9,QWORD PTR [rsi+0x8]
    lemma_decode_mov_rm64_base_disp(code, 30, s_13.rip, REG_R9, REG_RSI, 8i8, true);
    let s_14 = lemma_step_mov_rm64(code, code_base, exts[13], s_13, 4usize, REG_R9, MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_13, REG_RSI).wrapping_add((8i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 12, s0, s_13, s_14, 1);
    lemma_mem_range_readable_subrange(s_14, ptr, 40, (ptr + 16u64) as u64, 8);
    // [14] off=34 (0x022) len=4: mov    r10,QWORD PTR [rsi+0x10]
    lemma_decode_mov_rm64_base_disp(code, 34, s_14.rip, REG_R10, REG_RSI, 16i8, true);
    let s_15 = lemma_step_mov_rm64(code, code_base, exts[14], s_14, 4usize, REG_R10, MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_14, REG_RSI).wrapping_add((16i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 12, s0, s_14, s_15, 2);
    lemma_mem_range_readable_subrange(s_15, ptr, 40, (ptr + 24u64) as u64, 8);
    // [15] off=38 (0x026) len=4: mov    r11,QWORD PTR [rsi+0x18]
    lemma_decode_mov_rm64_base_disp(code, 38, s_15.rip, REG_R11, REG_RSI, 24i8, true);
    let s_16 = lemma_step_mov_rm64(code, code_base, exts[15], s_15, 4usize, REG_R11, MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_15, REG_RSI).wrapping_add((24i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 12, s0, s_15, s_16, 3);
    lemma_mem_range_readable_subrange(s_16, ptr, 40, (ptr + 32u64) as u64, 8);
    // [16] off=42 (0x02a) len=4: mov    r12,QWORD PTR [rsi+0x20]
    lemma_decode_mov_rm64_base_disp(code, 42, s_16.rip, REG_R12, REG_RSI, 32i8, true);
    let s_17 = lemma_step_mov_rm64(code, code_base, exts[16], s_16, 4usize, REG_R12, MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_16, REG_RSI).wrapping_add((32i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 12, s0, s_16, s_17, 4);
    s_17
}

proof fn lemma_mul_pack_a_p12(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(46u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 17, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(82u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        ({
            let w0 = spec_reg64(s0, REG_R8).wrapping_add(spec_reg64(s0, REG_R9) << 51u64);
            let c1 = b2n(spec_reg64(s0, REG_R8) as nat + ((spec_reg64(s0, REG_R9) << 51u64) as nat) >= p64());
            let w1a = (spec_reg64(s0, REG_R9) >> 13u64).wrapping_add(c1 as u64);
            let c1b = b2n((spec_reg64(s0, REG_R9) >> 13u64) as nat + c1 >= p64());
            let w1 = w1a.wrapping_add(spec_reg64(s0, REG_R10) << 38u64);
            let c2a = b2n(w1a as nat + ((spec_reg64(s0, REG_R10) << 38u64) as nat) >= p64());
            let w2a = (spec_reg64(s0, REG_R10) >> 26u64).wrapping_add(c2a as u64);
            let c2b = b2n((spec_reg64(s0, REG_R10) >> 26u64) as nat + c2a >= p64());
            c1b == 0nat && c2b == 0nat
                && spec_reg64(s, REG_R8) == w0
                && spec_reg64(s, REG_R9) == w1
                && spec_reg64(s, REG_R10) == w2a
                && (w0 as nat) + (w1 as nat) * p64() + (w2a as nat) * p128()
                    == (spec_reg64(s0, REG_R8) as nat)
                        + (spec_reg64(s0, REG_R9) as nat) * 0x0008_0000_0000_0000nat
                        + (spec_reg64(s0, REG_R10) as nat) * 0x0040_0000_0000_0000_0000_0000_0000nat
        }),
{
    let s_17 = s0;
    // [17] off=46 (0x02e) len=3: mov    rax,r9
    lemma_decode_mov_rr64(code, 46, s_17.rip, REG_RAX, REG_R9);
    let s_18 = lemma_step_mov_rr64(code, code_base, exts[17], s_17, 3usize, REG_RAX, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_17, s_18, 0);
    // [18] off=49 (0x031) len=4: shl    rax,0x33
    lemma_decode_shift_ri64(code, 49, s_18.rip, ShiftOp::Shl, 4u8, REG_RAX, 51u8, false);
    let s_19 = lemma_step_shift_imm64(code, code_base, exts[18], s_18, 4usize, ShiftOp::Shl, REG_RAX, 51u8);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_18, s_19, 1);
    // [19] off=53 (0x035) len=4: shr    r9,0xd
    lemma_decode_shift_ri64(code, 53, s_19.rip, ShiftOp::Shr, 5u8, REG_R9, 13u8, false);
    let s_20 = lemma_step_shift_imm64(code, code_base, exts[19], s_19, 4usize, ShiftOp::Shr, REG_R9, 13u8);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_19, s_20, 2);
    // [20] off=57 (0x039) len=3: add    r8,rax
    lemma_decode_alu_rr64(code, 57, s_20.rip, 0x01u8, AluOp::Add, REG_R8, REG_RAX);
    let s_21 = lemma_step_alu_reg_dst(code, code_base, exts[20], s_20, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RAX), spec_reg64(s_20, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_20, s_21, 3);
    // [21] off=60 (0x03c) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 60, s_21.rip, REG_R9);
    let s_22 = lemma_step_alu_reg_dst(code, code_base, exts[21], s_21, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_21, s_22, 4);
    // [22] off=64 (0x040) len=3: mov    rax,r10
    lemma_decode_mov_rr64(code, 64, s_22.rip, REG_RAX, REG_R10);
    let s_23 = lemma_step_mov_rr64(code, code_base, exts[22], s_22, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_22, s_23, 5);
    // [23] off=67 (0x043) len=4: shl    rax,0x26
    lemma_decode_shift_ri64(code, 67, s_23.rip, ShiftOp::Shl, 4u8, REG_RAX, 38u8, false);
    let s_24 = lemma_step_shift_imm64(code, code_base, exts[23], s_23, 4usize, ShiftOp::Shl, REG_RAX, 38u8);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_23, s_24, 6);
    // [24] off=71 (0x047) len=4: shr    r10,0x1a
    lemma_decode_shift_ri64(code, 71, s_24.rip, ShiftOp::Shr, 5u8, REG_R10, 26u8, false);
    let s_25 = lemma_step_shift_imm64(code, code_base, exts[24], s_24, 4usize, ShiftOp::Shr, REG_R10, 26u8);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_24, s_25, 7);
    // [25] off=75 (0x04b) len=3: add    r9,rax
    lemma_decode_alu_rr64(code, 75, s_25.rip, 0x01u8, AluOp::Add, REG_R9, REG_RAX);
    let s_26 = lemma_step_alu_reg_dst(code, code_base, exts[25], s_25, 3usize, AluOp::Add, Width::W64, true, REG_R9, Operand::Reg(REG_RAX), spec_reg64(s_25, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_25, s_26, 8);
    // [26] off=78 (0x04e) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 78, s_26.rip, REG_R10);
    let s_27 = lemma_step_alu_reg_dst(code, code_base, exts[26], s_26, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 17, s0, s_26, s_27, 9);
    lemma_pow_rels();
    let a0 = spec_reg64(s0, REG_R8);
    let a1 = spec_reg64(s0, REG_R9);
    let a2 = spec_reg64(s0, REG_R10);
    lemma_split_u64(a1, 51u64);
    lemma_split_u64(a2, 38u64);
    assert((1u128 << 51u128) == 0x0008_0000_0000_0000u128 && (1u128 << 38u128) == 0x0040_0000_0000u128) by (compute_only);
    assert((a1 >> 13u64) < 0xffff_ffff_ffff_ffffu64 && (a2 >> 26u64) < 0xffff_ffff_ffff_ffffu64) by (bit_vector);
    assert(0x0040_0000_0000nat * p64() == 0x0040_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    let w0 = spec_reg64(s_21, REG_R8);
    let c1 = b2n(s_21.flags.cf);
    let w1a = spec_reg64(s_22, REG_R9);
    let w1 = spec_reg64(s_26, REG_R9);
    let c2a = b2n(s_26.flags.cf);
    let w2a = spec_reg64(s_27, REG_R10);
    assert((w0 as nat) + (w1 as nat) * p64() + (w2a as nat) * p128()
        == (a0 as nat) + (a1 as nat) * 0x0008_0000_0000_0000nat + (a2 as nat) * 0x0040_0000_0000_0000_0000_0000_0000nat)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(),
            0x0040_0000_0000nat * p64() == 0x0040_0000_0000_0000_0000_0000_0000nat,
            ((a1 << 51u64) as nat) + ((a1 >> 13u64) as nat) * p64() == (a1 as nat) * 0x0008_0000_0000_0000nat,
            ((a2 << 38u64) as nat) + ((a2 >> 26u64) as nat) * p64() == (a2 as nat) * 0x0040_0000_0000nat,
            (w0 as nat) + c1 * p64() == (a0 as nat) + ((a1 << 51u64) as nat),
            (w1a as nat) == ((a1 >> 13u64) as nat) + c1,
            (w1 as nat) + c2a * p64() == (w1a as nat) + ((a2 << 38u64) as nat),
            (w2a as nat) == ((a2 >> 26u64) as nat) + c2a;
    s_27
}

proof fn lemma_mul_pack_a_p34(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(82u64),
        spec_reg64(s0, REG_R10) <= 0x0800_0001u64,
        spec_reg64(s0, REG_R11) <= 0x0020_0000_0000_0000u64,
        spec_reg64(s0, REG_R12) <= 0x0020_0000_0000_0000u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 27, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(118u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (spec_reg64(s, REG_R12) as nat) * p256()
        == (spec_reg64(s0, REG_R8) as nat) + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
            + (spec_reg64(s0, REG_R12) as nat) * 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
{
    let s_27 = s0;
    // [27] off=82 (0x052) len=3: mov    rax,r11
    lemma_decode_mov_rr64(code, 82, s_27.rip, REG_RAX, REG_R11);
    let s_28 = lemma_step_mov_rr64(code, code_base, exts[27], s_27, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_27, s_28, 0);
    // [28] off=85 (0x055) len=4: shl    rax,0x19
    lemma_decode_shift_ri64(code, 85, s_28.rip, ShiftOp::Shl, 4u8, REG_RAX, 25u8, false);
    let s_29 = lemma_step_shift_imm64(code, code_base, exts[28], s_28, 4usize, ShiftOp::Shl, REG_RAX, 25u8);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_28, s_29, 1);
    // [29] off=89 (0x059) len=4: shr    r11,0x27
    lemma_decode_shift_ri64(code, 89, s_29.rip, ShiftOp::Shr, 5u8, REG_R11, 39u8, false);
    let s_30 = lemma_step_shift_imm64(code, code_base, exts[29], s_29, 4usize, ShiftOp::Shr, REG_R11, 39u8);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_29, s_30, 2);
    // [30] off=93 (0x05d) len=3: add    r10,rax
    lemma_decode_alu_rr64(code, 93, s_30.rip, 0x01u8, AluOp::Add, REG_R10, REG_RAX);
    let s_31 = lemma_step_alu_reg_dst(code, code_base, exts[30], s_30, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RAX), spec_reg64(s_30, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_30, s_31, 3);
    // [31] off=96 (0x060) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 96, s_31.rip, REG_R11);
    let s_32 = lemma_step_alu_reg_dst(code, code_base, exts[31], s_31, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_31, s_32, 4);
    // [32] off=100 (0x064) len=3: mov    rax,r12
    lemma_decode_mov_rr64(code, 100, s_32.rip, REG_RAX, REG_R12);
    let s_33 = lemma_step_mov_rr64(code, code_base, exts[32], s_32, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_32, s_33, 5);
    // [33] off=103 (0x067) len=4: shl    rax,0xc
    lemma_decode_shift_ri64(code, 103, s_33.rip, ShiftOp::Shl, 4u8, REG_RAX, 12u8, false);
    let s_34 = lemma_step_shift_imm64(code, code_base, exts[33], s_33, 4usize, ShiftOp::Shl, REG_RAX, 12u8);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_33, s_34, 6);
    // [34] off=107 (0x06b) len=4: shr    r12,0x34
    lemma_decode_shift_ri64(code, 107, s_34.rip, ShiftOp::Shr, 5u8, REG_R12, 52u8, false);
    let s_35 = lemma_step_shift_imm64(code, code_base, exts[34], s_34, 4usize, ShiftOp::Shr, REG_R12, 52u8);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_34, s_35, 7);
    // [35] off=111 (0x06f) len=3: add    r11,rax
    lemma_decode_alu_rr64(code, 111, s_35.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_36 = lemma_step_alu_reg_dst(code, code_base, exts[35], s_35, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_35, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_35, s_36, 8);
    // [36] off=114 (0x072) len=4: adc    r12,0x0
    lemma_decode_adc_r64_zero(code, 114, s_36.rip, REG_R12);
    let s_37 = lemma_step_alu_reg_dst(code, code_base, exts[36], s_36, 4usize, AluOp::Adc, Width::W64, true, REG_R12, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 27, s0, s_36, s_37, 9);
    lemma_pow_rels();
    let w2a = spec_reg64(s0, REG_R10);
    let a3 = spec_reg64(s0, REG_R11);
    let a4 = spec_reg64(s0, REG_R12);
    lemma_split_u64(a3, 25u64);
    lemma_split_u64(a4, 12u64);
    assert((1u128 << 25u128) == 0x0200_0000u128 && (1u128 << 12u128) == 0x1000u128) by (compute_only);
    assert(0x0200_0000nat * p128() == 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        && 0x1000nat * p192() == 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert((a3 >> 39u64) <= 0x4000u64 && (a4 >> 52u64) <= 2u64) by (bit_vector)
        requires a3 <= 0x0020_0000_0000_0000u64, a4 <= 0x0020_0000_0000_0000u64;
    let w2 = spec_reg64(s_31, REG_R10);
    let c3a = b2n(s_31.flags.cf);
    let w3a = spec_reg64(s_32, REG_R11);
    let w3 = spec_reg64(s_36, REG_R11);
    let c4a = b2n(s_36.flags.cf);
    let w4 = spec_reg64(s_37, REG_R12);
    assert((w2 as nat) * p128() + (w3 as nat) * p192() + (w4 as nat) * p256()
        == (w2a as nat) * p128()
            + (a3 as nat) * 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
            + (a4 as nat) * 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat)
        by (nonlinear_arith)
        requires
            p192() == p64() * p128(), p256() == p64() * p192(),
            0x0200_0000nat * p128() == 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
            0x1000nat * p192() == 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
            ((a3 << 25u64) as nat) + ((a3 >> 39u64) as nat) * p64() == (a3 as nat) * 0x0200_0000nat,
            ((a4 << 12u64) as nat) + ((a4 >> 52u64) as nat) * p64() == (a4 as nat) * 0x1000nat,
            (w2 as nat) + c3a * p64() == (w2a as nat) + ((a3 << 25u64) as nat),
            (w3a as nat) == ((a3 >> 39u64) as nat) + c3a,
            (w3 as nat) + c4a * p64() == (w3a as nat) + ((a4 << 12u64) as nat),
            (w4 as nat) == ((a4 >> 52u64) as nat) + c4a;
    s_37
}

proof fn lemma_mul_pack_a_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(27u64),
        (spec_reg64(s0, REG_RSI) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 40),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI)), FE_LIMB_MAX),
    ensures
        spec_exec_n_from(code, code_base, exts, 12, s0, 25) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(118u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (spec_reg64(s, REG_R12) as nat) * p256()
        == spec_fe_val(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))) as nat,
{
    let sa = lemma_mul_pack_a_load(code, code_base, exts, s0);
    let sb = lemma_mul_pack_a_p12(code, code_base, exts, sa);
    lemma_exec_seq(code, code_base, exts, 12, s0, sa, sb, 5, 10);
    let arr = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI));
    let a2_u = arr[2];
    let a3_u = arr[3];
    let a4_u = arr[4];
    assert(FE_LIMB_MAX == 0x0020_0000_0000_0000u64);
    assert((a2_u >> 26u64) <= 0x0800_0000u64) by (bit_vector)
        requires a2_u <= 0x0020_0000_0000_0000u64;
    assert(spec_reg64(sb, REG_R10) <= 0x0800_0001u64);
    assert(a3_u <= 0x0020_0000_0000_0000u64 && a4_u <= 0x0020_0000_0000_0000u64);
    let sc = lemma_mul_pack_a_p34(code, code_base, exts, sb);
    lemma_exec_seq(code, code_base, exts, 12, s0, sb, sc, 15, 10);
    sc
}

proof fn lemma_mul_pack_a_fold1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(118u64),
        spec_reg64(s0, REG_R12) <= 100u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 37, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(152u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
        == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
            + (spec_reg64(s0, REG_R12) as nat) * 38nat,
{
    let c = spec_reg64(s0, REG_R12);
    let s_37 = s0;
    // [37] off=118 (0x076) len=3: shl    r12,1
    lemma_decode_shift_ri64(code, 118, s_37.rip, ShiftOp::Shl, 4u8, REG_R12, 1u8, true);
    let s_38 = lemma_step_shift_imm64(code, code_base, exts[37], s_37, 3usize, ShiftOp::Shl, REG_R12, 1u8);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_37, s_38, 0);
    // [38] off=121 (0x079) len=3: mov    rax,r12
    lemma_decode_mov_rr64(code, 121, s_38.rip, REG_RAX, REG_R12);
    let s_39 = lemma_step_mov_rr64(code, code_base, exts[38], s_38, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_38, s_39, 1);
    // [39] off=124 (0x07c) len=3: shl    r12,1
    lemma_decode_shift_ri64(code, 124, s_39.rip, ShiftOp::Shl, 4u8, REG_R12, 1u8, true);
    let s_40 = lemma_step_shift_imm64(code, code_base, exts[39], s_39, 3usize, ShiftOp::Shl, REG_R12, 1u8);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_39, s_40, 2);
    // [40] off=127 (0x07f) len=3: add    rax,r12
    lemma_decode_alu_rr64(code, 127, s_40.rip, 0x01u8, AluOp::Add, REG_RAX, REG_R12);
    let s_41 = lemma_step_alu_reg_dst(code, code_base, exts[40], s_40, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_R12), spec_reg64(s_40, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_40, s_41, 3);
    // [41] off=130 (0x082) len=4: shl    r12,0x3
    lemma_decode_shift_ri64(code, 130, s_41.rip, ShiftOp::Shl, 4u8, REG_R12, 3u8, false);
    let s_42 = lemma_step_shift_imm64(code, code_base, exts[41], s_41, 4usize, ShiftOp::Shl, REG_R12, 3u8);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_41, s_42, 4);
    // [42] off=134 (0x086) len=3: add    r12,rax
    lemma_decode_alu_rr64(code, 134, s_42.rip, 0x01u8, AluOp::Add, REG_R12, REG_RAX);
    let s_43 = lemma_step_alu_reg_dst(code, code_base, exts[42], s_42, 3usize, AluOp::Add, Width::W64, true, REG_R12, Operand::Reg(REG_RAX), spec_reg64(s_42, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_42, s_43, 5);
    // [43] off=137 (0x089) len=3: add    r8,r12
    lemma_decode_alu_rr64(code, 137, s_43.rip, 0x01u8, AluOp::Add, REG_R8, REG_R12);
    let s_44 = lemma_step_alu_reg_dst(code, code_base, exts[43], s_43, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_R12), spec_reg64(s_43, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_43, s_44, 6);
    // [44] off=140 (0x08c) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 140, s_44.rip, REG_R9);
    let s_45 = lemma_step_alu_reg_dst(code, code_base, exts[44], s_44, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_44, s_45, 7);
    // [45] off=144 (0x090) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 144, s_45.rip, REG_R10);
    let s_46 = lemma_step_alu_reg_dst(code, code_base, exts[45], s_45, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_45, s_46, 8);
    // [46] off=148 (0x094) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 148, s_46.rip, REG_R11);
    let s_47 = lemma_step_alu_reg_dst(code, code_base, exts[46], s_46, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 37, s0, s_46, s_47, 9);
    lemma_mul38_shifts(c);
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        (c as nat) * 38nat,
        spec_reg64(s_44, REG_R8), b2n(s_44.flags.cf),
        spec_reg64(s_45, REG_R9), b2n(s_45.flags.cf),
        spec_reg64(s_46, REG_R10), b2n(s_46.flags.cf),
        spec_reg64(s_47, REG_R11), b2n(s_47.flags.cf),
    );
    s_47
}

proof fn lemma_mul_pack_a_fold2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(152u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 47, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(181u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
        == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
            + (if s0.flags.cf { 38nat } else { 0nat }),
{
    let s_47 = s0;
    // [47] off=152 (0x098) len=5: mov    eax,0x0
    lemma_read_u32_le_bytes(code, 153, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 152, s_47.rip, REG_RAX, 0x0u32);
    let s_48 = lemma_step_mov_ri(code, code_base, exts[47], s_47, 5usize, Width::W32, true, REG_RAX, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 47, s0, s_47, s_48, 0);
    // [48] off=157 (0x09d) len=5: mov    ecx,0x26
    lemma_read_u32_le_bytes(code, 158, 0x26u8, 0x00u8, 0x00u8, 0x00u8, 0x26u32);
    lemma_decode_mov_ri32(code, 157, s_48.rip, REG_RCX, 0x26u32);
    let s_49 = lemma_step_mov_ri(code, code_base, exts[48], s_48, 5usize, Width::W32, true, REG_RCX, 0x26u64);
    lemma_exec_snoc(code, code_base, exts, 47, s0, s_48, s_49, 1);
    // [49] off=162 (0x0a2) len=4: cmovb  rax,rcx
    lemma_decode_cmovcc_rr64(code, 162, s_49.rip, 2u8, REG_RAX, REG_RCX);
    let s_50 = lemma_step_cmovcc_rr64(code, code_base, exts[49], s_49, 4usize, 2u8, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 47, s0, s_49, s_50, 2);
    // [50] off=166 (0x0a6) len=3: add    r8,rax
    lemma_decode_alu_rr64(code, 166, s_50.rip, 0x01u8, AluOp::Add, REG_R8, REG_RAX);
    let s_51 = lemma_step_alu_reg_dst(code, code_base, exts[50], s_50, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RAX), spec_reg64(s_50, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 47, s0, s_50, s_51, 3);
    // [51] off=169 (0x0a9) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 169, s_51.rip, REG_R9);
    let s_52 = lemma_step_alu_reg_dst(code, code_base, exts[51], s_51, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 47, s0, s_51, s_52, 4);
    // [52] off=173 (0x0ad) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 173, s_52.rip, REG_R10);
    let s_53 = lemma_step_alu_reg_dst(code, code_base, exts[52], s_52, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 47, s0, s_52, s_53, 5);
    // [53] off=177 (0x0b1) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 177, s_53.rip, REG_R11);
    let s_54 = lemma_step_alu_reg_dst(code, code_base, exts[53], s_53, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 47, s0, s_53, s_54, 6);
    assert(s_49.flags == s0.flags);
    assert(spec_reg64(s_50, REG_RAX) == if s0.flags.cf { 38u64 } else { 0u64 });
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        if s0.flags.cf { 38nat } else { 0nat },
        spec_reg64(s_51, REG_R8), b2n(s_51.flags.cf),
        spec_reg64(s_52, REG_R9), b2n(s_52.flags.cf),
        spec_reg64(s_53, REG_R10), b2n(s_53.flags.cf),
        spec_reg64(s_54, REG_R11), b2n(s_54.flags.cf),
    );
    s_54
}

proof fn lemma_mul_pack_a_store(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(181u64),
        (spec_reg64(s0, REG_RSP) as nat) + 32 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0u64) as u64, 32),
    ensures
        spec_exec_n_from(code, code_base, exts, 54, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(200u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 0u64) as u64) == spec_reg64(s0, REG_R8),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 8u64) as u64) == spec_reg64(s0, REG_R9),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 16u64) as u64) == spec_reg64(s0, REG_R10),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 24u64) as u64) == spec_reg64(s0, REG_R11),
        spec_mem_eq_outside(s0.mem, s.mem, (spec_reg64(s0, REG_RSP) + 0u64) as u64, 32),
{
    let dst = (spec_reg64(s0, REG_RSP) + 0u64) as u64;
    let s_54 = s0;
    lemma_mem_range_writable_subrange(s_54, dst, 32, (dst + 0u64) as u64, 8);
    // [54] off=181 (0x0b5) len=4: mov    QWORD PTR [rsp],r8
    lemma_decode_mov_mr64_rsp_disp(code, 181, s_54.rip, 0i8, REG_R8, false);
    let s_55 = lemma_step_mov_mr64(code, code_base, exts[54], s_54, 4usize, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_54, REG_RSP).wrapping_add((0i64) as u64), REG_R8);
    lemma_exec_snoc(code, code_base, exts, 54, s0, s_54, s_55, 0);
    lemma_mem_eq_outside_write_u64(s_54.mem, (dst + 0u64) as u64, spec_reg64(s_54, REG_R8), dst, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_54.mem, s_55.mem, dst, 32);
    lemma_mem_range_writable_subrange(s_55, dst, 32, (dst + 8u64) as u64, 8);
    // [55] off=185 (0x0b9) len=5: mov    QWORD PTR [rsp+0x8],r9
    lemma_decode_mov_mr64_rsp_disp(code, 185, s_55.rip, 8i8, REG_R9, true);
    let s_56 = lemma_step_mov_mr64(code, code_base, exts[55], s_55, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_55, REG_RSP).wrapping_add((8i64) as u64), REG_R9);
    lemma_exec_snoc(code, code_base, exts, 54, s0, s_55, s_56, 1);
    lemma_mem_eq_outside_write_u64(s_55.mem, (dst + 8u64) as u64, spec_reg64(s_55, REG_R9), dst, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_55.mem, s_56.mem, dst, 32);
    lemma_mem_range_writable_subrange(s_56, dst, 32, (dst + 16u64) as u64, 8);
    // [56] off=190 (0x0be) len=5: mov    QWORD PTR [rsp+0x10],r10
    lemma_decode_mov_mr64_rsp_disp(code, 190, s_56.rip, 16i8, REG_R10, true);
    let s_57 = lemma_step_mov_mr64(code, code_base, exts[56], s_56, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_56, REG_RSP).wrapping_add((16i64) as u64), REG_R10);
    lemma_exec_snoc(code, code_base, exts, 54, s0, s_56, s_57, 2);
    lemma_mem_eq_outside_write_u64(s_56.mem, (dst + 16u64) as u64, spec_reg64(s_56, REG_R10), dst, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_56.mem, s_57.mem, dst, 32);
    lemma_mem_range_writable_subrange(s_57, dst, 32, (dst + 24u64) as u64, 8);
    // [57] off=195 (0x0c3) len=5: mov    QWORD PTR [rsp+0x18],r11
    lemma_decode_mov_mr64_rsp_disp(code, 195, s_57.rip, 24i8, REG_R11, true);
    let s_58 = lemma_step_mov_mr64(code, code_base, exts[57], s_57, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_57, REG_RSP).wrapping_add((24i64) as u64), REG_R11);
    lemma_exec_snoc(code, code_base, exts, 54, s0, s_57, s_58, 3);
    lemma_mem_eq_outside_write_u64(s_57.mem, (dst + 24u64) as u64, spec_reg64(s_57, REG_R11), dst, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_57.mem, s_58.mem, dst, 32);
    lemma_read_write_mem64_same(s_54.mem, dst, spec_reg64(s0, REG_R8));
    lemma_read_write_mem64_disjoint(s_55.mem, (dst + 8u64) as u64, dst, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_56.mem, (dst + 16u64) as u64, dst, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_57.mem, (dst + 24u64) as u64, dst, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_55.mem, (dst + 8u64) as u64, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_56.mem, (dst + 16u64) as u64, (dst + 8u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_57.mem, (dst + 24u64) as u64, (dst + 8u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_56.mem, (dst + 16u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_57.mem, (dst + 24u64) as u64, (dst + 16u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_57.mem, (dst + 24u64) as u64, spec_reg64(s0, REG_R11));
    s_58
}

proof fn lemma_mul_pack_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(27u64),
        (spec_reg64(s0, REG_RSI) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 40),
        (spec_reg64(s0, REG_RSP) as nat) + 32 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0u64) as u64, 32),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI)), FE_LIMB_MAX),
    ensures
        spec_exec_n_from(code, code_base, exts, 12, s0, 46) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(200u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_mem_eq_outside(s0.mem, s.mem, (spec_reg64(s0, REG_RSP) + 0u64) as u64, 32),
        (val4(
            spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 0u64) as u64),
            spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 8u64) as u64),
            spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 16u64) as u64),
            spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 24u64) as u64),
        ) as int) % prime_25519()
            == spec_fe_val(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))) % prime_25519(),
{
    let arr = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI));
    let s1 = lemma_mul_pack_a_p1(code, code_base, exts, s0);
    assert(spec_fe_val(&arr) < 3 * (p256() as int)) by {
        lemma_pow_rels();
        assert(FE_LIMB_MAX == 0x0020_0000_0000_0000u64);
    };
    assert(spec_reg64(s1, REG_R12) <= 2u64);
    let s2 = lemma_mul_pack_a_fold1(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 12, s0, s1, s2, 25, 10);
    let s3 = lemma_mul_pack_a_fold2(code, code_base, exts, s2);
    lemma_exec_seq(code, code_base, exts, 12, s0, s2, s3, 35, 7);
    let s4 = lemma_mul_pack_a_store(code, code_base, exts, s3);
    lemma_exec_seq(code, code_base, exts, 12, s0, s3, s4, 42, 4);
    lemma_pack_5x51_math(
        arr,
        spec_reg64(s1, REG_R8), spec_reg64(s1, REG_R9), spec_reg64(s1, REG_R10), spec_reg64(s1, REG_R11), spec_reg64(s1, REG_R12),
        spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), s2.flags.cf,
        spec_reg64(s3, REG_R8), spec_reg64(s3, REG_R9), spec_reg64(s3, REG_R10), spec_reg64(s3, REG_R11), s3.flags.cf,
    );
    s4
}


proof fn lemma_mul_pack_b_load(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(200u64),
        (spec_reg64(s0, REG_RDI) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, 58, s0, 5) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(219u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R8) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI))[0],
        spec_reg64(s, REG_R9) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI))[1],
        spec_reg64(s, REG_R10) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI))[2],
        spec_reg64(s, REG_R11) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI))[3],
        spec_reg64(s, REG_R12) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI))[4],
{
    let ptr = spec_reg64(s0, REG_RDI);
    let s_58 = s0;
    lemma_mem_range_readable_subrange(s_58, ptr, 40, (ptr + 0u64) as u64, 8);
    // [58] off=200 (0x0c8) len=3: mov    r8,QWORD PTR [rdi]
    lemma_decode_mov_rm64_base_disp(code, 200, s_58.rip, REG_R8, REG_RDI, 0i8, false);
    let s_59 = lemma_step_mov_rm64(code, code_base, exts[58], s_58, 3usize, REG_R8, MemAddr { base: Some(REG_RDI), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_58, REG_RDI).wrapping_add((0i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 58, s0, s_58, s_59, 0);
    lemma_mem_range_readable_subrange(s_59, ptr, 40, (ptr + 8u64) as u64, 8);
    // [59] off=203 (0x0cb) len=4: mov    r9,QWORD PTR [rdi+0x8]
    lemma_decode_mov_rm64_base_disp(code, 203, s_59.rip, REG_R9, REG_RDI, 8i8, true);
    let s_60 = lemma_step_mov_rm64(code, code_base, exts[59], s_59, 4usize, REG_R9, MemAddr { base: Some(REG_RDI), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_59, REG_RDI).wrapping_add((8i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 58, s0, s_59, s_60, 1);
    lemma_mem_range_readable_subrange(s_60, ptr, 40, (ptr + 16u64) as u64, 8);
    // [60] off=207 (0x0cf) len=4: mov    r10,QWORD PTR [rdi+0x10]
    lemma_decode_mov_rm64_base_disp(code, 207, s_60.rip, REG_R10, REG_RDI, 16i8, true);
    let s_61 = lemma_step_mov_rm64(code, code_base, exts[60], s_60, 4usize, REG_R10, MemAddr { base: Some(REG_RDI), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_60, REG_RDI).wrapping_add((16i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 58, s0, s_60, s_61, 2);
    lemma_mem_range_readable_subrange(s_61, ptr, 40, (ptr + 24u64) as u64, 8);
    // [61] off=211 (0x0d3) len=4: mov    r11,QWORD PTR [rdi+0x18]
    lemma_decode_mov_rm64_base_disp(code, 211, s_61.rip, REG_R11, REG_RDI, 24i8, true);
    let s_62 = lemma_step_mov_rm64(code, code_base, exts[61], s_61, 4usize, REG_R11, MemAddr { base: Some(REG_RDI), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_61, REG_RDI).wrapping_add((24i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 58, s0, s_61, s_62, 3);
    lemma_mem_range_readable_subrange(s_62, ptr, 40, (ptr + 32u64) as u64, 8);
    // [62] off=215 (0x0d7) len=4: mov    r12,QWORD PTR [rdi+0x20]
    lemma_decode_mov_rm64_base_disp(code, 215, s_62.rip, REG_R12, REG_RDI, 32i8, true);
    let s_63 = lemma_step_mov_rm64(code, code_base, exts[62], s_62, 4usize, REG_R12, MemAddr { base: Some(REG_RDI), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_62, REG_RDI).wrapping_add((32i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 58, s0, s_62, s_63, 4);
    s_63
}

proof fn lemma_mul_pack_b_p12(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(219u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 63, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(255u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        ({
            let w0 = spec_reg64(s0, REG_R8).wrapping_add(spec_reg64(s0, REG_R9) << 51u64);
            let c1 = b2n(spec_reg64(s0, REG_R8) as nat + ((spec_reg64(s0, REG_R9) << 51u64) as nat) >= p64());
            let w1a = (spec_reg64(s0, REG_R9) >> 13u64).wrapping_add(c1 as u64);
            let c1b = b2n((spec_reg64(s0, REG_R9) >> 13u64) as nat + c1 >= p64());
            let w1 = w1a.wrapping_add(spec_reg64(s0, REG_R10) << 38u64);
            let c2a = b2n(w1a as nat + ((spec_reg64(s0, REG_R10) << 38u64) as nat) >= p64());
            let w2a = (spec_reg64(s0, REG_R10) >> 26u64).wrapping_add(c2a as u64);
            let c2b = b2n((spec_reg64(s0, REG_R10) >> 26u64) as nat + c2a >= p64());
            c1b == 0nat && c2b == 0nat
                && spec_reg64(s, REG_R8) == w0
                && spec_reg64(s, REG_R9) == w1
                && spec_reg64(s, REG_R10) == w2a
                && (w0 as nat) + (w1 as nat) * p64() + (w2a as nat) * p128()
                    == (spec_reg64(s0, REG_R8) as nat)
                        + (spec_reg64(s0, REG_R9) as nat) * 0x0008_0000_0000_0000nat
                        + (spec_reg64(s0, REG_R10) as nat) * 0x0040_0000_0000_0000_0000_0000_0000nat
        }),
{
    let s_63 = s0;
    // [63] off=219 (0x0db) len=3: mov    rax,r9
    lemma_decode_mov_rr64(code, 219, s_63.rip, REG_RAX, REG_R9);
    let s_64 = lemma_step_mov_rr64(code, code_base, exts[63], s_63, 3usize, REG_RAX, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_63, s_64, 0);
    // [64] off=222 (0x0de) len=4: shl    rax,0x33
    lemma_decode_shift_ri64(code, 222, s_64.rip, ShiftOp::Shl, 4u8, REG_RAX, 51u8, false);
    let s_65 = lemma_step_shift_imm64(code, code_base, exts[64], s_64, 4usize, ShiftOp::Shl, REG_RAX, 51u8);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_64, s_65, 1);
    // [65] off=226 (0x0e2) len=4: shr    r9,0xd
    lemma_decode_shift_ri64(code, 226, s_65.rip, ShiftOp::Shr, 5u8, REG_R9, 13u8, false);
    let s_66 = lemma_step_shift_imm64(code, code_base, exts[65], s_65, 4usize, ShiftOp::Shr, REG_R9, 13u8);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_65, s_66, 2);
    // [66] off=230 (0x0e6) len=3: add    r8,rax
    lemma_decode_alu_rr64(code, 230, s_66.rip, 0x01u8, AluOp::Add, REG_R8, REG_RAX);
    let s_67 = lemma_step_alu_reg_dst(code, code_base, exts[66], s_66, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RAX), spec_reg64(s_66, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_66, s_67, 3);
    // [67] off=233 (0x0e9) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 233, s_67.rip, REG_R9);
    let s_68 = lemma_step_alu_reg_dst(code, code_base, exts[67], s_67, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_67, s_68, 4);
    // [68] off=237 (0x0ed) len=3: mov    rax,r10
    lemma_decode_mov_rr64(code, 237, s_68.rip, REG_RAX, REG_R10);
    let s_69 = lemma_step_mov_rr64(code, code_base, exts[68], s_68, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_68, s_69, 5);
    // [69] off=240 (0x0f0) len=4: shl    rax,0x26
    lemma_decode_shift_ri64(code, 240, s_69.rip, ShiftOp::Shl, 4u8, REG_RAX, 38u8, false);
    let s_70 = lemma_step_shift_imm64(code, code_base, exts[69], s_69, 4usize, ShiftOp::Shl, REG_RAX, 38u8);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_69, s_70, 6);
    // [70] off=244 (0x0f4) len=4: shr    r10,0x1a
    lemma_decode_shift_ri64(code, 244, s_70.rip, ShiftOp::Shr, 5u8, REG_R10, 26u8, false);
    let s_71 = lemma_step_shift_imm64(code, code_base, exts[70], s_70, 4usize, ShiftOp::Shr, REG_R10, 26u8);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_70, s_71, 7);
    // [71] off=248 (0x0f8) len=3: add    r9,rax
    lemma_decode_alu_rr64(code, 248, s_71.rip, 0x01u8, AluOp::Add, REG_R9, REG_RAX);
    let s_72 = lemma_step_alu_reg_dst(code, code_base, exts[71], s_71, 3usize, AluOp::Add, Width::W64, true, REG_R9, Operand::Reg(REG_RAX), spec_reg64(s_71, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_71, s_72, 8);
    // [72] off=251 (0x0fb) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 251, s_72.rip, REG_R10);
    let s_73 = lemma_step_alu_reg_dst(code, code_base, exts[72], s_72, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 63, s0, s_72, s_73, 9);
    lemma_pow_rels();
    let a0 = spec_reg64(s0, REG_R8);
    let a1 = spec_reg64(s0, REG_R9);
    let a2 = spec_reg64(s0, REG_R10);
    lemma_split_u64(a1, 51u64);
    lemma_split_u64(a2, 38u64);
    assert((1u128 << 51u128) == 0x0008_0000_0000_0000u128 && (1u128 << 38u128) == 0x0040_0000_0000u128) by (compute_only);
    assert((a1 >> 13u64) < 0xffff_ffff_ffff_ffffu64 && (a2 >> 26u64) < 0xffff_ffff_ffff_ffffu64) by (bit_vector);
    assert(0x0040_0000_0000nat * p64() == 0x0040_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    let w0 = spec_reg64(s_67, REG_R8);
    let c1 = b2n(s_67.flags.cf);
    let w1a = spec_reg64(s_68, REG_R9);
    let w1 = spec_reg64(s_72, REG_R9);
    let c2a = b2n(s_72.flags.cf);
    let w2a = spec_reg64(s_73, REG_R10);
    assert((w0 as nat) + (w1 as nat) * p64() + (w2a as nat) * p128()
        == (a0 as nat) + (a1 as nat) * 0x0008_0000_0000_0000nat + (a2 as nat) * 0x0040_0000_0000_0000_0000_0000_0000nat)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(),
            0x0040_0000_0000nat * p64() == 0x0040_0000_0000_0000_0000_0000_0000nat,
            ((a1 << 51u64) as nat) + ((a1 >> 13u64) as nat) * p64() == (a1 as nat) * 0x0008_0000_0000_0000nat,
            ((a2 << 38u64) as nat) + ((a2 >> 26u64) as nat) * p64() == (a2 as nat) * 0x0040_0000_0000nat,
            (w0 as nat) + c1 * p64() == (a0 as nat) + ((a1 << 51u64) as nat),
            (w1a as nat) == ((a1 >> 13u64) as nat) + c1,
            (w1 as nat) + c2a * p64() == (w1a as nat) + ((a2 << 38u64) as nat),
            (w2a as nat) == ((a2 >> 26u64) as nat) + c2a;
    s_73
}

proof fn lemma_mul_pack_b_p34(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(255u64),
        spec_reg64(s0, REG_R10) <= 0x0800_0001u64,
        spec_reg64(s0, REG_R11) <= 0x0020_0000_0000_0000u64,
        spec_reg64(s0, REG_R12) <= 0x0020_0000_0000_0000u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 73, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(291u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (spec_reg64(s, REG_R12) as nat) * p256()
        == (spec_reg64(s0, REG_R8) as nat) + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
            + (spec_reg64(s0, REG_R12) as nat) * 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
{
    let s_73 = s0;
    // [73] off=255 (0x0ff) len=3: mov    rax,r11
    lemma_decode_mov_rr64(code, 255, s_73.rip, REG_RAX, REG_R11);
    let s_74 = lemma_step_mov_rr64(code, code_base, exts[73], s_73, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_73, s_74, 0);
    // [74] off=258 (0x102) len=4: shl    rax,0x19
    lemma_decode_shift_ri64(code, 258, s_74.rip, ShiftOp::Shl, 4u8, REG_RAX, 25u8, false);
    let s_75 = lemma_step_shift_imm64(code, code_base, exts[74], s_74, 4usize, ShiftOp::Shl, REG_RAX, 25u8);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_74, s_75, 1);
    // [75] off=262 (0x106) len=4: shr    r11,0x27
    lemma_decode_shift_ri64(code, 262, s_75.rip, ShiftOp::Shr, 5u8, REG_R11, 39u8, false);
    let s_76 = lemma_step_shift_imm64(code, code_base, exts[75], s_75, 4usize, ShiftOp::Shr, REG_R11, 39u8);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_75, s_76, 2);
    // [76] off=266 (0x10a) len=3: add    r10,rax
    lemma_decode_alu_rr64(code, 266, s_76.rip, 0x01u8, AluOp::Add, REG_R10, REG_RAX);
    let s_77 = lemma_step_alu_reg_dst(code, code_base, exts[76], s_76, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RAX), spec_reg64(s_76, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_76, s_77, 3);
    // [77] off=269 (0x10d) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 269, s_77.rip, REG_R11);
    let s_78 = lemma_step_alu_reg_dst(code, code_base, exts[77], s_77, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_77, s_78, 4);
    // [78] off=273 (0x111) len=3: mov    rax,r12
    lemma_decode_mov_rr64(code, 273, s_78.rip, REG_RAX, REG_R12);
    let s_79 = lemma_step_mov_rr64(code, code_base, exts[78], s_78, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_78, s_79, 5);
    // [79] off=276 (0x114) len=4: shl    rax,0xc
    lemma_decode_shift_ri64(code, 276, s_79.rip, ShiftOp::Shl, 4u8, REG_RAX, 12u8, false);
    let s_80 = lemma_step_shift_imm64(code, code_base, exts[79], s_79, 4usize, ShiftOp::Shl, REG_RAX, 12u8);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_79, s_80, 6);
    // [80] off=280 (0x118) len=4: shr    r12,0x34
    lemma_decode_shift_ri64(code, 280, s_80.rip, ShiftOp::Shr, 5u8, REG_R12, 52u8, false);
    let s_81 = lemma_step_shift_imm64(code, code_base, exts[80], s_80, 4usize, ShiftOp::Shr, REG_R12, 52u8);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_80, s_81, 7);
    // [81] off=284 (0x11c) len=3: add    r11,rax
    lemma_decode_alu_rr64(code, 284, s_81.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_82 = lemma_step_alu_reg_dst(code, code_base, exts[81], s_81, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_81, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_81, s_82, 8);
    // [82] off=287 (0x11f) len=4: adc    r12,0x0
    lemma_decode_adc_r64_zero(code, 287, s_82.rip, REG_R12);
    let s_83 = lemma_step_alu_reg_dst(code, code_base, exts[82], s_82, 4usize, AluOp::Adc, Width::W64, true, REG_R12, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 73, s0, s_82, s_83, 9);
    lemma_pow_rels();
    let w2a = spec_reg64(s0, REG_R10);
    let a3 = spec_reg64(s0, REG_R11);
    let a4 = spec_reg64(s0, REG_R12);
    lemma_split_u64(a3, 25u64);
    lemma_split_u64(a4, 12u64);
    assert((1u128 << 25u128) == 0x0200_0000u128 && (1u128 << 12u128) == 0x1000u128) by (compute_only);
    assert(0x0200_0000nat * p128() == 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
        && 0x1000nat * p192() == 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat) by (compute_only);
    assert((a3 >> 39u64) <= 0x4000u64 && (a4 >> 52u64) <= 2u64) by (bit_vector)
        requires a3 <= 0x0020_0000_0000_0000u64, a4 <= 0x0020_0000_0000_0000u64;
    let w2 = spec_reg64(s_77, REG_R10);
    let c3a = b2n(s_77.flags.cf);
    let w3a = spec_reg64(s_78, REG_R11);
    let w3 = spec_reg64(s_82, REG_R11);
    let c4a = b2n(s_82.flags.cf);
    let w4 = spec_reg64(s_83, REG_R12);
    assert((w2 as nat) * p128() + (w3 as nat) * p192() + (w4 as nat) * p256()
        == (w2a as nat) * p128()
            + (a3 as nat) * 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
            + (a4 as nat) * 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat)
        by (nonlinear_arith)
        requires
            p192() == p64() * p128(), p256() == p64() * p192(),
            0x0200_0000nat * p128() == 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
            0x1000nat * p192() == 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
            ((a3 << 25u64) as nat) + ((a3 >> 39u64) as nat) * p64() == (a3 as nat) * 0x0200_0000nat,
            ((a4 << 12u64) as nat) + ((a4 >> 52u64) as nat) * p64() == (a4 as nat) * 0x1000nat,
            (w2 as nat) + c3a * p64() == (w2a as nat) + ((a3 << 25u64) as nat),
            (w3a as nat) == ((a3 >> 39u64) as nat) + c3a,
            (w3 as nat) + c4a * p64() == (w3a as nat) + ((a4 << 12u64) as nat),
            (w4 as nat) == ((a4 >> 52u64) as nat) + c4a;
    s_83
}

proof fn lemma_mul_pack_b_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(200u64),
        (spec_reg64(s0, REG_RDI) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 40),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI)), FE_LIMB_MAX),
    ensures
        spec_exec_n_from(code, code_base, exts, 58, s0, 25) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(291u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (spec_reg64(s, REG_R12) as nat) * p256()
        == spec_fe_val(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI))) as nat,
{
    let sa = lemma_mul_pack_b_load(code, code_base, exts, s0);
    let sb = lemma_mul_pack_b_p12(code, code_base, exts, sa);
    lemma_exec_seq(code, code_base, exts, 58, s0, sa, sb, 5, 10);
    let arr = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI));
    let a2_u = arr[2];
    let a3_u = arr[3];
    let a4_u = arr[4];
    assert(FE_LIMB_MAX == 0x0020_0000_0000_0000u64);
    assert((a2_u >> 26u64) <= 0x0800_0000u64) by (bit_vector)
        requires a2_u <= 0x0020_0000_0000_0000u64;
    assert(spec_reg64(sb, REG_R10) <= 0x0800_0001u64);
    assert(a3_u <= 0x0020_0000_0000_0000u64 && a4_u <= 0x0020_0000_0000_0000u64);
    let sc = lemma_mul_pack_b_p34(code, code_base, exts, sb);
    lemma_exec_seq(code, code_base, exts, 58, s0, sb, sc, 15, 10);
    sc
}

proof fn lemma_mul_pack_b_fold1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(291u64),
        spec_reg64(s0, REG_R12) <= 100u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 83, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(325u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
        == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
            + (spec_reg64(s0, REG_R12) as nat) * 38nat,
{
    let c = spec_reg64(s0, REG_R12);
    let s_83 = s0;
    // [83] off=291 (0x123) len=3: shl    r12,1
    lemma_decode_shift_ri64(code, 291, s_83.rip, ShiftOp::Shl, 4u8, REG_R12, 1u8, true);
    let s_84 = lemma_step_shift_imm64(code, code_base, exts[83], s_83, 3usize, ShiftOp::Shl, REG_R12, 1u8);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_83, s_84, 0);
    // [84] off=294 (0x126) len=3: mov    rax,r12
    lemma_decode_mov_rr64(code, 294, s_84.rip, REG_RAX, REG_R12);
    let s_85 = lemma_step_mov_rr64(code, code_base, exts[84], s_84, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_84, s_85, 1);
    // [85] off=297 (0x129) len=3: shl    r12,1
    lemma_decode_shift_ri64(code, 297, s_85.rip, ShiftOp::Shl, 4u8, REG_R12, 1u8, true);
    let s_86 = lemma_step_shift_imm64(code, code_base, exts[85], s_85, 3usize, ShiftOp::Shl, REG_R12, 1u8);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_85, s_86, 2);
    // [86] off=300 (0x12c) len=3: add    rax,r12
    lemma_decode_alu_rr64(code, 300, s_86.rip, 0x01u8, AluOp::Add, REG_RAX, REG_R12);
    let s_87 = lemma_step_alu_reg_dst(code, code_base, exts[86], s_86, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_R12), spec_reg64(s_86, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_86, s_87, 3);
    // [87] off=303 (0x12f) len=4: shl    r12,0x3
    lemma_decode_shift_ri64(code, 303, s_87.rip, ShiftOp::Shl, 4u8, REG_R12, 3u8, false);
    let s_88 = lemma_step_shift_imm64(code, code_base, exts[87], s_87, 4usize, ShiftOp::Shl, REG_R12, 3u8);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_87, s_88, 4);
    // [88] off=307 (0x133) len=3: add    r12,rax
    lemma_decode_alu_rr64(code, 307, s_88.rip, 0x01u8, AluOp::Add, REG_R12, REG_RAX);
    let s_89 = lemma_step_alu_reg_dst(code, code_base, exts[88], s_88, 3usize, AluOp::Add, Width::W64, true, REG_R12, Operand::Reg(REG_RAX), spec_reg64(s_88, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_88, s_89, 5);
    // [89] off=310 (0x136) len=3: add    r8,r12
    lemma_decode_alu_rr64(code, 310, s_89.rip, 0x01u8, AluOp::Add, REG_R8, REG_R12);
    let s_90 = lemma_step_alu_reg_dst(code, code_base, exts[89], s_89, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_R12), spec_reg64(s_89, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_89, s_90, 6);
    // [90] off=313 (0x139) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 313, s_90.rip, REG_R9);
    let s_91 = lemma_step_alu_reg_dst(code, code_base, exts[90], s_90, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_90, s_91, 7);
    // [91] off=317 (0x13d) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 317, s_91.rip, REG_R10);
    let s_92 = lemma_step_alu_reg_dst(code, code_base, exts[91], s_91, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_91, s_92, 8);
    // [92] off=321 (0x141) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 321, s_92.rip, REG_R11);
    let s_93 = lemma_step_alu_reg_dst(code, code_base, exts[92], s_92, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 83, s0, s_92, s_93, 9);
    lemma_mul38_shifts(c);
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        (c as nat) * 38nat,
        spec_reg64(s_90, REG_R8), b2n(s_90.flags.cf),
        spec_reg64(s_91, REG_R9), b2n(s_91.flags.cf),
        spec_reg64(s_92, REG_R10), b2n(s_92.flags.cf),
        spec_reg64(s_93, REG_R11), b2n(s_93.flags.cf),
    );
    s_93
}

proof fn lemma_mul_pack_b_fold2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(325u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 93, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(354u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
        == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
            + (if s0.flags.cf { 38nat } else { 0nat }),
{
    let s_93 = s0;
    // [93] off=325 (0x145) len=5: mov    eax,0x0
    lemma_read_u32_le_bytes(code, 326, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 325, s_93.rip, REG_RAX, 0x0u32);
    let s_94 = lemma_step_mov_ri(code, code_base, exts[93], s_93, 5usize, Width::W32, true, REG_RAX, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_93, s_94, 0);
    // [94] off=330 (0x14a) len=5: mov    ecx,0x26
    lemma_read_u32_le_bytes(code, 331, 0x26u8, 0x00u8, 0x00u8, 0x00u8, 0x26u32);
    lemma_decode_mov_ri32(code, 330, s_94.rip, REG_RCX, 0x26u32);
    let s_95 = lemma_step_mov_ri(code, code_base, exts[94], s_94, 5usize, Width::W32, true, REG_RCX, 0x26u64);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_94, s_95, 1);
    // [95] off=335 (0x14f) len=4: cmovb  rax,rcx
    lemma_decode_cmovcc_rr64(code, 335, s_95.rip, 2u8, REG_RAX, REG_RCX);
    let s_96 = lemma_step_cmovcc_rr64(code, code_base, exts[95], s_95, 4usize, 2u8, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_95, s_96, 2);
    // [96] off=339 (0x153) len=3: add    r8,rax
    lemma_decode_alu_rr64(code, 339, s_96.rip, 0x01u8, AluOp::Add, REG_R8, REG_RAX);
    let s_97 = lemma_step_alu_reg_dst(code, code_base, exts[96], s_96, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RAX), spec_reg64(s_96, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_96, s_97, 3);
    // [97] off=342 (0x156) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 342, s_97.rip, REG_R9);
    let s_98 = lemma_step_alu_reg_dst(code, code_base, exts[97], s_97, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_97, s_98, 4);
    // [98] off=346 (0x15a) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 346, s_98.rip, REG_R10);
    let s_99 = lemma_step_alu_reg_dst(code, code_base, exts[98], s_98, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_98, s_99, 5);
    // [99] off=350 (0x15e) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 350, s_99.rip, REG_R11);
    let s_100 = lemma_step_alu_reg_dst(code, code_base, exts[99], s_99, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 93, s0, s_99, s_100, 6);
    assert(s_95.flags == s0.flags);
    assert(spec_reg64(s_96, REG_RAX) == if s0.flags.cf { 38u64 } else { 0u64 });
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        if s0.flags.cf { 38nat } else { 0nat },
        spec_reg64(s_97, REG_R8), b2n(s_97.flags.cf),
        spec_reg64(s_98, REG_R9), b2n(s_98.flags.cf),
        spec_reg64(s_99, REG_R10), b2n(s_99.flags.cf),
        spec_reg64(s_100, REG_R11), b2n(s_100.flags.cf),
    );
    s_100
}

proof fn lemma_mul_pack_b_store(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(354u64),
        (spec_reg64(s0, REG_RSP) as nat) + 64 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 32u64) as u64, 32),
    ensures
        spec_exec_n_from(code, code_base, exts, 100, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(374u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 32u64) as u64) == spec_reg64(s0, REG_R8),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64) == spec_reg64(s0, REG_R9),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 48u64) as u64) == spec_reg64(s0, REG_R10),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 56u64) as u64) == spec_reg64(s0, REG_R11),
        spec_mem_eq_outside(s0.mem, s.mem, (spec_reg64(s0, REG_RSP) + 32u64) as u64, 32),
{
    let dst = (spec_reg64(s0, REG_RSP) + 32u64) as u64;
    let s_100 = s0;
    lemma_mem_range_writable_subrange(s_100, dst, 32, (dst + 0u64) as u64, 8);
    // [100] off=354 (0x162) len=5: mov    QWORD PTR [rsp+0x20],r8
    lemma_decode_mov_mr64_rsp_disp(code, 354, s_100.rip, 32i8, REG_R8, true);
    let s_101 = lemma_step_mov_mr64(code, code_base, exts[100], s_100, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_100, REG_RSP).wrapping_add((32i64) as u64), REG_R8);
    lemma_exec_snoc(code, code_base, exts, 100, s0, s_100, s_101, 0);
    lemma_mem_eq_outside_write_u64(s_100.mem, (dst + 0u64) as u64, spec_reg64(s_100, REG_R8), dst, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_100.mem, s_101.mem, dst, 32);
    lemma_mem_range_writable_subrange(s_101, dst, 32, (dst + 8u64) as u64, 8);
    // [101] off=359 (0x167) len=5: mov    QWORD PTR [rsp+0x28],r9
    lemma_decode_mov_mr64_rsp_disp(code, 359, s_101.rip, 40i8, REG_R9, true);
    let s_102 = lemma_step_mov_mr64(code, code_base, exts[101], s_101, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }, spec_reg64(s_101, REG_RSP).wrapping_add((40i64) as u64), REG_R9);
    lemma_exec_snoc(code, code_base, exts, 100, s0, s_101, s_102, 1);
    lemma_mem_eq_outside_write_u64(s_101.mem, (dst + 8u64) as u64, spec_reg64(s_101, REG_R9), dst, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_101.mem, s_102.mem, dst, 32);
    lemma_mem_range_writable_subrange(s_102, dst, 32, (dst + 16u64) as u64, 8);
    // [102] off=364 (0x16c) len=5: mov    QWORD PTR [rsp+0x30],r10
    lemma_decode_mov_mr64_rsp_disp(code, 364, s_102.rip, 48i8, REG_R10, true);
    let s_103 = lemma_step_mov_mr64(code, code_base, exts[102], s_102, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 48i64, rip_rel: false }, spec_reg64(s_102, REG_RSP).wrapping_add((48i64) as u64), REG_R10);
    lemma_exec_snoc(code, code_base, exts, 100, s0, s_102, s_103, 2);
    lemma_mem_eq_outside_write_u64(s_102.mem, (dst + 16u64) as u64, spec_reg64(s_102, REG_R10), dst, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_102.mem, s_103.mem, dst, 32);
    lemma_mem_range_writable_subrange(s_103, dst, 32, (dst + 24u64) as u64, 8);
    // [103] off=369 (0x171) len=5: mov    QWORD PTR [rsp+0x38],r11
    lemma_decode_mov_mr64_rsp_disp(code, 369, s_103.rip, 56i8, REG_R11, true);
    let s_104 = lemma_step_mov_mr64(code, code_base, exts[103], s_103, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 56i64, rip_rel: false }, spec_reg64(s_103, REG_RSP).wrapping_add((56i64) as u64), REG_R11);
    lemma_exec_snoc(code, code_base, exts, 100, s0, s_103, s_104, 3);
    lemma_mem_eq_outside_write_u64(s_103.mem, (dst + 24u64) as u64, spec_reg64(s_103, REG_R11), dst, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_103.mem, s_104.mem, dst, 32);
    lemma_read_write_mem64_same(s_100.mem, dst, spec_reg64(s0, REG_R8));
    lemma_read_write_mem64_disjoint(s_101.mem, (dst + 8u64) as u64, dst, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_102.mem, (dst + 16u64) as u64, dst, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_103.mem, (dst + 24u64) as u64, dst, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_101.mem, (dst + 8u64) as u64, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_102.mem, (dst + 16u64) as u64, (dst + 8u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_103.mem, (dst + 24u64) as u64, (dst + 8u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_102.mem, (dst + 16u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_103.mem, (dst + 24u64) as u64, (dst + 16u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_103.mem, (dst + 24u64) as u64, spec_reg64(s0, REG_R11));
    s_104
}

proof fn lemma_mul_pack_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(200u64),
        (spec_reg64(s0, REG_RDI) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDI), 40),
        (spec_reg64(s0, REG_RSP) as nat) + 64 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 32u64) as u64, 32),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI)), FE_LIMB_MAX),
    ensures
        spec_exec_n_from(code, code_base, exts, 58, s0, 46) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(374u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_mem_eq_outside(s0.mem, s.mem, (spec_reg64(s0, REG_RSP) + 32u64) as u64, 32),
        (val4(
            spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 32u64) as u64),
            spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64),
            spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 48u64) as u64),
            spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 56u64) as u64),
        ) as int) % prime_25519()
            == spec_fe_val(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI))) % prime_25519(),
{
    let arr = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDI));
    let s1 = lemma_mul_pack_b_p1(code, code_base, exts, s0);
    assert(spec_fe_val(&arr) < 3 * (p256() as int)) by {
        lemma_pow_rels();
        assert(FE_LIMB_MAX == 0x0020_0000_0000_0000u64);
    };
    assert(spec_reg64(s1, REG_R12) <= 2u64);
    let s2 = lemma_mul_pack_b_fold1(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 58, s0, s1, s2, 25, 10);
    let s3 = lemma_mul_pack_b_fold2(code, code_base, exts, s2);
    lemma_exec_seq(code, code_base, exts, 58, s0, s2, s3, 35, 7);
    let s4 = lemma_mul_pack_b_store(code, code_base, exts, s3);
    lemma_exec_seq(code, code_base, exts, 58, s0, s3, s4, 42, 4);
    lemma_pack_5x51_math(
        arr,
        spec_reg64(s1, REG_R8), spec_reg64(s1, REG_R9), spec_reg64(s1, REG_R10), spec_reg64(s1, REG_R11), spec_reg64(s1, REG_R12),
        spec_reg64(s2, REG_R8), spec_reg64(s2, REG_R9), spec_reg64(s2, REG_R10), spec_reg64(s2, REG_R11), s2.flags.cf,
        spec_reg64(s3, REG_R8), spec_reg64(s3, REG_R9), spec_reg64(s3, REG_R10), spec_reg64(s3, REG_R11), s3.flags.cf,
    );
    s4
}


proof fn lemma_mul_row0_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(374u64),
        (spec_reg64(s0, REG_RSP) as nat) + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 64),
    ensures
        spec_exec_n_from(code, code_base, exts, 104, s0, 11) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(422u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R11) == 0u64,
        spec_reg64(s, REG_R12) == 0u64,
        spec_reg64(s, REG_R13) == 0u64,
        spec_reg64(s, REG_R14) == 0u64,
        spec_reg64(s, REG_R15) == 0u64,
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)),
        ({
            let sb = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, sb) as nat;
            let b0 = spec_read_u64_mem(s0.mem, (sb + 32u64) as u64) as nat;
            let b1 = spec_read_u64_mem(s0.mem, (sb + 40u64) as u64) as nat;
            (spec_reg64(s, REG_R8) as nat)
                + (spec_reg64(s, REG_R9) as nat) * p64()
                + (spec_reg64(s, REG_R10) as nat) * p128()
                + b2n(s.flags.cf) * p128()
                + b2n(s.flags.of) * p192()
            == a0 * b0 + a0 * b1 * p64()
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_104 = s0;
    lemma_mem_range_readable_subrange(s_104, sb, 64, (sb + 0u64) as u64, 8);
    // [104] off=374 (0x176) len=4: mov    rdx,QWORD PTR [rsp]
    lemma_decode_mov_rm64_rsp_disp(code, 374, s_104.rip, REG_RDX, 0i8, false);
    let s_105 = lemma_step_mov_rm64(code, code_base, exts[104], s_104, 4usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_104, REG_RSP).wrapping_add((0i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_104, s_105, 0);
    lemma_mem_range_readable_subrange(s_105, sb, 64, (sb + 32u64) as u64, 8);
    // [105] off=378 (0x17a) len=7: mulx   r9,r8,QWORD PTR [rsp+0x20]
    lemma_decode_mulx_rm64_rsp_disp(code, 378, s_105.rip, REG_R9, REG_R8, 32i8, true);
    let s_106 = lemma_step_mulx_rm64(code, code_base, exts[105], s_105, 7usize, REG_R9, REG_R8, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_105.mem, spec_reg64(s_105, REG_RSP).wrapping_add((32i64) as u64)), Some((spec_reg64(s_105, REG_RSP).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_105, s_106, 1);
    // [106] off=385 (0x181) len=3: xor    r10d,r10d
    lemma_decode_xor_rr32(code, 385, s_106.rip, REG_R10, REG_R10);
    let s_107 = lemma_step_alu_reg_dst(code, code_base, exts[106], s_106, 3usize, AluOp::Xor, Width::W32, true, REG_R10, Operand::Reg(REG_R10), spec_read_reg_concrete(s_106.regs, REG_R10, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_106, s_107, 2);
    // [107] off=388 (0x184) len=3: xor    r11d,r11d
    lemma_decode_xor_rr32(code, 388, s_107.rip, REG_R11, REG_R11);
    let s_108 = lemma_step_alu_reg_dst(code, code_base, exts[107], s_107, 3usize, AluOp::Xor, Width::W32, true, REG_R11, Operand::Reg(REG_R11), spec_read_reg_concrete(s_107.regs, REG_R11, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_107, s_108, 3);
    // [108] off=391 (0x187) len=3: xor    r12d,r12d
    lemma_decode_xor_rr32(code, 391, s_108.rip, REG_R12, REG_R12);
    let s_109 = lemma_step_alu_reg_dst(code, code_base, exts[108], s_108, 3usize, AluOp::Xor, Width::W32, true, REG_R12, Operand::Reg(REG_R12), spec_read_reg_concrete(s_108.regs, REG_R12, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_108, s_109, 4);
    // [109] off=394 (0x18a) len=3: xor    r13d,r13d
    lemma_decode_xor_rr32(code, 394, s_109.rip, REG_R13, REG_R13);
    let s_110 = lemma_step_alu_reg_dst(code, code_base, exts[109], s_109, 3usize, AluOp::Xor, Width::W32, true, REG_R13, Operand::Reg(REG_R13), spec_read_reg_concrete(s_109.regs, REG_R13, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_109, s_110, 5);
    // [110] off=397 (0x18d) len=3: xor    r14d,r14d
    lemma_decode_xor_rr32(code, 397, s_110.rip, REG_R14, REG_R14);
    let s_111 = lemma_step_alu_reg_dst(code, code_base, exts[110], s_110, 3usize, AluOp::Xor, Width::W32, true, REG_R14, Operand::Reg(REG_R14), spec_read_reg_concrete(s_110.regs, REG_R14, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_110, s_111, 6);
    // [111] off=400 (0x190) len=3: xor    r15d,r15d
    lemma_decode_xor_rr32(code, 400, s_111.rip, REG_R15, REG_R15);
    let s_112 = lemma_step_alu_reg_dst(code, code_base, exts[111], s_111, 3usize, AluOp::Xor, Width::W32, true, REG_R15, Operand::Reg(REG_R15), spec_read_reg_concrete(s_111.regs, REG_R15, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_111, s_112, 7);
    lemma_mem_range_readable_subrange(s_112, sb, 64, (sb + 40u64) as u64, 8);
    // [112] off=403 (0x193) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x28]
    lemma_decode_mulx_rm64_rsp_disp(code, 403, s_112.rip, REG_RCX, REG_RDI, 40i8, true);
    let s_113 = lemma_step_mulx_rm64(code, code_base, exts[112], s_112, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_112.mem, spec_reg64(s_112, REG_RSP).wrapping_add((40i64) as u64)), Some((spec_reg64(s_112, REG_RSP).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_112, s_113, 8);
    // [113] off=410 (0x19a) len=6: adcx   r9,rdi
    lemma_decode_adcx_rr64(code, 410, s_113.rip, REG_R9, REG_RDI);
    let s_114 = lemma_step_adcx_rr64(code, code_base, exts[113], s_113, 6usize, REG_R9, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_113, s_114, 9);
    // [114] off=416 (0x1a0) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 416, s_114.rip, REG_R10, REG_RCX);
    let s_115 = lemma_step_adox_rr64(code, code_base, exts[114], s_114, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 104, s0, s_114, s_115, 10);
    lemma_pow_rels();
    let a0 = spec_read_u64_mem(s0.mem, sb) as nat;
    let b0 = spec_read_u64_mem(s0.mem, (sb + 32u64) as u64) as nat;
    let b1 = spec_read_u64_mem(s0.mem, (sb + 40u64) as u64) as nat;
    assert((spec_reg64(s_115, REG_R8) as nat)
        + (spec_reg64(s_115, REG_R9) as nat) * p64()
        + (spec_reg64(s_115, REG_R10) as nat) * p128()
        + b2n(s_115.flags.cf) * p128()
        + b2n(s_115.flags.of) * p192()
        == a0 * b0 + a0 * b1 * p64())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(),
            (spec_reg64(s_106, REG_R8) as nat) + (spec_reg64(s_106, REG_R9) as nat) * p64() == a0 * b0,
            (spec_reg64(s_113, REG_RDI) as nat) + (spec_reg64(s_113, REG_RCX) as nat) * p64() == a0 * b1,
            (spec_reg64(s_114, REG_R9) as nat) + b2n(s_114.flags.cf) * p64() == (spec_reg64(s_106, REG_R9) as nat) + (spec_reg64(s_113, REG_RDI) as nat),
            (spec_reg64(s_115, REG_R10) as nat) + b2n(s_115.flags.of) * p64() == (spec_reg64(s_113, REG_RCX) as nat),
            spec_reg64(s_115, REG_R8) == spec_reg64(s_106, REG_R8),
            spec_reg64(s_115, REG_R9) == spec_reg64(s_114, REG_R9),
            s_115.flags.cf == s_114.flags.cf;
    s_115
}

proof fn lemma_mul_row0_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(422u64),
        (spec_reg64(s0, REG_RSP) as nat) + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 64),
        spec_reg64(s0, REG_R11) == 0u64,
        spec_reg64(s0, REG_R12) == 0u64,
        spec_reg64(s0, REG_R13) == 0u64,
        spec_reg64(s0, REG_R14) == 0u64,
        spec_reg64(s0, REG_R15) == 0u64,
        spec_reg64(s0, REG_RDX) == spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)),
        ({
            let sb = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, sb) as nat;
            let b0 = spec_read_u64_mem(s0.mem, (sb + 32u64) as u64) as nat;
            let b1 = spec_read_u64_mem(s0.mem, (sb + 40u64) as u64) as nat;
            (spec_reg64(s0, REG_R8) as nat)
                + (spec_reg64(s0, REG_R9) as nat) * p64()
                + (spec_reg64(s0, REG_R10) as nat) * p128()
                + b2n(s0.flags.cf) * p128()
                + b2n(s0.flags.of) * p192()
            == a0 * b0 + a0 * b1 * p64()
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 115, s0, 9) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(477u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R13) == 0u64,
        spec_reg64(s, REG_R14) == 0u64,
        spec_reg64(s, REG_R15) == 0u64,
        ({
            let sb = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, sb) as nat;
            let bv = val4(
                spec_read_u64_mem(s0.mem, (sb + 32u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 40u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 48u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 56u64) as u64),
            );
            val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
                + (spec_reg64(s, REG_R12) as nat) * p256()
            == a0 * bv
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_115 = s0;
    lemma_mem_range_readable_subrange(s_115, sb, 64, (sb + 48u64) as u64, 8);
    // [115] off=422 (0x1a6) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x30]
    lemma_decode_mulx_rm64_rsp_disp(code, 422, s_115.rip, REG_RCX, REG_RDI, 48i8, true);
    let s_116 = lemma_step_mulx_rm64(code, code_base, exts[115], s_115, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 48i64, rip_rel: false }), spec_read_u64_mem(s_115.mem, spec_reg64(s_115, REG_RSP).wrapping_add((48i64) as u64)), Some((spec_reg64(s_115, REG_RSP).wrapping_add((48i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_115, s_116, 0);
    // [116] off=429 (0x1ad) len=6: adcx   r10,rdi
    lemma_decode_adcx_rr64(code, 429, s_116.rip, REG_R10, REG_RDI);
    let s_117 = lemma_step_adcx_rr64(code, code_base, exts[116], s_116, 6usize, REG_R10, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_116, s_117, 1);
    // [117] off=435 (0x1b3) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 435, s_117.rip, REG_R11, REG_RCX);
    let s_118 = lemma_step_adox_rr64(code, code_base, exts[117], s_117, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_117, s_118, 2);
    lemma_mem_range_readable_subrange(s_118, sb, 64, (sb + 56u64) as u64, 8);
    // [118] off=441 (0x1b9) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x38]
    lemma_decode_mulx_rm64_rsp_disp(code, 441, s_118.rip, REG_RCX, REG_RDI, 56i8, true);
    let s_119 = lemma_step_mulx_rm64(code, code_base, exts[118], s_118, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 56i64, rip_rel: false }), spec_read_u64_mem(s_118.mem, spec_reg64(s_118, REG_RSP).wrapping_add((56i64) as u64)), Some((spec_reg64(s_118, REG_RSP).wrapping_add((56i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_118, s_119, 3);
    // [119] off=448 (0x1c0) len=6: adcx   r11,rdi
    lemma_decode_adcx_rr64(code, 448, s_119.rip, REG_R11, REG_RDI);
    let s_120 = lemma_step_adcx_rr64(code, code_base, exts[119], s_119, 6usize, REG_R11, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_119, s_120, 4);
    // [120] off=454 (0x1c6) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 454, s_120.rip, REG_R12, REG_RCX);
    let s_121 = lemma_step_adox_rr64(code, code_base, exts[120], s_120, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_120, s_121, 5);
    // [121] off=460 (0x1cc) len=5: mov    edi,0x0
    lemma_read_u32_le_bytes(code, 461, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 460, s_121.rip, REG_RDI, 0x0u32);
    let s_122 = lemma_step_mov_ri(code, code_base, exts[121], s_121, 5usize, Width::W32, true, REG_RDI, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_121, s_122, 6);
    // [122] off=465 (0x1d1) len=6: adcx   r12,rdi
    lemma_decode_adcx_rr64(code, 465, s_122.rip, REG_R12, REG_RDI);
    let s_123 = lemma_step_adcx_rr64(code, code_base, exts[122], s_122, 6usize, REG_R12, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_122, s_123, 7);
    // [123] off=471 (0x1d7) len=6: adcx   r13,rdi
    lemma_decode_adcx_rr64(code, 471, s_123.rip, REG_R13, REG_RDI);
    let s_124 = lemma_step_adcx_rr64(code, code_base, exts[123], s_123, 6usize, REG_R13, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 115, s0, s_123, s_124, 8);
    lemma_pow_rels();
    let a0_u = spec_read_u64_mem(s0.mem, sb);
    let b0_u = spec_read_u64_mem(s0.mem, (sb + 32u64) as u64);
    let b1_u = spec_read_u64_mem(s0.mem, (sb + 40u64) as u64);
    let b2_u = spec_read_u64_mem(s0.mem, (sb + 48u64) as u64);
    let b3_u = spec_read_u64_mem(s0.mem, (sb + 56u64) as u64);
    lemma_mul4_row0_tail(
        a0_u, b0_u, b1_u, b2_u, b3_u,
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        spec_reg64(s_116, REG_RDI), spec_reg64(s_116, REG_RCX),
        spec_reg64(s_119, REG_RDI), spec_reg64(s_119, REG_RCX),
        spec_reg64(s_117, REG_R10), spec_reg64(s_118, REG_R11), spec_reg64(s_120, REG_R11),
        spec_reg64(s_121, REG_R12), spec_reg64(s_123, REG_R12), spec_reg64(s_124, REG_R13),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        b2n(s_117.flags.cf), b2n(s_118.flags.of),
        b2n(s_120.flags.cf), b2n(s_121.flags.of),
        b2n(s_123.flags.cf), b2n(s_124.flags.cf),
    );
    s_124
}

proof fn lemma_mul_row1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(477u64),
        (spec_reg64(s0, REG_RSP) as nat) + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 64),
        spec_reg64(s0, REG_R13) == 0u64,
        spec_reg64(s0, REG_R14) == 0u64,
        spec_reg64(s0, REG_R15) == 0u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 124, s0, 17) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(578u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R14) == 0u64,
        spec_reg64(s, REG_R15) == 0u64,
        ({
            let sb = spec_reg64(s0, REG_RSP);
            let a1 = spec_read_u64_mem(s0.mem, (sb + 8u64) as u64) as nat;
            let bv = val4(
                spec_read_u64_mem(s0.mem, (sb + 32u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 40u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 48u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 56u64) as u64),
            );
            val4(spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12))
                + (spec_reg64(s, REG_R13) as nat) * p256()
            == val4(spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12))
                + a1 * bv
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_124 = s0;
    // [124] off=477 (0x1dd) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 477, s_124.rip, REG_RAX, REG_RAX);
    let s_125 = lemma_step_alu_reg_dst(code, code_base, exts[124], s_124, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_124.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_124, s_125, 0);
    lemma_mem_range_readable_subrange(s_125, sb, 64, (sb + 8u64) as u64, 8);
    // [125] off=479 (0x1df) len=5: mov    rdx,QWORD PTR [rsp+0x8]
    lemma_decode_mov_rm64_rsp_disp(code, 479, s_125.rip, REG_RDX, 8i8, true);
    let s_126 = lemma_step_mov_rm64(code, code_base, exts[125], s_125, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_125, REG_RSP).wrapping_add((8i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_125, s_126, 1);
    lemma_mem_range_readable_subrange(s_126, sb, 64, (sb + 32u64) as u64, 8);
    // [126] off=484 (0x1e4) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x20]
    lemma_decode_mulx_rm64_rsp_disp(code, 484, s_126.rip, REG_RCX, REG_RDI, 32i8, true);
    let s_127 = lemma_step_mulx_rm64(code, code_base, exts[126], s_126, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_126.mem, spec_reg64(s_126, REG_RSP).wrapping_add((32i64) as u64)), Some((spec_reg64(s_126, REG_RSP).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_126, s_127, 2);
    // [127] off=491 (0x1eb) len=6: adcx   r9,rdi
    lemma_decode_adcx_rr64(code, 491, s_127.rip, REG_R9, REG_RDI);
    let s_128 = lemma_step_adcx_rr64(code, code_base, exts[127], s_127, 6usize, REG_R9, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_127, s_128, 3);
    // [128] off=497 (0x1f1) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 497, s_128.rip, REG_R10, REG_RCX);
    let s_129 = lemma_step_adox_rr64(code, code_base, exts[128], s_128, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_128, s_129, 4);
    lemma_mem_range_readable_subrange(s_129, sb, 64, (sb + 40u64) as u64, 8);
    // [129] off=503 (0x1f7) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x28]
    lemma_decode_mulx_rm64_rsp_disp(code, 503, s_129.rip, REG_RCX, REG_RDI, 40i8, true);
    let s_130 = lemma_step_mulx_rm64(code, code_base, exts[129], s_129, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_129.mem, spec_reg64(s_129, REG_RSP).wrapping_add((40i64) as u64)), Some((spec_reg64(s_129, REG_RSP).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_129, s_130, 5);
    // [130] off=510 (0x1fe) len=6: adcx   r10,rdi
    lemma_decode_adcx_rr64(code, 510, s_130.rip, REG_R10, REG_RDI);
    let s_131 = lemma_step_adcx_rr64(code, code_base, exts[130], s_130, 6usize, REG_R10, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_130, s_131, 6);
    // [131] off=516 (0x204) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 516, s_131.rip, REG_R11, REG_RCX);
    let s_132 = lemma_step_adox_rr64(code, code_base, exts[131], s_131, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_131, s_132, 7);
    lemma_mem_range_readable_subrange(s_132, sb, 64, (sb + 48u64) as u64, 8);
    // [132] off=522 (0x20a) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x30]
    lemma_decode_mulx_rm64_rsp_disp(code, 522, s_132.rip, REG_RCX, REG_RDI, 48i8, true);
    let s_133 = lemma_step_mulx_rm64(code, code_base, exts[132], s_132, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 48i64, rip_rel: false }), spec_read_u64_mem(s_132.mem, spec_reg64(s_132, REG_RSP).wrapping_add((48i64) as u64)), Some((spec_reg64(s_132, REG_RSP).wrapping_add((48i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_132, s_133, 8);
    // [133] off=529 (0x211) len=6: adcx   r11,rdi
    lemma_decode_adcx_rr64(code, 529, s_133.rip, REG_R11, REG_RDI);
    let s_134 = lemma_step_adcx_rr64(code, code_base, exts[133], s_133, 6usize, REG_R11, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_133, s_134, 9);
    // [134] off=535 (0x217) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 535, s_134.rip, REG_R12, REG_RCX);
    let s_135 = lemma_step_adox_rr64(code, code_base, exts[134], s_134, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_134, s_135, 10);
    lemma_mem_range_readable_subrange(s_135, sb, 64, (sb + 56u64) as u64, 8);
    // [135] off=541 (0x21d) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x38]
    lemma_decode_mulx_rm64_rsp_disp(code, 541, s_135.rip, REG_RCX, REG_RDI, 56i8, true);
    let s_136 = lemma_step_mulx_rm64(code, code_base, exts[135], s_135, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 56i64, rip_rel: false }), spec_read_u64_mem(s_135.mem, spec_reg64(s_135, REG_RSP).wrapping_add((56i64) as u64)), Some((spec_reg64(s_135, REG_RSP).wrapping_add((56i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_135, s_136, 11);
    // [136] off=548 (0x224) len=6: adcx   r12,rdi
    lemma_decode_adcx_rr64(code, 548, s_136.rip, REG_R12, REG_RDI);
    let s_137 = lemma_step_adcx_rr64(code, code_base, exts[136], s_136, 6usize, REG_R12, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_136, s_137, 12);
    // [137] off=554 (0x22a) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 554, s_137.rip, REG_R13, REG_RCX);
    let s_138 = lemma_step_adox_rr64(code, code_base, exts[137], s_137, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_137, s_138, 13);
    // [138] off=560 (0x230) len=6: adcx   r13,rax
    lemma_decode_adcx_rr64(code, 560, s_138.rip, REG_R13, REG_RAX);
    let s_139 = lemma_step_adcx_rr64(code, code_base, exts[138], s_138, 6usize, REG_R13, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_138, s_139, 14);
    // [139] off=566 (0x236) len=6: adox   r14,rax
    lemma_decode_adox_rr64(code, 566, s_139.rip, REG_R14, REG_RAX);
    let s_140 = lemma_step_adox_rr64(code, code_base, exts[139], s_139, 6usize, REG_R14, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_139, s_140, 15);
    // [140] off=572 (0x23c) len=6: adcx   r14,rax
    lemma_decode_adcx_rr64(code, 572, s_140.rip, REG_R14, REG_RAX);
    let s_141 = lemma_step_adcx_rr64(code, code_base, exts[140], s_140, 6usize, REG_R14, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_140, s_141, 16);
    let a1_u = spec_read_u64_mem(s0.mem, (sb + 8u64) as u64);
    let b0_u = spec_read_u64_mem(s0.mem, (sb + 32u64) as u64);
    let b1_u = spec_read_u64_mem(s0.mem, (sb + 40u64) as u64);
    let b2_u = spec_read_u64_mem(s0.mem, (sb + 48u64) as u64);
    let b3_u = spec_read_u64_mem(s0.mem, (sb + 56u64) as u64);
    lemma_mul4_row_add(
        a1_u, b0_u, b1_u, b2_u, b3_u,
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        spec_reg64(s_127, REG_RDI), spec_reg64(s_127, REG_RCX),
        spec_reg64(s_130, REG_RDI), spec_reg64(s_130, REG_RCX),
        spec_reg64(s_133, REG_RDI), spec_reg64(s_133, REG_RCX),
        spec_reg64(s_136, REG_RDI), spec_reg64(s_136, REG_RCX),
        spec_reg64(s_129, REG_R10), spec_reg64(s_132, REG_R11), spec_reg64(s_135, REG_R12), spec_reg64(s_138, REG_R13),
        spec_reg64(s_128, REG_R9), spec_reg64(s_131, REG_R10), spec_reg64(s_134, REG_R11), spec_reg64(s_137, REG_R12), spec_reg64(s_139, REG_R13),
        b2n(s_128.flags.cf), b2n(s_129.flags.of),
        b2n(s_131.flags.cf), b2n(s_132.flags.of),
        b2n(s_134.flags.cf), b2n(s_135.flags.of),
        b2n(s_137.flags.cf), b2n(s_138.flags.of),
        b2n(s_139.flags.cf),
    );
    assert(spec_reg64(s_140, REG_R14) == 0u64);
    assert(spec_reg64(s_141, REG_R14) == 0u64);
    s_141
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_mul_row2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(578u64),
        (spec_reg64(s0, REG_RSP) as nat) + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 64),
        spec_reg64(s0, REG_R14) == 0u64,
        spec_reg64(s0, REG_R15) == 0u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 141, s0, 17) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(679u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R15) == 0u64,
        ({
            let sb = spec_reg64(s0, REG_RSP);
            let a2 = spec_read_u64_mem(s0.mem, (sb + 16u64) as u64) as nat;
            let bv = val4(
                spec_read_u64_mem(s0.mem, (sb + 32u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 40u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 48u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 56u64) as u64),
            );
            val4(spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12), spec_reg64(s, REG_R13))
                + (spec_reg64(s, REG_R14) as nat) * p256()
            == val4(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13))
                + a2 * bv
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_141 = s0;
    // [141] off=578 (0x242) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 578, s_141.rip, REG_RAX, REG_RAX);
    let s_142 = lemma_step_alu_reg_dst(code, code_base, exts[141], s_141, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_141.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_141, s_142, 0);
    lemma_mem_range_readable_subrange(s_142, sb, 64, (sb + 16u64) as u64, 8);
    // [142] off=580 (0x244) len=5: mov    rdx,QWORD PTR [rsp+0x10]
    lemma_decode_mov_rm64_rsp_disp(code, 580, s_142.rip, REG_RDX, 16i8, true);
    let s_143 = lemma_step_mov_rm64(code, code_base, exts[142], s_142, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_142, REG_RSP).wrapping_add((16i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_142, s_143, 1);
    lemma_mem_range_readable_subrange(s_143, sb, 64, (sb + 32u64) as u64, 8);
    // [143] off=585 (0x249) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x20]
    lemma_decode_mulx_rm64_rsp_disp(code, 585, s_143.rip, REG_RCX, REG_RDI, 32i8, true);
    let s_144 = lemma_step_mulx_rm64(code, code_base, exts[143], s_143, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_143.mem, spec_reg64(s_143, REG_RSP).wrapping_add((32i64) as u64)), Some((spec_reg64(s_143, REG_RSP).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_143, s_144, 2);
    // [144] off=592 (0x250) len=6: adcx   r10,rdi
    lemma_decode_adcx_rr64(code, 592, s_144.rip, REG_R10, REG_RDI);
    let s_145 = lemma_step_adcx_rr64(code, code_base, exts[144], s_144, 6usize, REG_R10, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_144, s_145, 3);
    // [145] off=598 (0x256) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 598, s_145.rip, REG_R11, REG_RCX);
    let s_146 = lemma_step_adox_rr64(code, code_base, exts[145], s_145, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_145, s_146, 4);
    lemma_mem_range_readable_subrange(s_146, sb, 64, (sb + 40u64) as u64, 8);
    // [146] off=604 (0x25c) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x28]
    lemma_decode_mulx_rm64_rsp_disp(code, 604, s_146.rip, REG_RCX, REG_RDI, 40i8, true);
    let s_147 = lemma_step_mulx_rm64(code, code_base, exts[146], s_146, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_146.mem, spec_reg64(s_146, REG_RSP).wrapping_add((40i64) as u64)), Some((spec_reg64(s_146, REG_RSP).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_146, s_147, 5);
    // [147] off=611 (0x263) len=6: adcx   r11,rdi
    lemma_decode_adcx_rr64(code, 611, s_147.rip, REG_R11, REG_RDI);
    let s_148 = lemma_step_adcx_rr64(code, code_base, exts[147], s_147, 6usize, REG_R11, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_147, s_148, 6);
    // [148] off=617 (0x269) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 617, s_148.rip, REG_R12, REG_RCX);
    let s_149 = lemma_step_adox_rr64(code, code_base, exts[148], s_148, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_148, s_149, 7);
    lemma_mem_range_readable_subrange(s_149, sb, 64, (sb + 48u64) as u64, 8);
    // [149] off=623 (0x26f) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x30]
    lemma_decode_mulx_rm64_rsp_disp(code, 623, s_149.rip, REG_RCX, REG_RDI, 48i8, true);
    let s_150 = lemma_step_mulx_rm64(code, code_base, exts[149], s_149, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 48i64, rip_rel: false }), spec_read_u64_mem(s_149.mem, spec_reg64(s_149, REG_RSP).wrapping_add((48i64) as u64)), Some((spec_reg64(s_149, REG_RSP).wrapping_add((48i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_149, s_150, 8);
    // [150] off=630 (0x276) len=6: adcx   r12,rdi
    lemma_decode_adcx_rr64(code, 630, s_150.rip, REG_R12, REG_RDI);
    let s_151 = lemma_step_adcx_rr64(code, code_base, exts[150], s_150, 6usize, REG_R12, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_150, s_151, 9);
    // [151] off=636 (0x27c) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 636, s_151.rip, REG_R13, REG_RCX);
    let s_152 = lemma_step_adox_rr64(code, code_base, exts[151], s_151, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_151, s_152, 10);
    lemma_mem_range_readable_subrange(s_152, sb, 64, (sb + 56u64) as u64, 8);
    // [152] off=642 (0x282) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x38]
    lemma_decode_mulx_rm64_rsp_disp(code, 642, s_152.rip, REG_RCX, REG_RDI, 56i8, true);
    let s_153 = lemma_step_mulx_rm64(code, code_base, exts[152], s_152, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 56i64, rip_rel: false }), spec_read_u64_mem(s_152.mem, spec_reg64(s_152, REG_RSP).wrapping_add((56i64) as u64)), Some((spec_reg64(s_152, REG_RSP).wrapping_add((56i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_152, s_153, 11);
    // [153] off=649 (0x289) len=6: adcx   r13,rdi
    lemma_decode_adcx_rr64(code, 649, s_153.rip, REG_R13, REG_RDI);
    let s_154 = lemma_step_adcx_rr64(code, code_base, exts[153], s_153, 6usize, REG_R13, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_153, s_154, 12);
    // [154] off=655 (0x28f) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 655, s_154.rip, REG_R14, REG_RCX);
    let s_155 = lemma_step_adox_rr64(code, code_base, exts[154], s_154, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_154, s_155, 13);
    // [155] off=661 (0x295) len=6: adcx   r14,rax
    lemma_decode_adcx_rr64(code, 661, s_155.rip, REG_R14, REG_RAX);
    let s_156 = lemma_step_adcx_rr64(code, code_base, exts[155], s_155, 6usize, REG_R14, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_155, s_156, 14);
    // [156] off=667 (0x29b) len=6: adox   r15,rax
    lemma_decode_adox_rr64(code, 667, s_156.rip, REG_R15, REG_RAX);
    let s_157 = lemma_step_adox_rr64(code, code_base, exts[156], s_156, 6usize, REG_R15, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_156, s_157, 15);
    // [157] off=673 (0x2a1) len=6: adcx   r15,rax
    lemma_decode_adcx_rr64(code, 673, s_157.rip, REG_R15, REG_RAX);
    let s_158 = lemma_step_adcx_rr64(code, code_base, exts[157], s_157, 6usize, REG_R15, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_157, s_158, 16);
    let a2_u = spec_read_u64_mem(s0.mem, (sb + 16u64) as u64);
    let b0_u = spec_read_u64_mem(s0.mem, (sb + 32u64) as u64);
    let b1_u = spec_read_u64_mem(s0.mem, (sb + 40u64) as u64);
    let b2_u = spec_read_u64_mem(s0.mem, (sb + 48u64) as u64);
    let b3_u = spec_read_u64_mem(s0.mem, (sb + 56u64) as u64);
    lemma_mul4_row_add(
        a2_u, b0_u, b1_u, b2_u, b3_u,
        spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13),
        spec_reg64(s_144, REG_RDI), spec_reg64(s_144, REG_RCX),
        spec_reg64(s_147, REG_RDI), spec_reg64(s_147, REG_RCX),
        spec_reg64(s_150, REG_RDI), spec_reg64(s_150, REG_RCX),
        spec_reg64(s_153, REG_RDI), spec_reg64(s_153, REG_RCX),
        spec_reg64(s_146, REG_R11), spec_reg64(s_149, REG_R12), spec_reg64(s_152, REG_R13), spec_reg64(s_155, REG_R14),
        spec_reg64(s_145, REG_R10), spec_reg64(s_148, REG_R11), spec_reg64(s_151, REG_R12), spec_reg64(s_154, REG_R13), spec_reg64(s_156, REG_R14),
        b2n(s_145.flags.cf), b2n(s_146.flags.of),
        b2n(s_148.flags.cf), b2n(s_149.flags.of),
        b2n(s_151.flags.cf), b2n(s_152.flags.of),
        b2n(s_154.flags.cf), b2n(s_155.flags.of),
        b2n(s_156.flags.cf),
    );
    assert(spec_reg64(s_157, REG_R15) == 0u64);
    assert(spec_reg64(s_158, REG_R15) == 0u64);
    s_158
}

#[verifier::rlimit(40)]
proof fn lemma_mul_row3(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(679u64),
        (spec_reg64(s0, REG_RSP) as nat) + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 64),
        ({
            let sb = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, sb) as nat;
            let a1 = spec_read_u64_mem(s0.mem, (sb + 8u64) as u64) as nat;
            let a2 = spec_read_u64_mem(s0.mem, (sb + 16u64) as u64) as nat;
            let bv = val4(
                spec_read_u64_mem(s0.mem, (sb + 32u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 40u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 48u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 56u64) as u64),
            );
            val8(
                spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
                spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_R15),
            ) == (a0 + a1 * p64() + a2 * p128()) * bv
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 158, s0, 15) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(768u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        ({
            let sb = spec_reg64(s0, REG_RSP);
            let av = val4(
                spec_read_u64_mem(s0.mem, sb),
                spec_read_u64_mem(s0.mem, (sb + 8u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 16u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 24u64) as u64),
            );
            let bv = val4(
                spec_read_u64_mem(s0.mem, (sb + 32u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 40u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 48u64) as u64),
                spec_read_u64_mem(s0.mem, (sb + 56u64) as u64),
            );
            val8(
                spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11),
                spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_R15),
            ) == av * bv
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_158 = s0;
    // [158] off=679 (0x2a7) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 679, s_158.rip, REG_RAX, REG_RAX);
    let s_159 = lemma_step_alu_reg_dst(code, code_base, exts[158], s_158, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_158.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_158, s_159, 0);
    lemma_mem_range_readable_subrange(s_159, sb, 64, (sb + 24u64) as u64, 8);
    // [159] off=681 (0x2a9) len=5: mov    rdx,QWORD PTR [rsp+0x18]
    lemma_decode_mov_rm64_rsp_disp(code, 681, s_159.rip, REG_RDX, 24i8, true);
    let s_160 = lemma_step_mov_rm64(code, code_base, exts[159], s_159, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_159, REG_RSP).wrapping_add((24i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_159, s_160, 1);
    lemma_mem_range_readable_subrange(s_160, sb, 64, (sb + 32u64) as u64, 8);
    // [160] off=686 (0x2ae) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x20]
    lemma_decode_mulx_rm64_rsp_disp(code, 686, s_160.rip, REG_RCX, REG_RDI, 32i8, true);
    let s_161 = lemma_step_mulx_rm64(code, code_base, exts[160], s_160, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }), spec_read_u64_mem(s_160.mem, spec_reg64(s_160, REG_RSP).wrapping_add((32i64) as u64)), Some((spec_reg64(s_160, REG_RSP).wrapping_add((32i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_160, s_161, 2);
    // [161] off=693 (0x2b5) len=6: adcx   r11,rdi
    lemma_decode_adcx_rr64(code, 693, s_161.rip, REG_R11, REG_RDI);
    let s_162 = lemma_step_adcx_rr64(code, code_base, exts[161], s_161, 6usize, REG_R11, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_161, s_162, 3);
    // [162] off=699 (0x2bb) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 699, s_162.rip, REG_R12, REG_RCX);
    let s_163 = lemma_step_adox_rr64(code, code_base, exts[162], s_162, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_162, s_163, 4);
    lemma_mem_range_readable_subrange(s_163, sb, 64, (sb + 40u64) as u64, 8);
    // [163] off=705 (0x2c1) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x28]
    lemma_decode_mulx_rm64_rsp_disp(code, 705, s_163.rip, REG_RCX, REG_RDI, 40i8, true);
    let s_164 = lemma_step_mulx_rm64(code, code_base, exts[163], s_163, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }), spec_read_u64_mem(s_163.mem, spec_reg64(s_163, REG_RSP).wrapping_add((40i64) as u64)), Some((spec_reg64(s_163, REG_RSP).wrapping_add((40i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_163, s_164, 5);
    // [164] off=712 (0x2c8) len=6: adcx   r12,rdi
    lemma_decode_adcx_rr64(code, 712, s_164.rip, REG_R12, REG_RDI);
    let s_165 = lemma_step_adcx_rr64(code, code_base, exts[164], s_164, 6usize, REG_R12, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_164, s_165, 6);
    // [165] off=718 (0x2ce) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 718, s_165.rip, REG_R13, REG_RCX);
    let s_166 = lemma_step_adox_rr64(code, code_base, exts[165], s_165, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_165, s_166, 7);
    lemma_mem_range_readable_subrange(s_166, sb, 64, (sb + 48u64) as u64, 8);
    // [166] off=724 (0x2d4) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x30]
    lemma_decode_mulx_rm64_rsp_disp(code, 724, s_166.rip, REG_RCX, REG_RDI, 48i8, true);
    let s_167 = lemma_step_mulx_rm64(code, code_base, exts[166], s_166, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 48i64, rip_rel: false }), spec_read_u64_mem(s_166.mem, spec_reg64(s_166, REG_RSP).wrapping_add((48i64) as u64)), Some((spec_reg64(s_166, REG_RSP).wrapping_add((48i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_166, s_167, 8);
    // [167] off=731 (0x2db) len=6: adcx   r13,rdi
    lemma_decode_adcx_rr64(code, 731, s_167.rip, REG_R13, REG_RDI);
    let s_168 = lemma_step_adcx_rr64(code, code_base, exts[167], s_167, 6usize, REG_R13, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_167, s_168, 9);
    // [168] off=737 (0x2e1) len=6: adox   r14,rcx
    lemma_decode_adox_rr64(code, 737, s_168.rip, REG_R14, REG_RCX);
    let s_169 = lemma_step_adox_rr64(code, code_base, exts[168], s_168, 6usize, REG_R14, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_168, s_169, 10);
    lemma_mem_range_readable_subrange(s_169, sb, 64, (sb + 56u64) as u64, 8);
    // [169] off=743 (0x2e7) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x38]
    lemma_decode_mulx_rm64_rsp_disp(code, 743, s_169.rip, REG_RCX, REG_RDI, 56i8, true);
    let s_170 = lemma_step_mulx_rm64(code, code_base, exts[169], s_169, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 56i64, rip_rel: false }), spec_read_u64_mem(s_169.mem, spec_reg64(s_169, REG_RSP).wrapping_add((56i64) as u64)), Some((spec_reg64(s_169, REG_RSP).wrapping_add((56i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_169, s_170, 11);
    // [170] off=750 (0x2ee) len=6: adcx   r14,rdi
    lemma_decode_adcx_rr64(code, 750, s_170.rip, REG_R14, REG_RDI);
    let s_171 = lemma_step_adcx_rr64(code, code_base, exts[170], s_170, 6usize, REG_R14, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_170, s_171, 12);
    // [171] off=756 (0x2f4) len=6: adox   r15,rcx
    lemma_decode_adox_rr64(code, 756, s_171.rip, REG_R15, REG_RCX);
    let s_172 = lemma_step_adox_rr64(code, code_base, exts[171], s_171, 6usize, REG_R15, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_171, s_172, 13);
    // [172] off=762 (0x2fa) len=6: adcx   r15,rax
    lemma_decode_adcx_rr64(code, 762, s_172.rip, REG_R15, REG_RAX);
    let s_173 = lemma_step_adcx_rr64(code, code_base, exts[172], s_172, 6usize, REG_R15, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_172, s_173, 14);
    let a0_u = spec_read_u64_mem(s0.mem, sb);
    let a1_u = spec_read_u64_mem(s0.mem, (sb + 8u64) as u64);
    let a2_u = spec_read_u64_mem(s0.mem, (sb + 16u64) as u64);
    let a3_u = spec_read_u64_mem(s0.mem, (sb + 24u64) as u64);
    let b0_u = spec_read_u64_mem(s0.mem, (sb + 32u64) as u64);
    let b1_u = spec_read_u64_mem(s0.mem, (sb + 40u64) as u64);
    let b2_u = spec_read_u64_mem(s0.mem, (sb + 48u64) as u64);
    let b3_u = spec_read_u64_mem(s0.mem, (sb + 56u64) as u64);
    lemma_mul4_row3_add(
        a0_u, a1_u, a2_u, a3_u, b0_u, b1_u, b2_u, b3_u,
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_R15),
        spec_reg64(s_161, REG_RDI), spec_reg64(s_161, REG_RCX),
        spec_reg64(s_164, REG_RDI), spec_reg64(s_164, REG_RCX),
        spec_reg64(s_167, REG_RDI), spec_reg64(s_167, REG_RCX),
        spec_reg64(s_170, REG_RDI), spec_reg64(s_170, REG_RCX),
        spec_reg64(s_163, REG_R12), spec_reg64(s_166, REG_R13), spec_reg64(s_169, REG_R14), spec_reg64(s_172, REG_R15),
        spec_reg64(s_162, REG_R11), spec_reg64(s_165, REG_R12), spec_reg64(s_168, REG_R13), spec_reg64(s_171, REG_R14), spec_reg64(s_173, REG_R15),
        b2n(s_162.flags.cf), b2n(s_163.flags.of),
        b2n(s_165.flags.cf), b2n(s_166.flags.of),
        b2n(s_168.flags.cf), b2n(s_169.flags.of),
        b2n(s_171.flags.cf), b2n(s_172.flags.of),
        b2n(s_173.flags.cf),
    );
    s_173
}

proof fn lemma_mul_phase4a1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(768u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 173, s0, 8) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(809u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RAX) == 0u64,
        spec_reg64(s, REG_RDX) == 38u64,
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        (spec_reg64(s, REG_R8) as nat)
            + (spec_reg64(s, REG_R9) as nat) * p64()
            + (spec_reg64(s, REG_R10) as nat) * p128()
            + b2n(s.flags.cf) * p128()
            + b2n(s.flags.of) * p192()
        == (spec_reg64(s0, REG_R8) as nat)
            + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R12) as nat) * 38nat
            + (spec_reg64(s0, REG_R13) as nat) * 38nat * p64(),
{
    let s_173 = s0;
    // [173] off=768 (0x300) len=5: mov    edx,0x26
    lemma_read_u32_le_bytes(code, 769, 0x26u8, 0x00u8, 0x00u8, 0x00u8, 0x26u32);
    lemma_decode_mov_ri32(code, 768, s_173.rip, REG_RDX, 0x26u32);
    let s_174 = lemma_step_mov_ri(code, code_base, exts[173], s_173, 5usize, Width::W32, true, REG_RDX, 0x26u64);
    lemma_exec_snoc(code, code_base, exts, 173, s0, s_173, s_174, 0);
    // [174] off=773 (0x305) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 773, s_174.rip, REG_RAX, REG_RAX);
    let s_175 = lemma_step_alu_reg_dst(code, code_base, exts[174], s_174, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_174.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 173, s0, s_174, s_175, 1);
    // [175] off=775 (0x307) len=5: mulx   rcx,rdi,r12
    lemma_decode_mulx_rr64(code, 775, s_175.rip, REG_RCX, REG_RDI, REG_R12);
    let s_176 = lemma_step_mulx_rm64(code, code_base, exts[175], s_175, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_R12), spec_reg64(s_175, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 173, s0, s_175, s_176, 2);
    // [176] off=780 (0x30c) len=6: adcx   r8,rdi
    lemma_decode_adcx_rr64(code, 780, s_176.rip, REG_R8, REG_RDI);
    let s_177 = lemma_step_adcx_rr64(code, code_base, exts[176], s_176, 6usize, REG_R8, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 173, s0, s_176, s_177, 3);
    // [177] off=786 (0x312) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 786, s_177.rip, REG_R9, REG_RCX);
    let s_178 = lemma_step_adox_rr64(code, code_base, exts[177], s_177, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 173, s0, s_177, s_178, 4);
    // [178] off=792 (0x318) len=5: mulx   rcx,rdi,r13
    lemma_decode_mulx_rr64(code, 792, s_178.rip, REG_RCX, REG_RDI, REG_R13);
    let s_179 = lemma_step_mulx_rm64(code, code_base, exts[178], s_178, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_R13), spec_reg64(s_178, REG_R13), None);
    lemma_exec_snoc(code, code_base, exts, 173, s0, s_178, s_179, 5);
    // [179] off=797 (0x31d) len=6: adcx   r9,rdi
    lemma_decode_adcx_rr64(code, 797, s_179.rip, REG_R9, REG_RDI);
    let s_180 = lemma_step_adcx_rr64(code, code_base, exts[179], s_179, 6usize, REG_R9, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 173, s0, s_179, s_180, 6);
    // [180] off=803 (0x323) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 803, s_180.rip, REG_R10, REG_RCX);
    let s_181 = lemma_step_adox_rr64(code, code_base, exts[180], s_180, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 173, s0, s_180, s_181, 7);
    lemma_pow_rels();
    assert((spec_reg64(s_181, REG_R8) as nat)
        + (spec_reg64(s_181, REG_R9) as nat) * p64()
        + (spec_reg64(s_181, REG_R10) as nat) * p128()
        + b2n(s_181.flags.cf) * p128()
        + b2n(s_181.flags.of) * p192()
        == (spec_reg64(s0, REG_R8) as nat)
            + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R12) as nat) * 38nat
            + (spec_reg64(s0, REG_R13) as nat) * 38nat * p64())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(),
            (spec_reg64(s_176, REG_RDI) as nat) + (spec_reg64(s_176, REG_RCX) as nat) * p64() == 38nat * (spec_reg64(s0, REG_R12) as nat),
            (spec_reg64(s_179, REG_RDI) as nat) + (spec_reg64(s_179, REG_RCX) as nat) * p64() == 38nat * (spec_reg64(s0, REG_R13) as nat),
            (spec_reg64(s_177, REG_R8) as nat) + b2n(s_177.flags.cf) * p64() == (spec_reg64(s0, REG_R8) as nat) + (spec_reg64(s_176, REG_RDI) as nat),
            (spec_reg64(s_178, REG_R9) as nat) + b2n(s_178.flags.of) * p64() == (spec_reg64(s0, REG_R9) as nat) + (spec_reg64(s_176, REG_RCX) as nat),
            (spec_reg64(s_180, REG_R9) as nat) + b2n(s_180.flags.cf) * p64() == (spec_reg64(s_178, REG_R9) as nat) + (spec_reg64(s_179, REG_RDI) as nat) + b2n(s_177.flags.cf),
            (spec_reg64(s_181, REG_R10) as nat) + b2n(s_181.flags.of) * p64() == (spec_reg64(s0, REG_R10) as nat) + (spec_reg64(s_179, REG_RCX) as nat) + b2n(s_178.flags.of),
            spec_reg64(s_181, REG_R8) == spec_reg64(s_177, REG_R8),
            spec_reg64(s_181, REG_R9) == spec_reg64(s_180, REG_R9),
            s_181.flags.cf == s_180.flags.cf;
    s_181
}

proof fn lemma_mul_phase4a2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(809u64),
        spec_reg64(s0, REG_RAX) == 0u64,
        spec_reg64(s0, REG_RDX) == 38u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 181, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(849u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        (spec_reg64(s, REG_R10) as nat) * p128()
            + (spec_reg64(s, REG_R11) as nat) * p192()
            + (spec_reg64(s, REG_RCX) as nat) * p256()
            + b2n(s.flags.cf) * p256() * p64()
        == (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192()
            + b2n(s0.flags.cf) * p128()
            + b2n(s0.flags.of) * p192()
            + (spec_reg64(s0, REG_R14) as nat) * 38nat * p128()
            + (spec_reg64(s0, REG_R15) as nat) * 38nat * p192(),
{
    let s_181 = s0;
    // [181] off=809 (0x329) len=5: mulx   rcx,rdi,r14
    lemma_decode_mulx_rr64(code, 809, s_181.rip, REG_RCX, REG_RDI, REG_R14);
    let s_182 = lemma_step_mulx_rm64(code, code_base, exts[181], s_181, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_R14), spec_reg64(s_181, REG_R14), None);
    lemma_exec_snoc(code, code_base, exts, 181, s0, s_181, s_182, 0);
    // [182] off=814 (0x32e) len=6: adcx   r10,rdi
    lemma_decode_adcx_rr64(code, 814, s_182.rip, REG_R10, REG_RDI);
    let s_183 = lemma_step_adcx_rr64(code, code_base, exts[182], s_182, 6usize, REG_R10, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 181, s0, s_182, s_183, 1);
    // [183] off=820 (0x334) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 820, s_183.rip, REG_R11, REG_RCX);
    let s_184 = lemma_step_adox_rr64(code, code_base, exts[183], s_183, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 181, s0, s_183, s_184, 2);
    // [184] off=826 (0x33a) len=5: mulx   rcx,rdi,r15
    lemma_decode_mulx_rr64(code, 826, s_184.rip, REG_RCX, REG_RDI, REG_R15);
    let s_185 = lemma_step_mulx_rm64(code, code_base, exts[184], s_184, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_R15), spec_reg64(s_184, REG_R15), None);
    lemma_exec_snoc(code, code_base, exts, 181, s0, s_184, s_185, 3);
    // [185] off=831 (0x33f) len=6: adcx   r11,rdi
    lemma_decode_adcx_rr64(code, 831, s_185.rip, REG_R11, REG_RDI);
    let s_186 = lemma_step_adcx_rr64(code, code_base, exts[185], s_185, 6usize, REG_R11, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 181, s0, s_185, s_186, 4);
    // [186] off=837 (0x345) len=6: adox   rcx,rax
    lemma_decode_adox_rr64(code, 837, s_186.rip, REG_RCX, REG_RAX);
    let s_187 = lemma_step_adox_rr64(code, code_base, exts[186], s_186, 6usize, REG_RCX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 181, s0, s_186, s_187, 5);
    // [187] off=843 (0x34b) len=6: adcx   rcx,rax
    lemma_decode_adcx_rr64(code, 843, s_187.rip, REG_RCX, REG_RAX);
    let s_188 = lemma_step_adcx_rr64(code, code_base, exts[187], s_187, 6usize, REG_RCX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 181, s0, s_187, s_188, 6);
    lemma_pow_rels();
    assert((spec_reg64(s_188, REG_R10) as nat) * p128()
        + (spec_reg64(s_188, REG_R11) as nat) * p192()
        + (spec_reg64(s_188, REG_RCX) as nat) * p256()
        + b2n(s_188.flags.cf) * p256() * p64()
        == (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192()
            + b2n(s0.flags.cf) * p128()
            + b2n(s0.flags.of) * p192()
            + (spec_reg64(s0, REG_R14) as nat) * 38nat * p128()
            + (spec_reg64(s0, REG_R15) as nat) * 38nat * p192())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (spec_reg64(s_182, REG_RDI) as nat) + (spec_reg64(s_182, REG_RCX) as nat) * p64() == 38nat * (spec_reg64(s0, REG_R14) as nat),
            (spec_reg64(s_185, REG_RDI) as nat) + (spec_reg64(s_185, REG_RCX) as nat) * p64() == 38nat * (spec_reg64(s0, REG_R15) as nat),
            (spec_reg64(s_183, REG_R10) as nat) + b2n(s_183.flags.cf) * p64() == (spec_reg64(s0, REG_R10) as nat) + (spec_reg64(s_182, REG_RDI) as nat) + b2n(s0.flags.cf),
            (spec_reg64(s_184, REG_R11) as nat) + b2n(s_184.flags.of) * p64() == (spec_reg64(s0, REG_R11) as nat) + (spec_reg64(s_182, REG_RCX) as nat) + b2n(s0.flags.of),
            (spec_reg64(s_186, REG_R11) as nat) + b2n(s_186.flags.cf) * p64() == (spec_reg64(s_184, REG_R11) as nat) + (spec_reg64(s_185, REG_RDI) as nat) + b2n(s_183.flags.cf),
            (spec_reg64(s_187, REG_RCX) as nat) + b2n(s_187.flags.of) * p64() == (spec_reg64(s_185, REG_RCX) as nat) + b2n(s_184.flags.of),
            (spec_reg64(s_188, REG_RCX) as nat) + b2n(s_188.flags.cf) * p64() == (spec_reg64(s_187, REG_RCX) as nat) + b2n(s_186.flags.cf),
            spec_reg64(s_188, REG_R10) == spec_reg64(s_183, REG_R10),
            spec_reg64(s_188, REG_R11) == spec_reg64(s_186, REG_R11);
    s_188
}

proof fn lemma_mul_phase4b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(849u64),
        spec_reg64(s0, REG_RCX) <= 100u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 188, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(883u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
        == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
            + (spec_reg64(s0, REG_RCX) as nat) * 38nat,
{
    let c = spec_reg64(s0, REG_RCX);
    let s_188 = s0;
    // [188] off=849 (0x351) len=3: shl    rcx,1
    lemma_decode_shift_ri64(code, 849, s_188.rip, ShiftOp::Shl, 4u8, REG_RCX, 1u8, true);
    let s_189 = lemma_step_shift_imm64(code, code_base, exts[188], s_188, 3usize, ShiftOp::Shl, REG_RCX, 1u8);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_188, s_189, 0);
    // [189] off=852 (0x354) len=3: mov    rax,rcx
    lemma_decode_mov_rr64(code, 852, s_189.rip, REG_RAX, REG_RCX);
    let s_190 = lemma_step_mov_rr64(code, code_base, exts[189], s_189, 3usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_189, s_190, 1);
    // [190] off=855 (0x357) len=3: shl    rcx,1
    lemma_decode_shift_ri64(code, 855, s_190.rip, ShiftOp::Shl, 4u8, REG_RCX, 1u8, true);
    let s_191 = lemma_step_shift_imm64(code, code_base, exts[190], s_190, 3usize, ShiftOp::Shl, REG_RCX, 1u8);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_190, s_191, 2);
    // [191] off=858 (0x35a) len=3: add    rax,rcx
    lemma_decode_alu_rr64(code, 858, s_191.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    let s_192 = lemma_step_alu_reg_dst(code, code_base, exts[191], s_191, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), spec_reg64(s_191, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_191, s_192, 3);
    // [192] off=861 (0x35d) len=4: shl    rcx,0x3
    lemma_decode_shift_ri64(code, 861, s_192.rip, ShiftOp::Shl, 4u8, REG_RCX, 3u8, false);
    let s_193 = lemma_step_shift_imm64(code, code_base, exts[192], s_192, 4usize, ShiftOp::Shl, REG_RCX, 3u8);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_192, s_193, 4);
    // [193] off=865 (0x361) len=3: add    rcx,rax
    lemma_decode_alu_rr64(code, 865, s_193.rip, 0x01u8, AluOp::Add, REG_RCX, REG_RAX);
    let s_194 = lemma_step_alu_reg_dst(code, code_base, exts[193], s_193, 3usize, AluOp::Add, Width::W64, true, REG_RCX, Operand::Reg(REG_RAX), spec_reg64(s_193, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_193, s_194, 5);
    // [194] off=868 (0x364) len=3: add    r8,rcx
    lemma_decode_alu_rr64(code, 868, s_194.rip, 0x01u8, AluOp::Add, REG_R8, REG_RCX);
    let s_195 = lemma_step_alu_reg_dst(code, code_base, exts[194], s_194, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RCX), spec_reg64(s_194, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_194, s_195, 6);
    // [195] off=871 (0x367) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 871, s_195.rip, REG_R9);
    let s_196 = lemma_step_alu_reg_dst(code, code_base, exts[195], s_195, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_195, s_196, 7);
    // [196] off=875 (0x36b) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 875, s_196.rip, REG_R10);
    let s_197 = lemma_step_alu_reg_dst(code, code_base, exts[196], s_196, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_196, s_197, 8);
    // [197] off=879 (0x36f) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 879, s_197.rip, REG_R11);
    let s_198 = lemma_step_alu_reg_dst(code, code_base, exts[197], s_197, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 188, s0, s_197, s_198, 9);
    lemma_mul38_shifts(c);
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        (c as nat) * 38nat,
        spec_reg64(s_195, REG_R8), b2n(s_195.flags.cf),
        spec_reg64(s_196, REG_R9), b2n(s_196.flags.cf),
        spec_reg64(s_197, REG_R10), b2n(s_197.flags.cf),
        spec_reg64(s_198, REG_R11), b2n(s_198.flags.cf),
    );
    s_198
}

proof fn lemma_mul_phase4c(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(883u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 198, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(912u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
        == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
            + (if s0.flags.cf { 38nat } else { 0nat }),
{
    let s_198 = s0;
    // [198] off=883 (0x373) len=5: mov    eax,0x0
    lemma_read_u32_le_bytes(code, 884, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 883, s_198.rip, REG_RAX, 0x0u32);
    let s_199 = lemma_step_mov_ri(code, code_base, exts[198], s_198, 5usize, Width::W32, true, REG_RAX, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 198, s0, s_198, s_199, 0);
    // [199] off=888 (0x378) len=5: mov    ecx,0x26
    lemma_read_u32_le_bytes(code, 889, 0x26u8, 0x00u8, 0x00u8, 0x00u8, 0x26u32);
    lemma_decode_mov_ri32(code, 888, s_199.rip, REG_RCX, 0x26u32);
    let s_200 = lemma_step_mov_ri(code, code_base, exts[199], s_199, 5usize, Width::W32, true, REG_RCX, 0x26u64);
    lemma_exec_snoc(code, code_base, exts, 198, s0, s_199, s_200, 1);
    // [200] off=893 (0x37d) len=4: cmovb  rax,rcx
    lemma_decode_cmovcc_rr64(code, 893, s_200.rip, 2u8, REG_RAX, REG_RCX);
    let s_201 = lemma_step_cmovcc_rr64(code, code_base, exts[200], s_200, 4usize, 2u8, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 198, s0, s_200, s_201, 2);
    // [201] off=897 (0x381) len=3: add    r8,rax
    lemma_decode_alu_rr64(code, 897, s_201.rip, 0x01u8, AluOp::Add, REG_R8, REG_RAX);
    let s_202 = lemma_step_alu_reg_dst(code, code_base, exts[201], s_201, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RAX), spec_reg64(s_201, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 198, s0, s_201, s_202, 3);
    // [202] off=900 (0x384) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 900, s_202.rip, REG_R9);
    let s_203 = lemma_step_alu_reg_dst(code, code_base, exts[202], s_202, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 198, s0, s_202, s_203, 4);
    // [203] off=904 (0x388) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 904, s_203.rip, REG_R10);
    let s_204 = lemma_step_alu_reg_dst(code, code_base, exts[203], s_203, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 198, s0, s_203, s_204, 5);
    // [204] off=908 (0x38c) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 908, s_204.rip, REG_R11);
    let s_205 = lemma_step_alu_reg_dst(code, code_base, exts[204], s_204, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 198, s0, s_204, s_205, 6);
    assert(s_200.flags == s0.flags);
    assert(spec_reg64(s_201, REG_RAX) == if s0.flags.cf { 38u64 } else { 0u64 });
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        if s0.flags.cf { 38nat } else { 0nat },
        spec_reg64(s_202, REG_R8), b2n(s_202.flags.cf),
        spec_reg64(s_203, REG_R9), b2n(s_203.flags.cf),
        spec_reg64(s_204, REG_R10), b2n(s_204.flags.cf),
        spec_reg64(s_205, REG_R11), b2n(s_205.flags.cf),
    );
    s_205
}

proof fn lemma_mul_phase5a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(912u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 205, s0, 17) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(974u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == 0x0007_ffff_ffff_ffffu64,
        spec_reg64(s, REG_R14) == (spec_reg64(s0, REG_R8) & 0x0007_ffff_ffff_ffffu64).wrapping_add(mul(spec_reg64(s0, REG_R11) >> 63u64, 19u64)),
        spec_reg64(s, REG_RSI) == (spec_reg64(s0, REG_R8) >> 51u64) | (spec_reg64(s0, REG_R9) << 13u64),
{
    let s_205 = s0;
    // [205] off=912 (0x390) len=10: movabs r12,0x7ffffffffffff
    assert(spec_pack_u64(0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0x07u8, 0x00u8) == 0x7ffffffffffffu64) by (bit_vector);
    lemma_read_u64_le_bytes(code, 914, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0x07u8, 0x00u8, 0x7ffffffffffffu64);
    lemma_decode_mov_abs_ri64(code, 912, s_205.rip, REG_R12, 0x7ffffffffffffu64);
    let s_206 = lemma_step_mov_ri(code, code_base, exts[205], s_205, 10usize, Width::W64, true, REG_R12, 0x7ffffffffffffu64);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_205, s_206, 0);
    // [206] off=922 (0x39a) len=3: mov    r13,r11
    lemma_decode_mov_rr64(code, 922, s_206.rip, REG_R13, REG_R11);
    let s_207 = lemma_step_mov_rr64(code, code_base, exts[206], s_206, 3usize, REG_R13, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_206, s_207, 1);
    // [207] off=925 (0x39d) len=4: shr    r13,0x3f
    lemma_decode_shift_ri64(code, 925, s_207.rip, ShiftOp::Shr, 5u8, REG_R13, 63u8, false);
    let s_208 = lemma_step_shift_imm64(code, code_base, exts[207], s_207, 4usize, ShiftOp::Shr, REG_R13, 63u8);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_207, s_208, 2);
    // [208] off=929 (0x3a1) len=3: mov    rax,r13
    lemma_decode_mov_rr64(code, 929, s_208.rip, REG_RAX, REG_R13);
    let s_209 = lemma_step_mov_rr64(code, code_base, exts[208], s_208, 3usize, REG_RAX, REG_R13);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_208, s_209, 3);
    // [209] off=932 (0x3a4) len=3: shl    rax,1
    lemma_decode_shift_ri64(code, 932, s_209.rip, ShiftOp::Shl, 4u8, REG_RAX, 1u8, true);
    let s_210 = lemma_step_shift_imm64(code, code_base, exts[209], s_209, 3usize, ShiftOp::Shl, REG_RAX, 1u8);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_209, s_210, 4);
    // [210] off=935 (0x3a7) len=3: mov    rcx,rax
    lemma_decode_mov_rr64(code, 935, s_210.rip, REG_RCX, REG_RAX);
    let s_211 = lemma_step_mov_rr64(code, code_base, exts[210], s_210, 3usize, REG_RCX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_210, s_211, 5);
    // [211] off=938 (0x3aa) len=4: shl    rax,0x3
    lemma_decode_shift_ri64(code, 938, s_211.rip, ShiftOp::Shl, 4u8, REG_RAX, 3u8, false);
    let s_212 = lemma_step_shift_imm64(code, code_base, exts[211], s_211, 4usize, ShiftOp::Shl, REG_RAX, 3u8);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_211, s_212, 6);
    // [212] off=942 (0x3ae) len=3: add    rax,rcx
    lemma_decode_alu_rr64(code, 942, s_212.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    let s_213 = lemma_step_alu_reg_dst(code, code_base, exts[212], s_212, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), spec_reg64(s_212, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_212, s_213, 7);
    // [213] off=945 (0x3b1) len=3: add    rax,r13
    lemma_decode_alu_rr64(code, 945, s_213.rip, 0x01u8, AluOp::Add, REG_RAX, REG_R13);
    let s_214 = lemma_step_alu_reg_dst(code, code_base, exts[213], s_213, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_R13), spec_reg64(s_213, REG_R13), None);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_213, s_214, 8);
    // [214] off=948 (0x3b4) len=3: mov    r14,r8
    lemma_decode_mov_rr64(code, 948, s_214.rip, REG_R14, REG_R8);
    let s_215 = lemma_step_mov_rr64(code, code_base, exts[214], s_214, 3usize, REG_R14, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_214, s_215, 9);
    // [215] off=951 (0x3b7) len=3: and    r14,r12
    lemma_decode_alu_rr64(code, 951, s_215.rip, 0x21u8, AluOp::And, REG_R14, REG_R12);
    let s_216 = lemma_step_alu_reg_dst(code, code_base, exts[215], s_215, 3usize, AluOp::And, Width::W64, true, REG_R14, Operand::Reg(REG_R12), spec_reg64(s_215, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_215, s_216, 10);
    // [216] off=954 (0x3ba) len=3: add    r14,rax
    lemma_decode_alu_rr64(code, 954, s_216.rip, 0x01u8, AluOp::Add, REG_R14, REG_RAX);
    let s_217 = lemma_step_alu_reg_dst(code, code_base, exts[216], s_216, 3usize, AluOp::Add, Width::W64, true, REG_R14, Operand::Reg(REG_RAX), spec_reg64(s_216, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_216, s_217, 11);
    // [217] off=957 (0x3bd) len=3: mov    rsi,r8
    lemma_decode_mov_rr64(code, 957, s_217.rip, REG_RSI, REG_R8);
    let s_218 = lemma_step_mov_rr64(code, code_base, exts[217], s_217, 3usize, REG_RSI, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_217, s_218, 12);
    // [218] off=960 (0x3c0) len=4: shr    rsi,0x33
    lemma_decode_shift_ri64(code, 960, s_218.rip, ShiftOp::Shr, 5u8, REG_RSI, 51u8, false);
    let s_219 = lemma_step_shift_imm64(code, code_base, exts[218], s_218, 4usize, ShiftOp::Shr, REG_RSI, 51u8);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_218, s_219, 13);
    // [219] off=964 (0x3c4) len=3: mov    rdi,r9
    lemma_decode_mov_rr64(code, 964, s_219.rip, REG_RDI, REG_R9);
    let s_220 = lemma_step_mov_rr64(code, code_base, exts[219], s_219, 3usize, REG_RDI, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_219, s_220, 14);
    // [220] off=967 (0x3c7) len=4: shl    rdi,0xd
    lemma_decode_shift_ri64(code, 967, s_220.rip, ShiftOp::Shl, 4u8, REG_RDI, 13u8, false);
    let s_221 = lemma_step_shift_imm64(code, code_base, exts[220], s_220, 4usize, ShiftOp::Shl, REG_RDI, 13u8);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_220, s_221, 15);
    // [221] off=971 (0x3cb) len=3: or     rsi,rdi
    lemma_decode_alu_rr64(code, 971, s_221.rip, 0x09u8, AluOp::Or, REG_RSI, REG_RDI);
    let s_222 = lemma_step_alu_reg_dst(code, code_base, exts[221], s_221, 3usize, AluOp::Or, Width::W64, true, REG_RSI, Operand::Reg(REG_RDI), spec_reg64(s_221, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 205, s0, s_221, s_222, 16);
    let r11_u = spec_reg64(s0, REG_R11);
    assert((r11_u >> 63u64) <= 1u64) by (bit_vector);
    lemma_mul19_shifts(r11_u >> 63u64);
    s_222
}

proof fn lemma_mul_phase5b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(974u64),
        spec_reg64(s0, REG_R12) == 0x0007_ffff_ffff_ffffu64,
        (spec_reg64(s0, REG_RSP) as nat) + 72 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 72),
    ensures
        spec_exec_n_from(code, code_base, exts, 222, s0, 16) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1029u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI) & 0x0007_ffff_ffff_ffffu64,
        spec_reg64(s, REG_RBX) == ((spec_reg64(s0, REG_R9) >> 38u64) | (spec_reg64(s0, REG_R10) << 26u64)) & 0x0007_ffff_ffff_ffffu64,
        spec_reg64(s, REG_RBP) == ((spec_reg64(s0, REG_R10) >> 25u64) | (spec_reg64(s0, REG_R11) << 39u64)) & 0x0007_ffff_ffff_ffffu64,
        spec_reg64(s, REG_R11) == (spec_reg64(s0, REG_R11) >> 12u64) & 0x0007_ffff_ffff_ffffu64,
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 64u64) as u64),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_222 = s0;
    // [222] off=974 (0x3ce) len=3: and    rsi,r12
    lemma_decode_alu_rr64(code, 974, s_222.rip, 0x21u8, AluOp::And, REG_RSI, REG_R12);
    let s_223 = lemma_step_alu_reg_dst(code, code_base, exts[222], s_222, 3usize, AluOp::And, Width::W64, true, REG_RSI, Operand::Reg(REG_R12), spec_reg64(s_222, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_222, s_223, 0);
    // [223] off=977 (0x3d1) len=3: mov    rbx,r9
    lemma_decode_mov_rr64(code, 977, s_223.rip, REG_RBX, REG_R9);
    let s_224 = lemma_step_mov_rr64(code, code_base, exts[223], s_223, 3usize, REG_RBX, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_223, s_224, 1);
    // [224] off=980 (0x3d4) len=4: shr    rbx,0x26
    lemma_decode_shift_ri64(code, 980, s_224.rip, ShiftOp::Shr, 5u8, REG_RBX, 38u8, false);
    let s_225 = lemma_step_shift_imm64(code, code_base, exts[224], s_224, 4usize, ShiftOp::Shr, REG_RBX, 38u8);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_224, s_225, 2);
    // [225] off=984 (0x3d8) len=3: mov    rdi,r10
    lemma_decode_mov_rr64(code, 984, s_225.rip, REG_RDI, REG_R10);
    let s_226 = lemma_step_mov_rr64(code, code_base, exts[225], s_225, 3usize, REG_RDI, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_225, s_226, 3);
    // [226] off=987 (0x3db) len=4: shl    rdi,0x1a
    lemma_decode_shift_ri64(code, 987, s_226.rip, ShiftOp::Shl, 4u8, REG_RDI, 26u8, false);
    let s_227 = lemma_step_shift_imm64(code, code_base, exts[226], s_226, 4usize, ShiftOp::Shl, REG_RDI, 26u8);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_226, s_227, 4);
    // [227] off=991 (0x3df) len=3: or     rbx,rdi
    lemma_decode_alu_rr64(code, 991, s_227.rip, 0x09u8, AluOp::Or, REG_RBX, REG_RDI);
    let s_228 = lemma_step_alu_reg_dst(code, code_base, exts[227], s_227, 3usize, AluOp::Or, Width::W64, true, REG_RBX, Operand::Reg(REG_RDI), spec_reg64(s_227, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_227, s_228, 5);
    // [228] off=994 (0x3e2) len=3: and    rbx,r12
    lemma_decode_alu_rr64(code, 994, s_228.rip, 0x21u8, AluOp::And, REG_RBX, REG_R12);
    let s_229 = lemma_step_alu_reg_dst(code, code_base, exts[228], s_228, 3usize, AluOp::And, Width::W64, true, REG_RBX, Operand::Reg(REG_R12), spec_reg64(s_228, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_228, s_229, 6);
    // [229] off=997 (0x3e5) len=3: mov    rbp,r10
    lemma_decode_mov_rr64(code, 997, s_229.rip, REG_RBP, REG_R10);
    let s_230 = lemma_step_mov_rr64(code, code_base, exts[229], s_229, 3usize, REG_RBP, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_229, s_230, 7);
    // [230] off=1000 (0x3e8) len=4: shr    rbp,0x19
    lemma_decode_shift_ri64(code, 1000, s_230.rip, ShiftOp::Shr, 5u8, REG_RBP, 25u8, false);
    let s_231 = lemma_step_shift_imm64(code, code_base, exts[230], s_230, 4usize, ShiftOp::Shr, REG_RBP, 25u8);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_230, s_231, 8);
    // [231] off=1004 (0x3ec) len=3: mov    rdi,r11
    lemma_decode_mov_rr64(code, 1004, s_231.rip, REG_RDI, REG_R11);
    let s_232 = lemma_step_mov_rr64(code, code_base, exts[231], s_231, 3usize, REG_RDI, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_231, s_232, 9);
    // [232] off=1007 (0x3ef) len=4: shl    rdi,0x27
    lemma_decode_shift_ri64(code, 1007, s_232.rip, ShiftOp::Shl, 4u8, REG_RDI, 39u8, false);
    let s_233 = lemma_step_shift_imm64(code, code_base, exts[232], s_232, 4usize, ShiftOp::Shl, REG_RDI, 39u8);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_232, s_233, 10);
    // [233] off=1011 (0x3f3) len=3: or     rbp,rdi
    lemma_decode_alu_rr64(code, 1011, s_233.rip, 0x09u8, AluOp::Or, REG_RBP, REG_RDI);
    let s_234 = lemma_step_alu_reg_dst(code, code_base, exts[233], s_233, 3usize, AluOp::Or, Width::W64, true, REG_RBP, Operand::Reg(REG_RDI), spec_reg64(s_233, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_233, s_234, 11);
    // [234] off=1014 (0x3f6) len=3: and    rbp,r12
    lemma_decode_alu_rr64(code, 1014, s_234.rip, 0x21u8, AluOp::And, REG_RBP, REG_R12);
    let s_235 = lemma_step_alu_reg_dst(code, code_base, exts[234], s_234, 3usize, AluOp::And, Width::W64, true, REG_RBP, Operand::Reg(REG_R12), spec_reg64(s_234, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_234, s_235, 12);
    // [235] off=1017 (0x3f9) len=4: shr    r11,0xc
    lemma_decode_shift_ri64(code, 1017, s_235.rip, ShiftOp::Shr, 5u8, REG_R11, 12u8, false);
    let s_236 = lemma_step_shift_imm64(code, code_base, exts[235], s_235, 4usize, ShiftOp::Shr, REG_R11, 12u8);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_235, s_236, 13);
    // [236] off=1021 (0x3fd) len=3: and    r11,r12
    lemma_decode_alu_rr64(code, 1021, s_236.rip, 0x21u8, AluOp::And, REG_R11, REG_R12);
    let s_237 = lemma_step_alu_reg_dst(code, code_base, exts[236], s_236, 3usize, AluOp::And, Width::W64, true, REG_R11, Operand::Reg(REG_R12), spec_reg64(s_236, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_236, s_237, 14);
    lemma_mem_range_readable_subrange(s_237, sb, 72, (sb + 64u64) as u64, 8);
    // [237] off=1024 (0x400) len=5: mov    rdx,QWORD PTR [rsp+0x40]
    lemma_decode_mov_rm64_rsp_disp(code, 1024, s_237.rip, REG_RDX, 64i8, true);
    let s_238 = lemma_step_mov_rm64(code, code_base, exts[237], s_237, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 64i64, rip_rel: false }, spec_reg64(s_237, REG_RSP).wrapping_add((64i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 222, s0, s_237, s_238, 15);
    s_238
}

proof fn lemma_mul_phase6a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, out_ptr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1029u64),
        spec_reg64(s0, REG_RDX) == out_ptr,
        spec_mem_range_writable(s0, out_ptr, 40),
    ensures
        spec_exec_n_from(code, code_base, exts, 238, s0, 5) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1048u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_read_u64_array_5(s.mem, out_ptr) == [
            spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RSI), spec_reg64(s0, REG_RBX),
            spec_reg64(s0, REG_RBP), spec_reg64(s0, REG_R11),
        ],
        spec_mem_eq_outside(s0.mem, s.mem, out_ptr, 40),
{
    let s_238 = s0;
    lemma_mem_range_writable_subrange(s_238, out_ptr, 40, (out_ptr + 0u64) as u64, 8);
    // [238] off=1029 (0x405) len=3: mov    QWORD PTR [rdx],r14
    lemma_decode_mov_mr64_base_disp(code, 1029, s_238.rip, REG_RDX, 0i8, REG_R14, false);
    let s_239 = lemma_step_mov_mr64(code, code_base, exts[238], s_238, 3usize, MemAddr { base: Some(REG_RDX), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_238, REG_RDX).wrapping_add((0i64) as u64), REG_R14);
    lemma_exec_snoc(code, code_base, exts, 238, s0, s_238, s_239, 0);
    lemma_mem_eq_outside_write_u64(s_238.mem, (out_ptr + 0u64) as u64, spec_reg64(s_238, REG_R14), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_238.mem, s_239.mem, out_ptr, 40);
    lemma_mem_range_writable_subrange(s_239, out_ptr, 40, (out_ptr + 8u64) as u64, 8);
    // [239] off=1032 (0x408) len=4: mov    QWORD PTR [rdx+0x8],rsi
    lemma_decode_mov_mr64_base_disp(code, 1032, s_239.rip, REG_RDX, 8i8, REG_RSI, true);
    let s_240 = lemma_step_mov_mr64(code, code_base, exts[239], s_239, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_239, REG_RDX).wrapping_add((8i64) as u64), REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 238, s0, s_239, s_240, 1);
    lemma_mem_eq_outside_write_u64(s_239.mem, (out_ptr + 8u64) as u64, spec_reg64(s_239, REG_RSI), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_239.mem, s_240.mem, out_ptr, 40);
    lemma_mem_range_writable_subrange(s_240, out_ptr, 40, (out_ptr + 16u64) as u64, 8);
    // [240] off=1036 (0x40c) len=4: mov    QWORD PTR [rdx+0x10],rbx
    lemma_decode_mov_mr64_base_disp(code, 1036, s_240.rip, REG_RDX, 16i8, REG_RBX, true);
    let s_241 = lemma_step_mov_mr64(code, code_base, exts[240], s_240, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_240, REG_RDX).wrapping_add((16i64) as u64), REG_RBX);
    lemma_exec_snoc(code, code_base, exts, 238, s0, s_240, s_241, 2);
    lemma_mem_eq_outside_write_u64(s_240.mem, (out_ptr + 16u64) as u64, spec_reg64(s_240, REG_RBX), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_240.mem, s_241.mem, out_ptr, 40);
    lemma_mem_range_writable_subrange(s_241, out_ptr, 40, (out_ptr + 24u64) as u64, 8);
    // [241] off=1040 (0x410) len=4: mov    QWORD PTR [rdx+0x18],rbp
    lemma_decode_mov_mr64_base_disp(code, 1040, s_241.rip, REG_RDX, 24i8, REG_RBP, true);
    let s_242 = lemma_step_mov_mr64(code, code_base, exts[241], s_241, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_241, REG_RDX).wrapping_add((24i64) as u64), REG_RBP);
    lemma_exec_snoc(code, code_base, exts, 238, s0, s_241, s_242, 3);
    lemma_mem_eq_outside_write_u64(s_241.mem, (out_ptr + 24u64) as u64, spec_reg64(s_241, REG_RBP), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_241.mem, s_242.mem, out_ptr, 40);
    lemma_mem_range_writable_subrange(s_242, out_ptr, 40, (out_ptr + 32u64) as u64, 8);
    // [242] off=1044 (0x414) len=4: mov    QWORD PTR [rdx+0x20],r11
    lemma_decode_mov_mr64_base_disp(code, 1044, s_242.rip, REG_RDX, 32i8, REG_R11, true);
    let s_243 = lemma_step_mov_mr64(code, code_base, exts[242], s_242, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_242, REG_RDX).wrapping_add((32i64) as u64), REG_R11);
    lemma_exec_snoc(code, code_base, exts, 238, s0, s_242, s_243, 4);
    lemma_mem_eq_outside_write_u64(s_242.mem, (out_ptr + 32u64) as u64, spec_reg64(s_242, REG_R11), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_242.mem, s_243.mem, out_ptr, 40);
    lemma_read_write_mem64_same(s_238.mem, out_ptr, spec_reg64(s0, REG_R14));
    lemma_read_write_mem64_disjoint(s_239.mem, (out_ptr + 8u64) as u64, out_ptr, spec_reg64(s0, REG_RSI));
    lemma_read_write_mem64_disjoint(s_240.mem, (out_ptr + 16u64) as u64, out_ptr, spec_reg64(s0, REG_RBX));
    lemma_read_write_mem64_disjoint(s_241.mem, (out_ptr + 24u64) as u64, out_ptr, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_242.mem, (out_ptr + 32u64) as u64, out_ptr, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_239.mem, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_RSI));
    lemma_read_write_mem64_disjoint(s_240.mem, (out_ptr + 16u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_RBX));
    lemma_read_write_mem64_disjoint(s_241.mem, (out_ptr + 24u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_242.mem, (out_ptr + 32u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_240.mem, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_RBX));
    lemma_read_write_mem64_disjoint(s_241.mem, (out_ptr + 24u64) as u64, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_242.mem, (out_ptr + 32u64) as u64, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_241.mem, (out_ptr + 24u64) as u64, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_242.mem, (out_ptr + 32u64) as u64, (out_ptr + 24u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_242.mem, (out_ptr + 32u64) as u64, spec_reg64(s0, REG_R11));
    s_243
}

#[verifier::rlimit(80)]
#[verifier::spinoff_prover]
proof fn lemma_mul_phase6b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1048u64),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RSP), 72),
    ensures
        spec_exec_n_from(code, code_base, exts, 243, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(1094u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_mem_zeroed(s.mem, spec_reg64(s0, REG_RSP), 72),
        spec_mem_eq_outside(s0.mem, s.mem, spec_reg64(s0, REG_RSP), 72),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_243 = s0;
    // [243] off=1048 (0x418) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 1048, s_243.rip, REG_RAX, REG_RAX);
    let s_244 = lemma_step_alu_reg_dst(code, code_base, exts[243], s_243, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_243.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_243, s_244, 0);
    lemma_mem_range_writable_subrange(s_244, sb, 72, (sb + 0u64) as u64, 8);
    // [244] off=1050 (0x41a) len=4: mov    QWORD PTR [rsp],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1050, s_244.rip, 0i8, REG_RAX, false);
    let s_245 = lemma_step_mov_mr64(code, code_base, exts[244], s_244, 4usize, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_244, REG_RSP).wrapping_add((0i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_244, s_245, 1);
    lemma_mem_eq_outside_write_u64(s_244.mem, (sb + 0u64) as u64, spec_reg64(s_244, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_244.mem, s_245.mem, sb, 72);
    lemma_mem_range_writable_subrange(s_245, sb, 72, (sb + 8u64) as u64, 8);
    // [245] off=1054 (0x41e) len=5: mov    QWORD PTR [rsp+0x8],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1054, s_245.rip, 8i8, REG_RAX, true);
    let s_246 = lemma_step_mov_mr64(code, code_base, exts[245], s_245, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_245, REG_RSP).wrapping_add((8i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_245, s_246, 2);
    lemma_mem_eq_outside_write_u64(s_245.mem, (sb + 8u64) as u64, spec_reg64(s_245, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_245.mem, s_246.mem, sb, 72);
    lemma_mem_range_writable_subrange(s_246, sb, 72, (sb + 16u64) as u64, 8);
    // [246] off=1059 (0x423) len=5: mov    QWORD PTR [rsp+0x10],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1059, s_246.rip, 16i8, REG_RAX, true);
    let s_247 = lemma_step_mov_mr64(code, code_base, exts[246], s_246, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_246, REG_RSP).wrapping_add((16i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_246, s_247, 3);
    lemma_mem_eq_outside_write_u64(s_246.mem, (sb + 16u64) as u64, spec_reg64(s_246, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_246.mem, s_247.mem, sb, 72);
    lemma_mem_range_writable_subrange(s_247, sb, 72, (sb + 24u64) as u64, 8);
    // [247] off=1064 (0x428) len=5: mov    QWORD PTR [rsp+0x18],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1064, s_247.rip, 24i8, REG_RAX, true);
    let s_248 = lemma_step_mov_mr64(code, code_base, exts[247], s_247, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_247, REG_RSP).wrapping_add((24i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_247, s_248, 4);
    lemma_mem_eq_outside_write_u64(s_247.mem, (sb + 24u64) as u64, spec_reg64(s_247, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_247.mem, s_248.mem, sb, 72);
    lemma_mem_range_writable_subrange(s_248, sb, 72, (sb + 32u64) as u64, 8);
    // [248] off=1069 (0x42d) len=5: mov    QWORD PTR [rsp+0x20],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1069, s_248.rip, 32i8, REG_RAX, true);
    let s_249 = lemma_step_mov_mr64(code, code_base, exts[248], s_248, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_248, REG_RSP).wrapping_add((32i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_248, s_249, 5);
    lemma_mem_eq_outside_write_u64(s_248.mem, (sb + 32u64) as u64, spec_reg64(s_248, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_248.mem, s_249.mem, sb, 72);
    lemma_mem_range_writable_subrange(s_249, sb, 72, (sb + 40u64) as u64, 8);
    // [249] off=1074 (0x432) len=5: mov    QWORD PTR [rsp+0x28],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1074, s_249.rip, 40i8, REG_RAX, true);
    let s_250 = lemma_step_mov_mr64(code, code_base, exts[249], s_249, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }, spec_reg64(s_249, REG_RSP).wrapping_add((40i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_249, s_250, 6);
    lemma_mem_eq_outside_write_u64(s_249.mem, (sb + 40u64) as u64, spec_reg64(s_249, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_249.mem, s_250.mem, sb, 72);
    lemma_mem_range_writable_subrange(s_250, sb, 72, (sb + 48u64) as u64, 8);
    // [250] off=1079 (0x437) len=5: mov    QWORD PTR [rsp+0x30],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1079, s_250.rip, 48i8, REG_RAX, true);
    let s_251 = lemma_step_mov_mr64(code, code_base, exts[250], s_250, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 48i64, rip_rel: false }, spec_reg64(s_250, REG_RSP).wrapping_add((48i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_250, s_251, 7);
    lemma_mem_eq_outside_write_u64(s_250.mem, (sb + 48u64) as u64, spec_reg64(s_250, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_250.mem, s_251.mem, sb, 72);
    lemma_mem_range_writable_subrange(s_251, sb, 72, (sb + 56u64) as u64, 8);
    // [251] off=1084 (0x43c) len=5: mov    QWORD PTR [rsp+0x38],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1084, s_251.rip, 56i8, REG_RAX, true);
    let s_252 = lemma_step_mov_mr64(code, code_base, exts[251], s_251, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 56i64, rip_rel: false }, spec_reg64(s_251, REG_RSP).wrapping_add((56i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_251, s_252, 8);
    lemma_mem_eq_outside_write_u64(s_251.mem, (sb + 56u64) as u64, spec_reg64(s_251, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_251.mem, s_252.mem, sb, 72);
    lemma_mem_range_writable_subrange(s_252, sb, 72, (sb + 64u64) as u64, 8);
    // [252] off=1089 (0x441) len=5: mov    QWORD PTR [rsp+0x40],rax
    lemma_decode_mov_mr64_rsp_disp(code, 1089, s_252.rip, 64i8, REG_RAX, true);
    let s_253 = lemma_step_mov_mr64(code, code_base, exts[252], s_252, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 64i64, rip_rel: false }, spec_reg64(s_252, REG_RSP).wrapping_add((64i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 243, s0, s_252, s_253, 9);
    lemma_mem_eq_outside_write_u64(s_252.mem, (sb + 64u64) as u64, spec_reg64(s_252, REG_RAX), sb, 72);
    lemma_mem_eq_outside_trans(s0.mem, s_252.mem, s_253.mem, sb, 72);
    assert(spec_mem_zeroed(s_253.mem, sb, 72)) by {
        assert forall|k: nat| k < 72 implies #[trigger] s_253.mem[((sb as nat) + k) as u64] == 0u8 by {
            lemma_extract_byte_zero((k % 8) as int);
        };
    };
    s_253
}

proof fn lemma_mul_phase6c(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(1094u64),
        (spec_reg64(s0, REG_RSP) as nat) + 144 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 72u64) as u64, 72),
    ensures
        spec_exec_n_from(code, code_base, exts, 253, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_add(144u64),
        s.rip == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 136u64) as u64),
        spec_reg64(s, REG_R15) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 72u64) as u64),
        spec_reg64(s, REG_R14) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 80u64) as u64),
        spec_reg64(s, REG_R13) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 88u64) as u64),
        spec_reg64(s, REG_R12) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 96u64) as u64),
        spec_reg64(s, REG_RSI) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 104u64) as u64),
        spec_reg64(s, REG_RDI) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 112u64) as u64),
        spec_reg64(s, REG_RBP) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 120u64) as u64),
        spec_reg64(s, REG_RBX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 128u64) as u64),
{
    let sb = spec_reg64(s0, REG_RSP);
    let saved_base = (sb + 72u64) as u64;
    let s_253 = s0;
    lemma_decode_addsub_r64_imm8(code, 1094, s_253.rip, 0u8, AluOp::Add, REG_RSP, 0x48u8);
    let s_254 = lemma_step_alu_reg_dst(code, code_base, exts[253], s_253, 4usize, AluOp::Add, Width::W64, true, REG_RSP, Operand::Imm(0x48u64), 0x48u64, None);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_253, s_254, 0);
    assert(!s_254.flags.cf);
    assert(spec_reg64(s_254, REG_RSP) == saved_base);
    lemma_mem_range_readable_subrange(s_254, saved_base, 72, spec_reg64(s_254, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1098, s_254.rip, REG_R15);
    let s_255 = lemma_step_pop_reg(code, code_base, exts[254], s_254, 2usize, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_254, s_255, 1);
    lemma_mem_range_readable_subrange(s_255, saved_base, 72, spec_reg64(s_255, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1100, s_255.rip, REG_R14);
    let s_256 = lemma_step_pop_reg(code, code_base, exts[255], s_255, 2usize, REG_R14);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_255, s_256, 2);
    lemma_mem_range_readable_subrange(s_256, saved_base, 72, spec_reg64(s_256, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1102, s_256.rip, REG_R13);
    let s_257 = lemma_step_pop_reg(code, code_base, exts[256], s_256, 2usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_256, s_257, 3);
    lemma_mem_range_readable_subrange(s_257, saved_base, 72, spec_reg64(s_257, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1104, s_257.rip, REG_R12);
    let s_258 = lemma_step_pop_reg(code, code_base, exts[257], s_257, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_257, s_258, 4);
    lemma_mem_range_readable_subrange(s_258, saved_base, 72, spec_reg64(s_258, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1106, s_258.rip, REG_RSI);
    let s_259 = lemma_step_pop_reg(code, code_base, exts[258], s_258, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_258, s_259, 5);
    lemma_mem_range_readable_subrange(s_259, saved_base, 72, spec_reg64(s_259, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1107, s_259.rip, REG_RDI);
    let s_260 = lemma_step_pop_reg(code, code_base, exts[259], s_259, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_259, s_260, 6);
    lemma_mem_range_readable_subrange(s_260, saved_base, 72, spec_reg64(s_260, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1108, s_260.rip, REG_RBP);
    let s_261 = lemma_step_pop_reg(code, code_base, exts[260], s_260, 1usize, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_260, s_261, 7);
    lemma_mem_range_readable_subrange(s_261, saved_base, 72, spec_reg64(s_261, REG_RSP), 8);
    lemma_decode_pop_r64(code, 1109, s_261.rip, REG_RBX);
    let s_262 = lemma_step_pop_reg(code, code_base, exts[261], s_261, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_261, s_262, 8);
    lemma_mem_range_readable_subrange(s_262, saved_base, 72, spec_reg64(s_262, REG_RSP), 8);
    lemma_decode_ret(code, 1110, s_262.rip);
    let s_263 = lemma_step_ret(code, code_base, exts[262], s_262, 1usize);
    lemma_exec_snoc(code, code_base, exts, 253, s0, s_262, s_263, 9);
    s_263
}

#[verifier::rlimit(40)]
proof fn lemma_mul_stage_pack(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, ret_addr: u64,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        spec_win64_entry(s0, code_base, ret_addr, 136),
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 40),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 40, (spec_reg64(s0, REG_RSP) - 136u64) as u64, 136),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 40, (spec_reg64(s0, REG_RSP) - 136u64) as u64, 136),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX)), FE_LIMB_MAX),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX)), FE_LIMB_MAX),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 104) == Some(s2),
        s2.regs.len() == 128,
        s2.ymm == s0.ymm,
        s2.rip == code_base.wrapping_add(374u64),
        spec_perms_eq(s0, s2),
        spec_reg64(s2, REG_RSP) == (spec_reg64(s0, REG_RSP) - 136u64) as u64,
        spec_mem_eq_outside(s0.mem, s2.mem, (spec_reg64(s0, REG_RSP) - 136u64) as u64, 136),
        ({
            let rsp0 = spec_reg64(s0, REG_RSP);
            let sb = (rsp0 - 136u64) as u64;
            spec_read_u64_mem(s2.mem, (sb + 64u64) as u64) == spec_reg64(s0, REG_R8)
                && spec_read_u64_mem(s2.mem, (sb + 72u64) as u64) == spec_reg64(s0, REG_R15)
                && spec_read_u64_mem(s2.mem, (sb + 80u64) as u64) == spec_reg64(s0, REG_R14)
                && spec_read_u64_mem(s2.mem, (sb + 88u64) as u64) == spec_reg64(s0, REG_R13)
                && spec_read_u64_mem(s2.mem, (sb + 96u64) as u64) == spec_reg64(s0, REG_R12)
                && spec_read_u64_mem(s2.mem, (sb + 104u64) as u64) == spec_reg64(s0, REG_RSI)
                && spec_read_u64_mem(s2.mem, (sb + 112u64) as u64) == spec_reg64(s0, REG_RDI)
                && spec_read_u64_mem(s2.mem, (sb + 120u64) as u64) == spec_reg64(s0, REG_RBP)
                && spec_read_u64_mem(s2.mem, (sb + 128u64) as u64) == spec_reg64(s0, REG_RBX)
                && spec_read_u64_mem(s2.mem, (sb + 136u64) as u64) == ret_addr
                && (val4(
                    spec_read_u64_mem(s2.mem, sb),
                    spec_read_u64_mem(s2.mem, (sb + 8u64) as u64),
                    spec_read_u64_mem(s2.mem, (sb + 16u64) as u64),
                    spec_read_u64_mem(s2.mem, (sb + 24u64) as u64),
                ) as int) % prime_25519()
                    == spec_fe_val(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX))) % prime_25519()
                && (val4(
                    spec_read_u64_mem(s2.mem, (sb + 32u64) as u64),
                    spec_read_u64_mem(s2.mem, (sb + 40u64) as u64),
                    spec_read_u64_mem(s2.mem, (sb + 48u64) as u64),
                    spec_read_u64_mem(s2.mem, (sb + 56u64) as u64),
                ) as int) % prime_25519()
                    == spec_fe_val(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX))) % prime_25519()
        }),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 136u64) as u64;
    let a_ptr = spec_reg64(s0, REG_RCX);
    let b_ptr = spec_reg64(s0, REG_RDX);
    let a = spec_read_u64_array_5(s0.mem, a_ptr);
    let b = spec_read_u64_array_5(s0.mem, b_ptr);

    lemma_mem_range_writable_subrange(s0, sb, 136, (rsp0 - 32u64) as u64, 32);
    let s0a = lemma_mul_phase0a(code, code_base, exts, s0);
    lemma_mem_range_writable_subrange(s0a, sb, 136, (rsp0 - 64u64) as u64, 32);
    let s0b = lemma_mul_phase0b(code, code_base, exts, s0a);
    lemma_exec_seq(code, code_base, exts, 0, s0, s0a, s0b, 4, 4);
    lemma_mem_range_writable_subrange(s0b, sb, 136, sb, 72);
    let s1 = lemma_mul_phase0c(code, code_base, exts, s0b);
    lemma_exec_seq(code, code_base, exts, 0, s0, s0b, s1, 8, 4);
    lemma_mem_eq_outside_mono(s0.mem, s0a.mem, (rsp0 - 32u64) as u64, 32, sb, 136);
    lemma_mem_eq_outside_mono(s0a.mem, s0b.mem, (rsp0 - 64u64) as u64, 32, sb, 136);
    lemma_mem_eq_outside_mono(s0b.mem, s1.mem, sb, 72, sb, 136);
    lemma_mem_eq_outside_trans(s0.mem, s0a.mem, s0b.mem, sb, 136);
    lemma_mem_eq_outside_trans(s0.mem, s0b.mem, s1.mem, sb, 136);

    assert(spec_read_u64_array_5(s1.mem, a_ptr) == a);
    lemma_mem_range_writable_subrange(s1, sb, 136, sb, 32);
    let s1a = lemma_mul_pack_a(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1, s1a, 12, 46);
    lemma_mem_eq_outside_mono(s1.mem, s1a.mem, sb, 32, sb, 136);
    lemma_mem_eq_outside_trans(s0.mem, s1.mem, s1a.mem, sb, 136);

    assert(spec_read_u64_array_5(s1a.mem, b_ptr) == b);
    lemma_mem_range_writable_subrange(s1a, sb, 136, (sb + 32u64) as u64, 32);
    let s2 = lemma_mul_pack_b(code, code_base, exts, s1a);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1a, s2, 58, 46);
    lemma_mem_eq_outside_mono(s1a.mem, s2.mem, (sb + 32u64) as u64, 32, sb, 136);
    lemma_mem_eq_outside_trans(s0.mem, s1a.mem, s2.mem, sb, 136);
    s2
}

proof fn lemma_mul_stage_compute(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s2: SpecConcreteState,
) -> (s5: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s2.regs.len() == 128,
        s2.rip == code_base.wrapping_add(374u64),
        (spec_reg64(s2, REG_RSP) as nat) + 64 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s2, spec_reg64(s2, REG_RSP), 64),
    ensures
        spec_exec_n_from(code, code_base, exts, 104, s2, 101) == Some(s5),
        s5.regs.len() == 128,
        s5.ymm == s2.ymm,
        s5.rip == code_base.wrapping_add(912u64),
        s5.mem == s2.mem,
        spec_perms_eq(s2, s5),
        spec_reg64(s5, REG_RSP) == spec_reg64(s2, REG_RSP),
        ({
            let sb = spec_reg64(s2, REG_RSP);
            let av = val4(
                spec_read_u64_mem(s2.mem, sb), spec_read_u64_mem(s2.mem, (sb + 8u64) as u64),
                spec_read_u64_mem(s2.mem, (sb + 16u64) as u64), spec_read_u64_mem(s2.mem, (sb + 24u64) as u64),
            ) as int;
            let bv = val4(
                spec_read_u64_mem(s2.mem, (sb + 32u64) as u64), spec_read_u64_mem(s2.mem, (sb + 40u64) as u64),
                spec_read_u64_mem(s2.mem, (sb + 48u64) as u64), spec_read_u64_mem(s2.mem, (sb + 56u64) as u64),
            ) as int;
            (val4(spec_reg64(s5, REG_R8), spec_reg64(s5, REG_R9), spec_reg64(s5, REG_R10), spec_reg64(s5, REG_R11)) as int) % prime_25519()
                == (av * bv) % prime_25519()
        }),
{
    let sb = spec_reg64(s2, REG_RSP);
    let a0 = spec_read_u64_mem(s2.mem, sb);
    let a1 = spec_read_u64_mem(s2.mem, (sb + 8u64) as u64);
    let a2 = spec_read_u64_mem(s2.mem, (sb + 16u64) as u64);
    let bv = val4(
        spec_read_u64_mem(s2.mem, (sb + 32u64) as u64), spec_read_u64_mem(s2.mem, (sb + 40u64) as u64),
        spec_read_u64_mem(s2.mem, (sb + 48u64) as u64), spec_read_u64_mem(s2.mem, (sb + 56u64) as u64),
    );
    let sr0a = lemma_mul_row0_a(code, code_base, exts, s2);
    let sr0 = lemma_mul_row0_b(code, code_base, exts, sr0a);
    lemma_exec_seq(code, code_base, exts, 104, s2, sr0a, sr0, 11, 9);
    let sr1 = lemma_mul_row1(code, code_base, exts, sr0);
    lemma_exec_seq(code, code_base, exts, 104, s2, sr0, sr1, 20, 17);
    let sr2 = lemma_mul_row2(code, code_base, exts, sr1);
    lemma_exec_seq(code, code_base, exts, 104, s2, sr1, sr2, 37, 17);
    lemma_pow_rels();
    lemma_mul4_stitch_012(
        a0, a1, a2, bv,
        spec_reg64(sr0, REG_R8), spec_reg64(sr0, REG_R9), spec_reg64(sr0, REG_R10), spec_reg64(sr0, REG_R11), spec_reg64(sr0, REG_R12),
        spec_reg64(sr1, REG_R9), spec_reg64(sr1, REG_R10), spec_reg64(sr1, REG_R11), spec_reg64(sr1, REG_R12), spec_reg64(sr1, REG_R13),
        spec_reg64(sr2, REG_R10), spec_reg64(sr2, REG_R11), spec_reg64(sr2, REG_R12), spec_reg64(sr2, REG_R13), spec_reg64(sr2, REG_R14),
    );
    let s4 = lemma_mul_row3(code, code_base, exts, sr2);
    lemma_exec_seq(code, code_base, exts, 104, s2, sr2, s4, 54, 15);
    let s4p = lemma_mul_phase4a1(code, code_base, exts, s4);
    lemma_exec_seq(code, code_base, exts, 104, s2, s4, s4p, 69, 8);
    let s4a = lemma_mul_phase4a2(code, code_base, exts, s4p);
    lemma_exec_seq(code, code_base, exts, 104, s2, s4p, s4a, 77, 7);
    lemma_mul38_combine(
        spec_reg64(s4, REG_R8), spec_reg64(s4, REG_R9), spec_reg64(s4, REG_R10), spec_reg64(s4, REG_R11),
        spec_reg64(s4, REG_R12), spec_reg64(s4, REG_R13), spec_reg64(s4, REG_R14), spec_reg64(s4, REG_R15),
        spec_reg64(s4a, REG_R8), spec_reg64(s4a, REG_R9), spec_reg64(s4a, REG_R10), spec_reg64(s4a, REG_R11),
        spec_reg64(s4p, REG_R10), spec_reg64(s4a, REG_RCX),
        b2n(s4p.flags.cf), b2n(s4p.flags.of), b2n(s4a.flags.cf),
    );
    let s4b = lemma_mul_phase4b(code, code_base, exts, s4a);
    lemma_exec_seq(code, code_base, exts, 104, s2, s4a, s4b, 84, 10);
    let s5 = lemma_mul_phase4c(code, code_base, exts, s4b);
    lemma_exec_seq(code, code_base, exts, 104, s2, s4b, s5, 94, 7);
    lemma_reduce38_math(
        val4(spec_reg64(s4, REG_R8), spec_reg64(s4, REG_R9), spec_reg64(s4, REG_R10), spec_reg64(s4, REG_R11)),
        val4(spec_reg64(s4, REG_R12), spec_reg64(s4, REG_R13), spec_reg64(s4, REG_R14), spec_reg64(s4, REG_R15)),
        spec_reg64(s4a, REG_R8), spec_reg64(s4a, REG_R9), spec_reg64(s4a, REG_R10), spec_reg64(s4a, REG_R11), spec_reg64(s4a, REG_RCX),
        spec_reg64(s4b, REG_R8), spec_reg64(s4b, REG_R9), spec_reg64(s4b, REG_R10), spec_reg64(s4b, REG_R11), s4b.flags.cf,
        spec_reg64(s5, REG_R8), spec_reg64(s5, REG_R9), spec_reg64(s5, REG_R10), spec_reg64(s5, REG_R11), s5.flags.cf,
    );
    s5
}

proof fn lemma_mul_stage_store_ret(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s5: SpecConcreteState, out_ptr: u64,
) -> (s7: SpecConcreteState)
    requires
        code == UWS_X25519_FE_MUL_BMI2_ADX_BYTES@,
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        s5.regs.len() == 128,
        s5.rip == code_base.wrapping_add(912u64),
        (spec_reg64(s5, REG_RSP) as nat) + 144 <= u64::MAX as nat + 1,
        spec_mem_range_rw(s5, spec_reg64(s5, REG_RSP), 72),
        spec_mem_range_readable(s5, (spec_reg64(s5, REG_RSP) + 72u64) as u64, 72),
        spec_mem_range_writable(s5, out_ptr, 40),
        spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 64u64) as u64) == out_ptr,
        spec_ranges_disjoint(out_ptr, 40, spec_reg64(s5, REG_RSP), 144),
    ensures
        spec_exec_n_from(code, code_base, exts, 205, s5, 58) == Some(s7),
        s7.regs.len() == 128,
        s7.ymm == s5.ymm,
        spec_perms_eq(s5, s7),
        spec_reg64(s7, REG_RSP) == spec_reg64(s5, REG_RSP).wrapping_add(144u64),
        s7.rip == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 136u64) as u64),
        spec_reg64(s7, REG_R15) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 72u64) as u64),
        spec_reg64(s7, REG_R14) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 80u64) as u64),
        spec_reg64(s7, REG_R13) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 88u64) as u64),
        spec_reg64(s7, REG_R12) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 96u64) as u64),
        spec_reg64(s7, REG_RSI) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 104u64) as u64),
        spec_reg64(s7, REG_RDI) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 112u64) as u64),
        spec_reg64(s7, REG_RBP) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 120u64) as u64),
        spec_reg64(s7, REG_RBX) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 128u64) as u64),
        spec_mem_zeroed(s7.mem, spec_reg64(s5, REG_RSP), 72),
        ({
            let out = spec_read_u64_array_5(s7.mem, out_ptr);
            fe_bounded(&out, FE_RED_MAX)
                && spec_fe_val(&out) % prime_25519()
                    == (val4(spec_reg64(s5, REG_R8), spec_reg64(s5, REG_R9), spec_reg64(s5, REG_R10), spec_reg64(s5, REG_R11)) as int) % prime_25519()
        }),
        forall|addr: u64|
            !((out_ptr as nat) <= (addr as nat) && (addr as nat) < (out_ptr as nat) + 40)
            && !((spec_reg64(s5, REG_RSP) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s5, REG_RSP) as nat) + 72)
                ==> s7.mem[addr] == s5.mem[addr],
{
    let sb = spec_reg64(s5, REG_RSP);
    let s6a = lemma_mul_phase5a(code, code_base, exts, s5);
    lemma_mem_range_readable_subrange(s6a, sb, 72, sb, 72);
    let s6 = lemma_mul_phase5b(code, code_base, exts, s6a);
    lemma_exec_seq(code, code_base, exts, 205, s5, s6a, s6, 17, 16);
    lemma_unpack_4x64_to_5x51_math(
        spec_reg64(s5, REG_R8), spec_reg64(s5, REG_R9), spec_reg64(s5, REG_R10), spec_reg64(s5, REG_R11),
    );
    lemma_mem_range_writable_subrange(s6, out_ptr, 40, out_ptr, 40);
    let s6x = lemma_mul_phase6a(code, code_base, exts, s6, out_ptr);
    lemma_exec_seq(code, code_base, exts, 205, s5, s6, s6x, 33, 5);
    lemma_mem_range_writable_subrange(s6x, sb, 72, sb, 72);
    let s6y = lemma_mul_phase6b(code, code_base, exts, s6x);
    lemma_exec_seq(code, code_base, exts, 205, s5, s6x, s6y, 38, 10);
    lemma_mem_range_readable_subrange(s6y, (sb + 72u64) as u64, 72, (sb + 72u64) as u64, 72);
    let s7 = lemma_mul_phase6c(code, code_base, exts, s6y);
    lemma_exec_seq(code, code_base, exts, 205, s5, s6y, s7, 48, 10);
    s7
}

/// Full machine-code functional equivalence theorem for `uws_x25519_fe_mul_bmi2_adx`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_uws_x25519_fe_mul_bmi2_adx_equiv(
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        spec_win64_entry(s0, code_base, ret_addr, 136),
        code_base as nat + 1111 <= u64::MAX as nat + 1,
        exts.len() >= 263,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 40),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_R8), 40),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), 40, (spec_reg64(s0, REG_RSP) - 136u64) as u64, 144),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 40, (spec_reg64(s0, REG_RSP) - 136u64) as u64, 136),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 40, (spec_reg64(s0, REG_RSP) - 136u64) as u64, 136),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX)), FE_LIMB_MAX),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX)), FE_LIMB_MAX),
    ensures
        spec_exec_n(UWS_X25519_FE_MUL_BMI2_ADX_BYTES@, code_base, exts, s0, 263) == Some(s_end),
        s_end.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s_end),
        s_end.ymm == s0.ymm,
        spec_perms_eq(s0, s_end),
        spec_mem_zeroed(s_end.mem, (spec_reg64(s0, REG_RSP) - 136u64) as u64, 72),
        ({
            let a = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
            let b = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX));
            let out = spec_read_u64_array_5(s_end.mem, spec_reg64(s0, REG_R8));
            fe_bounded(&out, FE_RED_MAX)
                && spec_fe_val(&out) % prime_25519() == (spec_fe_val(&a) * spec_fe_val(&b)) % prime_25519()
        }),
        forall|addr: u64|
            !((spec_reg64(s0, REG_R8) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_R8) as nat) + 40)
            && !(((spec_reg64(s0, REG_RSP) - 136u64) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat))
                ==> s_end.mem[addr] == s0.mem[addr],
{
    let code = UWS_X25519_FE_MUL_BMI2_ADX_BYTES@;
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 136u64) as u64;
    let out_ptr = spec_reg64(s0, REG_R8);
    let a = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
    let b = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX));

    let s2 = lemma_mul_stage_pack(code, code_base, exts, s0, ret_addr);
    lemma_mem_range_readable_subrange(s2, sb, 136, sb, 64);
    let s5 = lemma_mul_stage_compute(code, code_base, exts, s2);
    lemma_exec_seq(code, code_base, exts, 0, s0, s2, s5, 104, 101);
    lemma_mem_range_readable_subrange(s5, sb, 136, sb, 72);
    lemma_mem_range_writable_subrange(s5, sb, 136, sb, 72);
    lemma_mem_range_readable_subrange(s5, sb, 136, (sb + 72u64) as u64, 64);
    lemma_mem_range_readable_concat(s5, (sb + 72u64) as u64, 64, 8);
    let s7 = lemma_mul_stage_store_ret(code, code_base, exts, s5, out_ptr);
    lemma_exec_seq(code, code_base, exts, 0, s0, s5, s7, 205, 58);

    let p = prime_25519();
    let pa = val4(
        spec_read_u64_mem(s2.mem, sb), spec_read_u64_mem(s2.mem, (sb + 8u64) as u64),
        spec_read_u64_mem(s2.mem, (sb + 16u64) as u64), spec_read_u64_mem(s2.mem, (sb + 24u64) as u64),
    ) as int;
    let pb = val4(
        spec_read_u64_mem(s2.mem, (sb + 32u64) as u64), spec_read_u64_mem(s2.mem, (sb + 40u64) as u64),
        spec_read_u64_mem(s2.mem, (sb + 48u64) as u64), spec_read_u64_mem(s2.mem, (sb + 56u64) as u64),
    ) as int;
    let av = spec_fe_val(&a);
    let bv = spec_fe_val(&b);
    lemma_pow_rels();
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(pa, pb, p);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(av, bv, p);
    assert((pa * pb) % p == (av * bv) % p);
    s7
}

} // verus!
