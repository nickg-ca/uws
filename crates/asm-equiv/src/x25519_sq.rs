//! Verus machine-code functional-equivalence proof for `uws_x25519_fe_sq_bmi2_adx`
//! (`195` instructions, `742` bytes) directly over `uws-x86-ct`.
//!
//! Matches `uws_tls::simd_hs::x25519_fe_sq_bmi2_adx`:
//! - Requires `fe_bounded(&a, FE_LIMB_MAX)` and valid win64 ABI entry / disjoint stack frame.
//! - Quantifies over arbitrary `exts: Seq<ExtStepInput>` (`exts.len() >= 195`).
//! - Proves `fe_bounded(&out, FE_RED_MAX)` and
//!   `spec_fe_val(&out) % prime_25519() == (spec_fe_val(&a) * spec_fe_val(&a)) % prime_25519()`,
//!   explicitly proving `CF` preservation across `mov eax, 0; mov ecx, 38; cmovb rax, rcx`.
//! - Proves win64 callee-saved GPR preservation, zero SIMD register modification,
//!   40-byte secret stack scratch zeroization, exact return target, and memory framing.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::{spec_ranges_disjoint, *};
use crate::kernel_bytes::UWS_X25519_FE_SQ_BMI2_ADX_BYTES;
use crate::x25519_math::{
    lemma_add4_carry_chain, lemma_add7_double_chain, lemma_mul19_shifts, lemma_mul38_carry_chain,
    lemma_mul38_combine, lemma_mul38_shifts, lemma_pack_5x51_math, lemma_pow_rels,
    lemma_reduce38_math, lemma_split_u64, lemma_sq_phase2a_head, lemma_sq_phase2a_tail,
    lemma_sq_phase2b1_step1, lemma_sq_phase2b1_step2, lemma_sq_phase2b2_cf_zero,
    lemma_sq_phase3_combine, lemma_unpack_4x64_to_5x51_math, p64, p128, p192, p256, p320, p384,
    p448, val4, val8,
};
use uws_tls::x25519::{FE_LIMB_MAX, FE_RED_MAX, Fe51, fe_bounded, prime_25519, spec_fe_val};
use uws_x86_ct::isa::model::*;

pub const X25519_SQ_INSTS: usize = 195;

/// Small helper: verify 4 push writes preserve `stack_base` framing and exact slot values.
proof fn lemma_sq_phase0a(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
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

proof fn lemma_sq_phase0b(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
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

proof fn lemma_sq_phase0c(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(12u64),
        spec_reg64(s0, REG_RSP) >= 40u64,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) - 40u64) as u64, 40),
    ensures
        spec_exec_n_from(code, code_base, exts, 8, s0, 3) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(24u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == (spec_reg64(s0, REG_RSP) - 40u64) as u64,
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RCX),
        spec_read_u64_mem(s.mem, (spec_reg64(s, REG_RSP) + 32u64) as u64) == spec_reg64(s0, REG_RDX),
        spec_mem_eq_outside(s0.mem, s.mem, (spec_reg64(s0, REG_RSP) - 40u64) as u64, 40),
{
    let sb = (spec_reg64(s0, REG_RSP) - 40u64) as u64;
    let s_8 = s0;
    lemma_decode_addsub_r64_imm8(code, 12, s_8.rip, 5u8, AluOp::Sub, REG_RSP, 0x28u8);
    let s_9 = lemma_step_alu_reg_dst(code, code_base, exts[8], s_8, 4usize, AluOp::Sub, Width::W64, true, REG_RSP, Operand::Imm(0x28u64), 0x28u64, None);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_8, s_9, 0);
    assert(!s_9.flags.cf);
    assert(spec_reg64(s_9, REG_RSP) == sb);
    lemma_mem_range_writable_subrange(s_9, sb, 40, (sb + 32u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 16, s_9.rip, 32i8, REG_RDX, true);
    let s_10 = lemma_step_mov_mr64(code, code_base, exts[9], s_9, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_9, REG_RSP).wrapping_add(32u64), REG_RDX);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_9, s_10, 1);
    lemma_mem_eq_outside_write_u64(s_9.mem, (sb + 32u64) as u64, spec_reg64(s_9, REG_RDX), sb, 40);
    lemma_read_write_mem64_same(s_9.mem, (sb + 32u64) as u64, spec_reg64(s_9, REG_RDX));
    lemma_decode_mov_rr64(code, 21, s_10.rip, REG_RSI, REG_RCX);
    let s_11 = lemma_step_mov_rr64(code, code_base, exts[10], s_10, 3usize, REG_RSI, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 8, s0, s_10, s_11, 2);
    s_11
}

proof fn lemma_sq_phase1a_load(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(24u64),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, 11, s0, 5) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(43u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[0],
        spec_reg64(s, REG_R9) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[1],
        spec_reg64(s, REG_R10) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[2],
        spec_reg64(s, REG_R11) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[3],
        spec_reg64(s, REG_R12) == spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))[4],
{
    let a_ptr = spec_reg64(s0, REG_RSI);
    let s_11 = s0;
    lemma_mem_range_readable_subrange(s_11, a_ptr, 40, (a_ptr + 0u64) as u64, 8);
    // [11] off=24 (0x018) len=3: mov    r8,QWORD PTR [rsi]
    lemma_decode_mov_rm64_base_disp(code, 24, s_11.rip, REG_R8, REG_RSI, 0i8, false);
    let s_12 = lemma_step_mov_rm64(code, code_base, exts[11], s_11, 3usize, REG_R8, MemAddr { base: Some(REG_RSI), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_11, REG_RSI).wrapping_add((0i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 11, s0, s_11, s_12, 0);
    lemma_mem_range_readable_subrange(s_12, a_ptr, 40, (a_ptr + 8u64) as u64, 8);
    // [12] off=27 (0x01b) len=4: mov    r9,QWORD PTR [rsi+0x8]
    lemma_decode_mov_rm64_base_disp(code, 27, s_12.rip, REG_R9, REG_RSI, 8i8, true);
    let s_13 = lemma_step_mov_rm64(code, code_base, exts[12], s_12, 4usize, REG_R9, MemAddr { base: Some(REG_RSI), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_12, REG_RSI).wrapping_add((8i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 11, s0, s_12, s_13, 1);
    lemma_mem_range_readable_subrange(s_13, a_ptr, 40, (a_ptr + 16u64) as u64, 8);
    // [13] off=31 (0x01f) len=4: mov    r10,QWORD PTR [rsi+0x10]
    lemma_decode_mov_rm64_base_disp(code, 31, s_13.rip, REG_R10, REG_RSI, 16i8, true);
    let s_14 = lemma_step_mov_rm64(code, code_base, exts[13], s_13, 4usize, REG_R10, MemAddr { base: Some(REG_RSI), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_13, REG_RSI).wrapping_add((16i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 11, s0, s_13, s_14, 2);
    lemma_mem_range_readable_subrange(s_14, a_ptr, 40, (a_ptr + 24u64) as u64, 8);
    // [14] off=35 (0x023) len=4: mov    r11,QWORD PTR [rsi+0x18]
    lemma_decode_mov_rm64_base_disp(code, 35, s_14.rip, REG_R11, REG_RSI, 24i8, true);
    let s_15 = lemma_step_mov_rm64(code, code_base, exts[14], s_14, 4usize, REG_R11, MemAddr { base: Some(REG_RSI), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_14, REG_RSI).wrapping_add((24i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 11, s0, s_14, s_15, 3);
    lemma_mem_range_readable_subrange(s_15, a_ptr, 40, (a_ptr + 32u64) as u64, 8);
    // [15] off=39 (0x027) len=4: mov    r12,QWORD PTR [rsi+0x20]
    lemma_decode_mov_rm64_base_disp(code, 39, s_15.rip, REG_R12, REG_RSI, 32i8, true);
    let s_16 = lemma_step_mov_rm64(code, code_base, exts[15], s_15, 4usize, REG_R12, MemAddr { base: Some(REG_RSI), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_15, REG_RSI).wrapping_add((32i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 11, s0, s_15, s_16, 4);
    s_16
}

proof fn lemma_sq_phase1a_pack12(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(43u64),
        spec_reg64(s0, REG_R8) <= 0x0020_0000_0000_0000u64,
        spec_reg64(s0, REG_R9) <= 0x0020_0000_0000_0000u64,
        spec_reg64(s0, REG_R10) <= 0x0020_0000_0000_0000u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 16, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(79u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R10) <= 0x0800_0001u64,
        (spec_reg64(s, REG_R8) as nat)
            + (spec_reg64(s, REG_R9) as nat) * p64()
            + (spec_reg64(s, REG_R10) as nat) * p128()
        == (spec_reg64(s0, REG_R8) as nat)
            + (spec_reg64(s0, REG_R9) as nat) * 0x0008_0000_0000_0000nat
            + (spec_reg64(s0, REG_R10) as nat) * 0x0040_0000_0000_0000_0000_0000_0000nat,
{
    let a0 = spec_reg64(s0, REG_R8);
    let a1 = spec_reg64(s0, REG_R9);
    let a2 = spec_reg64(s0, REG_R10);
    let s_16 = s0;
    // [16] off=43 (0x02b) len=3: mov    rax,r9
    lemma_decode_mov_rr64(code, 43, s_16.rip, REG_RAX, REG_R9);
    let s_17 = lemma_step_mov_rr64(code, code_base, exts[16], s_16, 3usize, REG_RAX, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_16, s_17, 0);
    // [17] off=46 (0x02e) len=4: shl    rax,0x33
    lemma_decode_shift_ri64(code, 46, s_17.rip, ShiftOp::Shl, 4u8, REG_RAX, 51u8, false);
    let s_18 = lemma_step_shift_imm64(code, code_base, exts[17], s_17, 4usize, ShiftOp::Shl, REG_RAX, 51u8);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_17, s_18, 1);
    // [18] off=50 (0x032) len=4: shr    r9,0xd
    lemma_decode_shift_ri64(code, 50, s_18.rip, ShiftOp::Shr, 5u8, REG_R9, 13u8, false);
    let s_19 = lemma_step_shift_imm64(code, code_base, exts[18], s_18, 4usize, ShiftOp::Shr, REG_R9, 13u8);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_18, s_19, 2);
    // [19] off=54 (0x036) len=3: add    r8,rax
    lemma_decode_alu_rr64(code, 54, s_19.rip, 0x01u8, AluOp::Add, REG_R8, REG_RAX);
    let s_20 = lemma_step_alu_reg_dst(code, code_base, exts[19], s_19, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RAX), spec_reg64(s_19, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_19, s_20, 3);
    // [20] off=57 (0x039) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 57, s_20.rip, REG_R9);
    let s_21 = lemma_step_alu_reg_dst(code, code_base, exts[20], s_20, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_20, s_21, 4);
    // [21] off=61 (0x03d) len=3: mov    rax,r10
    lemma_decode_mov_rr64(code, 61, s_21.rip, REG_RAX, REG_R10);
    let s_22 = lemma_step_mov_rr64(code, code_base, exts[21], s_21, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_21, s_22, 5);
    // [22] off=64 (0x040) len=4: shl    rax,0x26
    lemma_decode_shift_ri64(code, 64, s_22.rip, ShiftOp::Shl, 4u8, REG_RAX, 38u8, false);
    let s_23 = lemma_step_shift_imm64(code, code_base, exts[22], s_22, 4usize, ShiftOp::Shl, REG_RAX, 38u8);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_22, s_23, 6);
    // [23] off=68 (0x044) len=4: shr    r10,0x1a
    lemma_decode_shift_ri64(code, 68, s_23.rip, ShiftOp::Shr, 5u8, REG_R10, 26u8, false);
    let s_24 = lemma_step_shift_imm64(code, code_base, exts[23], s_23, 4usize, ShiftOp::Shr, REG_R10, 26u8);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_23, s_24, 7);
    // [24] off=72 (0x048) len=3: add    r9,rax
    lemma_decode_alu_rr64(code, 72, s_24.rip, 0x01u8, AluOp::Add, REG_R9, REG_RAX);
    let s_25 = lemma_step_alu_reg_dst(code, code_base, exts[24], s_24, 3usize, AluOp::Add, Width::W64, true, REG_R9, Operand::Reg(REG_RAX), spec_reg64(s_24, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_24, s_25, 8);
    // [25] off=75 (0x04b) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 75, s_25.rip, REG_R10);
    let s_26 = lemma_step_alu_reg_dst(code, code_base, exts[25], s_25, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 16, s0, s_25, s_26, 9);
    lemma_pow_rels();
    lemma_split_u64(a1, 51u64);
    lemma_split_u64(a2, 38u64);
    assert((a1 >> 13u64) <= 0x0000_0100_0000_0000u64) by (bit_vector)
        requires a1 <= 0x0020_0000_0000_0000u64;
    assert((a2 >> 26u64) <= 0x0800_0000u64) by (bit_vector)
        requires a2 <= 0x0020_0000_0000_0000u64;
    assert(((1u128 << 51u128) as nat) == 0x0008_0000_0000_0000nat) by (compute_only);
    assert(((1u128 << 38u128) as nat) == 0x0000_0040_0000_0000nat) by (compute_only);
    let w0: nat = spec_reg64(s_20, REG_R8) as nat;
    let w1a: nat = spec_reg64(s_21, REG_R9) as nat;
    let c1: nat = b2n(s_21.flags.cf);
    assert(w0 + (w1a + c1 * p64()) * p64() == (a0 as nat) + (a1 as nat) * 0x0008_0000_0000_0000nat)
        by (nonlinear_arith)
        requires
            ((a1 << 51u64) as nat) + ((a1 >> 13u64) as nat) * p64() == (a1 as nat) * 0x0008_0000_0000_0000nat,
            w0 + b2n(s_20.flags.cf) * p64() == (a0 as nat) + ((a1 << 51u64) as nat),
            w1a + c1 * p64() == ((a1 >> 13u64) as nat) + b2n(s_20.flags.cf);
    assert(c1 == 0nat) by (nonlinear_arith)
        requires a0 <= 0x0020_0000_0000_0000u64, a1 <= 0x0020_0000_0000_0000u64,
            w0 + (w1a + c1 * p64()) * p64() == (a0 as nat) + (a1 as nat) * 0x0008_0000_0000_0000nat;
    let w1: nat = spec_reg64(s_25, REG_R9) as nat;
    let w2a: nat = spec_reg64(s_26, REG_R10) as nat;
    let c2: nat = b2n(s_26.flags.cf);
    assert(w1 + (w2a + c2 * p64()) * p64() == w1a + (a2 as nat) * 0x0000_0040_0000_0000nat)
        by (nonlinear_arith)
        requires
            ((a2 << 38u64) as nat) + ((a2 >> 26u64) as nat) * p64() == (a2 as nat) * 0x0000_0040_0000_0000nat,
            w1 + b2n(s_25.flags.cf) * p64() == w1a + ((a2 << 38u64) as nat),
            w2a + c2 * p64() == ((a2 >> 26u64) as nat) + b2n(s_25.flags.cf);
    assert(c2 == 0nat) by (nonlinear_arith)
        requires w1a <= 0x0000_0100_0000_0001nat, a2 <= 0x0020_0000_0000_0000u64,
            w1 + (w2a + c2 * p64()) * p64() == w1a + (a2 as nat) * 0x0000_0040_0000_0000nat;
    assert(w0 + w1 * p64() + w2a * p128()
        == (a0 as nat) + (a1 as nat) * 0x0008_0000_0000_0000nat + (a2 as nat) * 0x0040_0000_0000_0000_0000_0000_0000nat)
        by (nonlinear_arith)
        requires
            p64() == 0x1_0000_0000_0000_0000nat, p128() == p64() * p64(),
            w0 + w1a * p64() == (a0 as nat) + (a1 as nat) * 0x0008_0000_0000_0000nat,
            w1 + w2a * p64() == w1a + (a2 as nat) * 0x0000_0040_0000_0000nat;
    s_26
}

proof fn lemma_sq_phase1a_pack34(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(79u64),
        spec_reg64(s0, REG_R10) <= 0x0800_0001u64,
        spec_reg64(s0, REG_R11) <= 0x0020_0000_0000_0000u64,
        spec_reg64(s0, REG_R12) <= 0x0020_0000_0000_0000u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 26, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(115u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        (spec_reg64(s, REG_R10) as nat)
            + (spec_reg64(s, REG_R11) as nat) * p64()
            + (spec_reg64(s, REG_R12) as nat) * p128()
        == (spec_reg64(s0, REG_R10) as nat)
            + (spec_reg64(s0, REG_R11) as nat) * 0x0200_0000nat
            + (spec_reg64(s0, REG_R12) as nat) * 0x1000_0000_0000_0000_0000nat,
{
    let w2a: nat = spec_reg64(s0, REG_R10) as nat;
    let a3 = spec_reg64(s0, REG_R11);
    let a4 = spec_reg64(s0, REG_R12);
    let s_26 = s0;
    // [26] off=79 (0x04f) len=3: mov    rax,r11
    lemma_decode_mov_rr64(code, 79, s_26.rip, REG_RAX, REG_R11);
    let s_27 = lemma_step_mov_rr64(code, code_base, exts[26], s_26, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_26, s_27, 0);
    // [27] off=82 (0x052) len=4: shl    rax,0x19
    lemma_decode_shift_ri64(code, 82, s_27.rip, ShiftOp::Shl, 4u8, REG_RAX, 25u8, false);
    let s_28 = lemma_step_shift_imm64(code, code_base, exts[27], s_27, 4usize, ShiftOp::Shl, REG_RAX, 25u8);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_27, s_28, 1);
    // [28] off=86 (0x056) len=4: shr    r11,0x27
    lemma_decode_shift_ri64(code, 86, s_28.rip, ShiftOp::Shr, 5u8, REG_R11, 39u8, false);
    let s_29 = lemma_step_shift_imm64(code, code_base, exts[28], s_28, 4usize, ShiftOp::Shr, REG_R11, 39u8);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_28, s_29, 2);
    // [29] off=90 (0x05a) len=3: add    r10,rax
    lemma_decode_alu_rr64(code, 90, s_29.rip, 0x01u8, AluOp::Add, REG_R10, REG_RAX);
    let s_30 = lemma_step_alu_reg_dst(code, code_base, exts[29], s_29, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RAX), spec_reg64(s_29, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_29, s_30, 3);
    // [30] off=93 (0x05d) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 93, s_30.rip, REG_R11);
    let s_31 = lemma_step_alu_reg_dst(code, code_base, exts[30], s_30, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_30, s_31, 4);
    // [31] off=97 (0x061) len=3: mov    rax,r12
    lemma_decode_mov_rr64(code, 97, s_31.rip, REG_RAX, REG_R12);
    let s_32 = lemma_step_mov_rr64(code, code_base, exts[31], s_31, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_31, s_32, 5);
    // [32] off=100 (0x064) len=4: shl    rax,0xc
    lemma_decode_shift_ri64(code, 100, s_32.rip, ShiftOp::Shl, 4u8, REG_RAX, 12u8, false);
    let s_33 = lemma_step_shift_imm64(code, code_base, exts[32], s_32, 4usize, ShiftOp::Shl, REG_RAX, 12u8);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_32, s_33, 6);
    // [33] off=104 (0x068) len=4: shr    r12,0x34
    lemma_decode_shift_ri64(code, 104, s_33.rip, ShiftOp::Shr, 5u8, REG_R12, 52u8, false);
    let s_34 = lemma_step_shift_imm64(code, code_base, exts[33], s_33, 4usize, ShiftOp::Shr, REG_R12, 52u8);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_33, s_34, 7);
    // [34] off=108 (0x06c) len=3: add    r11,rax
    lemma_decode_alu_rr64(code, 108, s_34.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_35 = lemma_step_alu_reg_dst(code, code_base, exts[34], s_34, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_34, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_34, s_35, 8);
    // [35] off=111 (0x06f) len=4: adc    r12,0x0
    lemma_decode_adc_r64_zero(code, 111, s_35.rip, REG_R12);
    let s_36 = lemma_step_alu_reg_dst(code, code_base, exts[35], s_35, 4usize, AluOp::Adc, Width::W64, true, REG_R12, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 26, s0, s_35, s_36, 9);
    lemma_pow_rels();
    lemma_split_u64(a3, 25u64);
    lemma_split_u64(a4, 12u64);
    assert((a3 >> 39u64) <= 0x4000u64) by (bit_vector)
        requires a3 <= 0x0020_0000_0000_0000u64;
    assert(((1u128 << 25u128) as nat) == 0x0200_0000nat) by (compute_only);
    assert(((1u128 << 12u128) as nat) == 0x1000nat) by (compute_only);
    let w2: nat = spec_reg64(s_30, REG_R10) as nat;
    let w3a: nat = spec_reg64(s_31, REG_R11) as nat;
    let c3: nat = b2n(s_31.flags.cf);
    assert(w2 + (w3a + c3 * p64()) * p64() == w2a + (a3 as nat) * 0x0200_0000nat)
        by (nonlinear_arith)
        requires
            ((a3 << 25u64) as nat) + ((a3 >> 39u64) as nat) * p64() == (a3 as nat) * 0x0200_0000nat,
            w2 + b2n(s_30.flags.cf) * p64() == w2a + ((a3 << 25u64) as nat),
            w3a + c3 * p64() == ((a3 >> 39u64) as nat) + b2n(s_30.flags.cf);
    assert(c3 == 0nat) by (nonlinear_arith)
        requires w2a <= 0x0800_0001nat, a3 <= 0x0020_0000_0000_0000u64,
            w2 + (w3a + c3 * p64()) * p64() == w2a + (a3 as nat) * 0x0200_0000nat;
    let w3: nat = spec_reg64(s_35, REG_R11) as nat;
    let w4: nat = spec_reg64(s_36, REG_R12) as nat;
    let c4: nat = b2n(s_36.flags.cf);
    assert(w3 + (w4 + c4 * p64()) * p64() == w3a + (a4 as nat) * 0x1000nat)
        by (nonlinear_arith)
        requires
            ((a4 << 12u64) as nat) + ((a4 >> 52u64) as nat) * p64() == (a4 as nat) * 0x1000nat,
            w3 + b2n(s_35.flags.cf) * p64() == w3a + ((a4 << 12u64) as nat),
            w4 + c4 * p64() == ((a4 >> 52u64) as nat) + b2n(s_35.flags.cf);
    assert(c4 == 0nat) by (nonlinear_arith)
        requires w3a <= 0x4001nat, a4 <= 0x0020_0000_0000_0000u64,
            w3 + (w4 + c4 * p64()) * p64() == w3a + (a4 as nat) * 0x1000nat;
    assert(w2 + w3 * p64() + w4 * p128()
        == w2a + (a3 as nat) * 0x0200_0000nat + (a4 as nat) * 0x1000_0000_0000_0000_0000nat)
        by (nonlinear_arith)
        requires
            p64() == 0x1_0000_0000_0000_0000nat, p128() == p64() * p64(),
            w2 + w3a * p64() == w2a + (a3 as nat) * 0x0200_0000nat,
            w3 + w4 * p64() == w3a + (a4 as nat) * 0x1000nat;
    s_36
}

/// Phase 1a (`[11..36]`): load `a[0..5]` and pack 5×51-bit into `(r8..r11) + r12 * 2^256`.
proof fn lemma_sq_phase1a(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(24u64),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSI), 40),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI)), FE_LIMB_MAX),
    ensures
        spec_exec_n_from(code, code_base, exts, 11, s0, 25) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(115u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (spec_reg64(s, REG_R12) as nat) * p256()
            == spec_fe_val(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI))) as nat,
{
    let a = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RSI));
    let s1 = lemma_sq_phase1a_load(code, code_base, exts, s0);
    let s2 = lemma_sq_phase1a_pack12(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 11, s0, s1, s2, 5, 10);
    let s3 = lemma_sq_phase1a_pack34(code, code_base, exts, s2);
    lemma_exec_seq(code, code_base, exts, 11, s0, s2, s3, 15, 10);
    lemma_pow_rels();
    assert(val4(spec_reg64(s3, REG_R8), spec_reg64(s3, REG_R9), spec_reg64(s3, REG_R10), spec_reg64(s3, REG_R11))
        + (spec_reg64(s3, REG_R12) as nat) * p256()
        == (a[0] as nat)
            + (a[1] as nat) * 0x0008_0000_0000_0000nat
            + (a[2] as nat) * 0x0040_0000_0000_0000_0000_0000_0000nat
            + (a[3] as nat) * 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat
            + (a[4] as nat) * 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat)
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (spec_reg64(s2, REG_R8) as nat) + (spec_reg64(s2, REG_R9) as nat) * p64() + (spec_reg64(s2, REG_R10) as nat) * p128()
                == (a[0] as nat) + (a[1] as nat) * 0x0008_0000_0000_0000nat + (a[2] as nat) * 0x0040_0000_0000_0000_0000_0000_0000nat,
            (spec_reg64(s3, REG_R10) as nat) + (spec_reg64(s3, REG_R11) as nat) * p64() + (spec_reg64(s3, REG_R12) as nat) * p128()
                == (spec_reg64(s2, REG_R10) as nat) + (a[3] as nat) * 0x0200_0000nat + (a[4] as nat) * 0x1000_0000_0000_0000_0000nat,
            spec_reg64(s3, REG_R8) == spec_reg64(s2, REG_R8),
            spec_reg64(s3, REG_R9) == spec_reg64(s2, REG_R9),
            0x0200_0000nat * p128() == 0x0200_0000_0000_0000_0000_0000_0000_0000_0000_0000nat,
            0x1000_0000_0000_0000_0000nat * p128() == 0x1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000nat;
    s3
}

proof fn lemma_sq_phase1b1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(115u64),
        spec_reg64(s0, REG_R12) <= 2u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 36, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(149u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
            == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
                + (spec_reg64(s0, REG_R12) as nat) * 38nat,
{
    let p4 = spec_reg64(s0, REG_R12);
    let s_36 = s0;
    // [36] off=115 (0x073) len=3: shl    r12,1
    lemma_decode_shift_ri64(code, 115, s_36.rip, ShiftOp::Shl, 4u8, REG_R12, 1u8, true);
    let s_37 = lemma_step_shift_imm64(code, code_base, exts[36], s_36, 3usize, ShiftOp::Shl, REG_R12, 1u8);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_36, s_37, 0);
    // [37] off=118 (0x076) len=3: mov    rax,r12
    lemma_decode_mov_rr64(code, 118, s_37.rip, REG_RAX, REG_R12);
    let s_38 = lemma_step_mov_rr64(code, code_base, exts[37], s_37, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_37, s_38, 1);
    // [38] off=121 (0x079) len=3: shl    r12,1
    lemma_decode_shift_ri64(code, 121, s_38.rip, ShiftOp::Shl, 4u8, REG_R12, 1u8, true);
    let s_39 = lemma_step_shift_imm64(code, code_base, exts[38], s_38, 3usize, ShiftOp::Shl, REG_R12, 1u8);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_38, s_39, 2);
    // [39] off=124 (0x07c) len=3: add    rax,r12
    lemma_decode_alu_rr64(code, 124, s_39.rip, 0x01u8, AluOp::Add, REG_RAX, REG_R12);
    let s_40 = lemma_step_alu_reg_dst(code, code_base, exts[39], s_39, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_R12), spec_reg64(s_39, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_39, s_40, 3);
    // [40] off=127 (0x07f) len=4: shl    r12,0x3
    lemma_decode_shift_ri64(code, 127, s_40.rip, ShiftOp::Shl, 4u8, REG_R12, 3u8, false);
    let s_41 = lemma_step_shift_imm64(code, code_base, exts[40], s_40, 4usize, ShiftOp::Shl, REG_R12, 3u8);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_40, s_41, 4);
    // [41] off=131 (0x083) len=3: add    r12,rax
    lemma_decode_alu_rr64(code, 131, s_41.rip, 0x01u8, AluOp::Add, REG_R12, REG_RAX);
    let s_42 = lemma_step_alu_reg_dst(code, code_base, exts[41], s_41, 3usize, AluOp::Add, Width::W64, true, REG_R12, Operand::Reg(REG_RAX), spec_reg64(s_41, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_41, s_42, 5);
    // [42] off=134 (0x086) len=3: add    r8,r12
    lemma_decode_alu_rr64(code, 134, s_42.rip, 0x01u8, AluOp::Add, REG_R8, REG_R12);
    let s_43 = lemma_step_alu_reg_dst(code, code_base, exts[42], s_42, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_R12), spec_reg64(s_42, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_42, s_43, 6);
    // [43] off=137 (0x089) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 137, s_43.rip, REG_R9);
    let s_44 = lemma_step_alu_reg_dst(code, code_base, exts[43], s_43, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_43, s_44, 7);
    // [44] off=141 (0x08d) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 141, s_44.rip, REG_R10);
    let s_45 = lemma_step_alu_reg_dst(code, code_base, exts[44], s_44, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_44, s_45, 8);
    // [45] off=145 (0x091) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 145, s_45.rip, REG_R11);
    let s_46 = lemma_step_alu_reg_dst(code, code_base, exts[45], s_45, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 36, s0, s_45, s_46, 9);
    lemma_mul38_shifts(p4);
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        (p4 as nat) * 38nat,
        spec_reg64(s_43, REG_R8), b2n(s_43.flags.cf),
        spec_reg64(s_44, REG_R9), b2n(s_44.flags.cf),
        spec_reg64(s_45, REG_R10), b2n(s_45.flags.cf),
        spec_reg64(s_46, REG_R11), b2n(s_46.flags.cf),
    );
    s_46
}

proof fn lemma_sq_phase1b2(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(149u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 46, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(178u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
            == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
                + (if s0.flags.cf { 38nat } else { 0nat }),
{
    let s_46 = s0;
    // [46] off=149 (0x095) len=5: mov    eax,0x0
    lemma_read_u32_le_bytes(code, 150, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 149, s_46.rip, REG_RAX, 0x0u32);
    let s_47 = lemma_step_mov_ri(code, code_base, exts[46], s_46, 5usize, Width::W32, true, REG_RAX, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 46, s0, s_46, s_47, 0);
    // [47] off=154 (0x09a) len=5: mov    ecx,0x26
    lemma_read_u32_le_bytes(code, 155, 0x26u8, 0x00u8, 0x00u8, 0x00u8, 0x26u32);
    lemma_decode_mov_ri32(code, 154, s_47.rip, REG_RCX, 0x26u32);
    let s_48 = lemma_step_mov_ri(code, code_base, exts[47], s_47, 5usize, Width::W32, true, REG_RCX, 0x26u64);
    lemma_exec_snoc(code, code_base, exts, 46, s0, s_47, s_48, 1);
    // [48] off=159 (0x09f) len=4: cmovb  rax,rcx
    lemma_decode_cmovcc_rr64(code, 159, s_48.rip, 2u8, REG_RAX, REG_RCX);
    let s_49 = lemma_step_cmovcc_rr64(code, code_base, exts[48], s_48, 4usize, 2u8, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 46, s0, s_48, s_49, 2);
    // [49] off=163 (0x0a3) len=3: add    r8,rax
    lemma_decode_alu_rr64(code, 163, s_49.rip, 0x01u8, AluOp::Add, REG_R8, REG_RAX);
    let s_50 = lemma_step_alu_reg_dst(code, code_base, exts[49], s_49, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RAX), spec_reg64(s_49, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 46, s0, s_49, s_50, 3);
    // [50] off=166 (0x0a6) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 166, s_50.rip, REG_R9);
    let s_51 = lemma_step_alu_reg_dst(code, code_base, exts[50], s_50, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 46, s0, s_50, s_51, 4);
    // [51] off=170 (0x0aa) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 170, s_51.rip, REG_R10);
    let s_52 = lemma_step_alu_reg_dst(code, code_base, exts[51], s_51, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 46, s0, s_51, s_52, 5);
    // [52] off=174 (0x0ae) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 174, s_52.rip, REG_R11);
    let s_53 = lemma_step_alu_reg_dst(code, code_base, exts[52], s_52, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 46, s0, s_52, s_53, 6);
    assert(s_48.flags == s0.flags);
    assert(spec_reg64(s_49, REG_RAX) == if s0.flags.cf { 38u64 } else { 0u64 });
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        if s0.flags.cf { 38nat } else { 0nat },
        spec_reg64(s_50, REG_R8), b2n(s_50.flags.cf),
        spec_reg64(s_51, REG_R9), b2n(s_51.flags.cf),
        spec_reg64(s_52, REG_R10), b2n(s_52.flags.cf),
        spec_reg64(s_53, REG_R11), b2n(s_53.flags.cf),
    );
    s_53
}

proof fn lemma_sq_phase1b3(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(178u64),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RSP), 32),
    ensures
        spec_exec_n_from(code, code_base, exts, 53, s0, 4) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(197u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_read_u64_mem(s.mem, spec_reg64(s0, REG_RSP)) == spec_reg64(s0, REG_R8),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 8u64) as u64) == spec_reg64(s0, REG_R9),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 16u64) as u64) == spec_reg64(s0, REG_R10),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 24u64) as u64) == spec_reg64(s0, REG_R11),
        spec_mem_eq_outside(s0.mem, s.mem, spec_reg64(s0, REG_RSP), 32),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_53 = s0;
    lemma_mem_range_writable_subrange(s_53, sb, 32, (sb + 0u64) as u64, 8);
    // [53] off=178 (0x0b2) len=4: mov    QWORD PTR [rsp],r8
    lemma_decode_mov_mr64_rsp_disp(code, 178, s_53.rip, 0i8, REG_R8, false);
    let s_54 = lemma_step_mov_mr64(code, code_base, exts[53], s_53, 4usize, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_53, REG_RSP).wrapping_add((0i64) as u64), REG_R8);
    lemma_exec_snoc(code, code_base, exts, 53, s0, s_53, s_54, 0);
    lemma_mem_eq_outside_write_u64(s_53.mem, (sb + 0u64) as u64, spec_reg64(s_53, REG_R8), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_53.mem, s_54.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_54, sb, 32, (sb + 8u64) as u64, 8);
    // [54] off=182 (0x0b6) len=5: mov    QWORD PTR [rsp+0x8],r9
    lemma_decode_mov_mr64_rsp_disp(code, 182, s_54.rip, 8i8, REG_R9, true);
    let s_55 = lemma_step_mov_mr64(code, code_base, exts[54], s_54, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_54, REG_RSP).wrapping_add((8i64) as u64), REG_R9);
    lemma_exec_snoc(code, code_base, exts, 53, s0, s_54, s_55, 1);
    lemma_mem_eq_outside_write_u64(s_54.mem, (sb + 8u64) as u64, spec_reg64(s_54, REG_R9), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_54.mem, s_55.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_55, sb, 32, (sb + 16u64) as u64, 8);
    // [55] off=187 (0x0bb) len=5: mov    QWORD PTR [rsp+0x10],r10
    lemma_decode_mov_mr64_rsp_disp(code, 187, s_55.rip, 16i8, REG_R10, true);
    let s_56 = lemma_step_mov_mr64(code, code_base, exts[55], s_55, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_55, REG_RSP).wrapping_add((16i64) as u64), REG_R10);
    lemma_exec_snoc(code, code_base, exts, 53, s0, s_55, s_56, 2);
    lemma_mem_eq_outside_write_u64(s_55.mem, (sb + 16u64) as u64, spec_reg64(s_55, REG_R10), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_55.mem, s_56.mem, sb, 32);
    lemma_mem_range_writable_subrange(s_56, sb, 32, (sb + 24u64) as u64, 8);
    // [56] off=192 (0x0c0) len=5: mov    QWORD PTR [rsp+0x18],r11
    lemma_decode_mov_mr64_rsp_disp(code, 192, s_56.rip, 24i8, REG_R11, true);
    let s_57 = lemma_step_mov_mr64(code, code_base, exts[56], s_56, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_56, REG_RSP).wrapping_add((24i64) as u64), REG_R11);
    lemma_exec_snoc(code, code_base, exts, 53, s0, s_56, s_57, 3);
    lemma_mem_eq_outside_write_u64(s_56.mem, (sb + 24u64) as u64, spec_reg64(s_56, REG_R11), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_56.mem, s_57.mem, sb, 32);
    lemma_read_write_mem64_same(s_53.mem, sb, spec_reg64(s0, REG_R8));
    lemma_read_write_mem64_disjoint(s_54.mem, (sb + 8u64) as u64, sb, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_55.mem, (sb + 16u64) as u64, sb, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_56.mem, (sb + 24u64) as u64, sb, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_54.mem, (sb + 8u64) as u64, spec_reg64(s0, REG_R9));
    lemma_read_write_mem64_disjoint(s_55.mem, (sb + 16u64) as u64, (sb + 8u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_56.mem, (sb + 24u64) as u64, (sb + 8u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_55.mem, (sb + 16u64) as u64, spec_reg64(s0, REG_R10));
    lemma_read_write_mem64_disjoint(s_56.mem, (sb + 24u64) as u64, (sb + 16u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_56.mem, (sb + 24u64) as u64, spec_reg64(s0, REG_R11));
    s_57
}

#[verifier::rlimit(40)]
proof fn lemma_sq_phase2a(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(197u64),
        (spec_reg64(s0, REG_RSP) as nat) + 32 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 32),
    ensures
        spec_exec_n_from(code, code_base, exts, 57, s0, 18) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(277u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == 0u64,
        spec_reg64(s, REG_RAX) == 0u64,
        spec_reg64(s, REG_R13) == 0u64,
        spec_reg64(s, REG_R14) == 0u64,
        spec_reg64(s, REG_R15) == 0u64,
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 8u64) as u64),
        ({
            let rsp = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, rsp) as nat;
            let a1 = spec_read_u64_mem(s0.mem, (rsp + 8u64) as u64) as nat;
            let a2 = spec_read_u64_mem(s0.mem, (rsp + 16u64) as u64) as nat;
            let a3 = spec_read_u64_mem(s0.mem, (rsp + 24u64) as u64) as nat;
            (spec_reg64(s, REG_R9) as nat) * p64()
                + (spec_reg64(s, REG_R10) as nat) * p128()
                + (spec_reg64(s, REG_R11) as nat) * p192()
                + (spec_reg64(s, REG_R12) as nat) * p256()
                + b2n(s.flags.cf) * p256()
                + b2n(s.flags.of) * p320()
            == a0 * a1 * p64() + a0 * a2 * p128() + a0 * a3 * p192() + a1 * a2 * p192()
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_57 = s0;
    // [57] off=197 (0x0c5) len=3: xor    r8d,r8d
    lemma_decode_xor_rr32(code, 197, s_57.rip, REG_R8, REG_R8);
    let s_58 = lemma_step_alu_reg_dst(code, code_base, exts[57], s_57, 3usize, AluOp::Xor, Width::W32, true, REG_R8, Operand::Reg(REG_R8), spec_read_reg_concrete(s_57.regs, REG_R8, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_57, s_58, 0);
    // [58] off=200 (0x0c8) len=3: xor    r12d,r12d
    lemma_decode_xor_rr32(code, 200, s_58.rip, REG_R12, REG_R12);
    let s_59 = lemma_step_alu_reg_dst(code, code_base, exts[58], s_58, 3usize, AluOp::Xor, Width::W32, true, REG_R12, Operand::Reg(REG_R12), spec_read_reg_concrete(s_58.regs, REG_R12, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_58, s_59, 1);
    // [59] off=203 (0x0cb) len=3: xor    r13d,r13d
    lemma_decode_xor_rr32(code, 203, s_59.rip, REG_R13, REG_R13);
    let s_60 = lemma_step_alu_reg_dst(code, code_base, exts[59], s_59, 3usize, AluOp::Xor, Width::W32, true, REG_R13, Operand::Reg(REG_R13), spec_read_reg_concrete(s_59.regs, REG_R13, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_59, s_60, 2);
    // [60] off=206 (0x0ce) len=3: xor    r14d,r14d
    lemma_decode_xor_rr32(code, 206, s_60.rip, REG_R14, REG_R14);
    let s_61 = lemma_step_alu_reg_dst(code, code_base, exts[60], s_60, 3usize, AluOp::Xor, Width::W32, true, REG_R14, Operand::Reg(REG_R14), spec_read_reg_concrete(s_60.regs, REG_R14, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_60, s_61, 3);
    // [61] off=209 (0x0d1) len=3: xor    r15d,r15d
    lemma_decode_xor_rr32(code, 209, s_61.rip, REG_R15, REG_R15);
    let s_62 = lemma_step_alu_reg_dst(code, code_base, exts[61], s_61, 3usize, AluOp::Xor, Width::W32, true, REG_R15, Operand::Reg(REG_R15), spec_read_reg_concrete(s_61.regs, REG_R15, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_61, s_62, 4);
    lemma_mem_range_readable_subrange(s_62, sb, 32, (sb + 0u64) as u64, 8);
    // [62] off=212 (0x0d4) len=4: mov    rdx,QWORD PTR [rsp]
    lemma_decode_mov_rm64_rsp_disp(code, 212, s_62.rip, REG_RDX, 0i8, false);
    let s_63 = lemma_step_mov_rm64(code, code_base, exts[62], s_62, 4usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_62, REG_RSP).wrapping_add((0i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_62, s_63, 5);
    lemma_mem_range_readable_subrange(s_63, sb, 32, (sb + 8u64) as u64, 8);
    // [63] off=216 (0x0d8) len=7: mulx   r10,r9,QWORD PTR [rsp+0x8]
    lemma_decode_mulx_rm64_rsp_disp(code, 216, s_63.rip, REG_R10, REG_R9, 8i8, true);
    let s_64 = lemma_step_mulx_rm64(code, code_base, exts[63], s_63, 7usize, REG_R10, REG_R9, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }), spec_read_u64_mem(s_63.mem, spec_reg64(s_63, REG_RSP).wrapping_add((8i64) as u64)), Some((spec_reg64(s_63, REG_RSP).wrapping_add((8i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_63, s_64, 6);
    lemma_mem_range_readable_subrange(s_64, sb, 32, (sb + 16u64) as u64, 8);
    // [64] off=223 (0x0df) len=7: mulx   r11,rdi,QWORD PTR [rsp+0x10]
    lemma_decode_mulx_rm64_rsp_disp(code, 223, s_64.rip, REG_R11, REG_RDI, 16i8, true);
    let s_65 = lemma_step_mulx_rm64(code, code_base, exts[64], s_64, 7usize, REG_R11, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_64.mem, spec_reg64(s_64, REG_RSP).wrapping_add((16i64) as u64)), Some((spec_reg64(s_64, REG_RSP).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_64, s_65, 7);
    // [65] off=230 (0x0e6) len=3: add    r10,rdi
    lemma_decode_alu_rr64(code, 230, s_65.rip, 0x01u8, AluOp::Add, REG_R10, REG_RDI);
    let s_66 = lemma_step_alu_reg_dst(code, code_base, exts[65], s_65, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RDI), spec_reg64(s_65, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_65, s_66, 8);
    // [66] off=233 (0x0e9) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 233, s_66.rip, REG_R11);
    let s_67 = lemma_step_alu_reg_dst(code, code_base, exts[66], s_66, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_66, s_67, 9);
    lemma_mem_range_readable_subrange(s_67, sb, 32, (sb + 24u64) as u64, 8);
    // [67] off=237 (0x0ed) len=7: mulx   r12,rdi,QWORD PTR [rsp+0x18]
    lemma_decode_mulx_rm64_rsp_disp(code, 237, s_67.rip, REG_R12, REG_RDI, 24i8, true);
    let s_68 = lemma_step_mulx_rm64(code, code_base, exts[67], s_67, 7usize, REG_R12, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_67.mem, spec_reg64(s_67, REG_RSP).wrapping_add((24i64) as u64)), Some((spec_reg64(s_67, REG_RSP).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_67, s_68, 10);
    // [68] off=244 (0x0f4) len=3: add    r11,rdi
    lemma_decode_alu_rr64(code, 244, s_68.rip, 0x01u8, AluOp::Add, REG_R11, REG_RDI);
    let s_69 = lemma_step_alu_reg_dst(code, code_base, exts[68], s_68, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RDI), spec_reg64(s_68, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_68, s_69, 11);
    // [69] off=247 (0x0f7) len=4: adc    r12,0x0
    lemma_decode_adc_r64_zero(code, 247, s_69.rip, REG_R12);
    let s_70 = lemma_step_alu_reg_dst(code, code_base, exts[69], s_69, 4usize, AluOp::Adc, Width::W64, true, REG_R12, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_69, s_70, 12);
    // [70] off=251 (0x0fb) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 251, s_70.rip, REG_RAX, REG_RAX);
    let s_71 = lemma_step_alu_reg_dst(code, code_base, exts[70], s_70, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_70.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_70, s_71, 13);
    lemma_mem_range_readable_subrange(s_71, sb, 32, (sb + 8u64) as u64, 8);
    // [71] off=253 (0x0fd) len=5: mov    rdx,QWORD PTR [rsp+0x8]
    lemma_decode_mov_rm64_rsp_disp(code, 253, s_71.rip, REG_RDX, 8i8, true);
    let s_72 = lemma_step_mov_rm64(code, code_base, exts[71], s_71, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_71, REG_RSP).wrapping_add((8i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_71, s_72, 14);
    lemma_mem_range_readable_subrange(s_72, sb, 32, (sb + 16u64) as u64, 8);
    // [72] off=258 (0x102) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x10]
    lemma_decode_mulx_rm64_rsp_disp(code, 258, s_72.rip, REG_RCX, REG_RDI, 16i8, true);
    let s_73 = lemma_step_mulx_rm64(code, code_base, exts[72], s_72, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }), spec_read_u64_mem(s_72.mem, spec_reg64(s_72, REG_RSP).wrapping_add((16i64) as u64)), Some((spec_reg64(s_72, REG_RSP).wrapping_add((16i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_72, s_73, 15);
    // [73] off=265 (0x109) len=6: adcx   r11,rdi
    lemma_decode_adcx_rr64(code, 265, s_73.rip, REG_R11, REG_RDI);
    let s_74 = lemma_step_adcx_rr64(code, code_base, exts[73], s_73, 6usize, REG_R11, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_73, s_74, 16);
    // [74] off=271 (0x10f) len=6: adox   r12,rcx
    lemma_decode_adox_rr64(code, 271, s_74.rip, REG_R12, REG_RCX);
    let s_75 = lemma_step_adox_rr64(code, code_base, exts[74], s_74, 6usize, REG_R12, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 57, s0, s_74, s_75, 17);
    lemma_pow_rels();
    let a0_u = spec_read_u64_mem(s0.mem, sb);
    let a1_u = spec_read_u64_mem(s0.mem, (sb + 8u64) as u64);
    let a2_u = spec_read_u64_mem(s0.mem, (sb + 16u64) as u64);
    let a3_u = spec_read_u64_mem(s0.mem, (sb + 24u64) as u64);
    let a0 = a0_u as nat;
    let a1 = a1_u as nat;
    let a2 = a2_u as nat;
    let a3 = a3_u as nat;
    lemma_sq_phase2a_head(
        a0_u, a1_u, a2_u, a3_u,
        spec_reg64(s_64, REG_R9), spec_reg64(s_64, REG_R10),
        spec_reg64(s_65, REG_RDI), spec_reg64(s_65, REG_R11),
        spec_reg64(s_68, REG_RDI), spec_reg64(s_68, REG_R12),
        spec_reg64(s_70, REG_R9), spec_reg64(s_70, REG_R10),
        spec_reg64(s_70, REG_R11), spec_reg64(s_70, REG_R12),
        spec_reg64(s_67, REG_R11),
        b2n(s_66.flags.cf), b2n(s_67.flags.cf), b2n(s_69.flags.cf), b2n(s_70.flags.cf),
    );
    assert(!s_71.flags.cf && !s_71.flags.of);
    assert(s_73.flags.cf == s_71.flags.cf && s_73.flags.of == s_71.flags.of);
    lemma_sq_phase2a_tail(
        spec_reg64(s_70, REG_R9), spec_reg64(s_70, REG_R10), spec_reg64(s_70, REG_R11), spec_reg64(s_70, REG_R12),
        spec_reg64(s_73, REG_RDI), spec_reg64(s_73, REG_RCX),
        spec_reg64(s_74, REG_R11), spec_reg64(s_75, REG_R12),
        b2n(s_74.flags.cf), b2n(s_75.flags.of),
        a0, a1, a2, a3,
    );
    s_75
}

proof fn lemma_sq_phase2b1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(277u64),
        (spec_reg64(s0, REG_RSP) as nat) + 32 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 32),
        spec_reg64(s0, REG_R8) == 0u64,
        spec_reg64(s0, REG_RAX) == 0u64,
        spec_reg64(s0, REG_R13) == 0u64,
        spec_reg64(s0, REG_R14) == 0u64,
        spec_reg64(s0, REG_R15) == 0u64,
        spec_reg64(s0, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 8u64) as u64),
        ({
            let rsp = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, rsp) as nat;
            let a1 = spec_read_u64_mem(s0.mem, (rsp + 8u64) as u64) as nat;
            let a2 = spec_read_u64_mem(s0.mem, (rsp + 16u64) as u64) as nat;
            let a3 = spec_read_u64_mem(s0.mem, (rsp + 24u64) as u64) as nat;
            (spec_reg64(s0, REG_R9) as nat) * p64()
                + (spec_reg64(s0, REG_R10) as nat) * p128()
                + (spec_reg64(s0, REG_R11) as nat) * p192()
                + (spec_reg64(s0, REG_R12) as nat) * p256()
                + b2n(s0.flags.cf) * p256()
                + b2n(s0.flags.of) * p320()
            == a0 * a1 * p64() + a0 * a2 * p128() + a0 * a3 * p192() + a1 * a2 * p192()
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 75, s0, 12) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(338u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == 0u64,
        ({
            let rsp = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, rsp) as nat;
            let a1 = spec_read_u64_mem(s0.mem, (rsp + 8u64) as u64) as nat;
            let a2 = spec_read_u64_mem(s0.mem, (rsp + 16u64) as u64) as nat;
            let a3 = spec_read_u64_mem(s0.mem, (rsp + 24u64) as u64) as nat;
            val8(0u64, spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11),
                spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_R15))
            == a0 * a1 * p64() + a0 * a2 * p128() + (a0 * a3 + a1 * a2) * p192() + a1 * a3 * p256() + a2 * a3 * p320()
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_75 = s0;
    lemma_mem_range_readable_subrange(s_75, sb, 32, (sb + 24u64) as u64, 8);
    // [75] off=277 (0x115) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x18]
    lemma_decode_mulx_rm64_rsp_disp(code, 277, s_75.rip, REG_RCX, REG_RDI, 24i8, true);
    let s_76 = lemma_step_mulx_rm64(code, code_base, exts[75], s_75, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_75.mem, spec_reg64(s_75, REG_RSP).wrapping_add((24i64) as u64)), Some((spec_reg64(s_75, REG_RSP).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_75, s_76, 0);
    // [76] off=284 (0x11c) len=6: adcx   r12,rdi
    lemma_decode_adcx_rr64(code, 284, s_76.rip, REG_R12, REG_RDI);
    let s_77 = lemma_step_adcx_rr64(code, code_base, exts[76], s_76, 6usize, REG_R12, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_76, s_77, 1);
    // [77] off=290 (0x122) len=6: adox   r13,rcx
    lemma_decode_adox_rr64(code, 290, s_77.rip, REG_R13, REG_RCX);
    let s_78 = lemma_step_adox_rr64(code, code_base, exts[77], s_77, 6usize, REG_R13, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_77, s_78, 2);
    // [78] off=296 (0x128) len=6: adcx   r13,rax
    lemma_decode_adcx_rr64(code, 296, s_78.rip, REG_R13, REG_RAX);
    let s_79 = lemma_step_adcx_rr64(code, code_base, exts[78], s_78, 6usize, REG_R13, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_78, s_79, 3);
    // [79] off=302 (0x12e) len=6: adox   r14,rax
    lemma_decode_adox_rr64(code, 302, s_79.rip, REG_R14, REG_RAX);
    let s_80 = lemma_step_adox_rr64(code, code_base, exts[79], s_79, 6usize, REG_R14, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_79, s_80, 4);
    // [80] off=308 (0x134) len=6: adcx   r14,rax
    lemma_decode_adcx_rr64(code, 308, s_80.rip, REG_R14, REG_RAX);
    let s_81 = lemma_step_adcx_rr64(code, code_base, exts[80], s_80, 6usize, REG_R14, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_80, s_81, 5);
    // [81] off=314 (0x13a) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 314, s_81.rip, REG_RAX, REG_RAX);
    let s_82 = lemma_step_alu_reg_dst(code, code_base, exts[81], s_81, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_81.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_81, s_82, 6);
    lemma_mem_range_readable_subrange(s_82, sb, 32, (sb + 16u64) as u64, 8);
    // [82] off=316 (0x13c) len=5: mov    rdx,QWORD PTR [rsp+0x10]
    lemma_decode_mov_rm64_rsp_disp(code, 316, s_82.rip, REG_RDX, 16i8, true);
    let s_83 = lemma_step_mov_rm64(code, code_base, exts[82], s_82, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_82, REG_RSP).wrapping_add((16i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_82, s_83, 7);
    lemma_mem_range_readable_subrange(s_83, sb, 32, (sb + 24u64) as u64, 8);
    // [83] off=321 (0x141) len=7: mulx   rcx,rdi,QWORD PTR [rsp+0x18]
    lemma_decode_mulx_rm64_rsp_disp(code, 321, s_83.rip, REG_RCX, REG_RDI, 24i8, true);
    let s_84 = lemma_step_mulx_rm64(code, code_base, exts[83], s_83, 7usize, REG_RCX, REG_RDI, RegOrMem::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_83.mem, spec_reg64(s_83, REG_RSP).wrapping_add((24i64) as u64)), Some((spec_reg64(s_83, REG_RSP).wrapping_add((24i64) as u64), 8u8)));
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_83, s_84, 8);
    // [84] off=328 (0x148) len=3: add    r13,rdi
    lemma_decode_alu_rr64(code, 328, s_84.rip, 0x01u8, AluOp::Add, REG_R13, REG_RDI);
    let s_85 = lemma_step_alu_reg_dst(code, code_base, exts[84], s_84, 3usize, AluOp::Add, Width::W64, true, REG_R13, Operand::Reg(REG_RDI), spec_reg64(s_84, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_84, s_85, 9);
    // [85] off=331 (0x14b) len=3: adc    r14,rcx
    lemma_decode_alu_rr64(code, 331, s_85.rip, 0x11u8, AluOp::Adc, REG_R14, REG_RCX);
    let s_86 = lemma_step_alu_reg_dst(code, code_base, exts[85], s_85, 3usize, AluOp::Adc, Width::W64, true, REG_R14, Operand::Reg(REG_RCX), spec_reg64(s_85, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_85, s_86, 10);
    // [86] off=334 (0x14e) len=4: adc    r15,0x0
    lemma_decode_adc_r64_zero(code, 334, s_86.rip, REG_R15);
    let s_87 = lemma_step_alu_reg_dst(code, code_base, exts[86], s_86, 4usize, AluOp::Adc, Width::W64, true, REG_R15, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 75, s0, s_86, s_87, 11);
    lemma_pow_rels();
    let a0_u = spec_read_u64_mem(s0.mem, sb);
    let a1_u = spec_read_u64_mem(s0.mem, (sb + 8u64) as u64);
    let a2_u = spec_read_u64_mem(s0.mem, (sb + 16u64) as u64);
    let a3_u = spec_read_u64_mem(s0.mem, (sb + 24u64) as u64);
    lemma_sq_phase2b1_step1(
        a0_u, a1_u, a2_u, a3_u,
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10),
        spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12),
        spec_reg64(s_76, REG_RDI), spec_reg64(s_76, REG_RCX),
        spec_reg64(s_77, REG_R12),
        spec_reg64(s_78, REG_R13), spec_reg64(s_79, REG_R13),
        spec_reg64(s_80, REG_R14), spec_reg64(s_81, REG_R14),
        b2n(s0.flags.cf), b2n(s0.flags.of),
        b2n(s_77.flags.cf), b2n(s_78.flags.of),
        b2n(s_79.flags.cf), b2n(s_80.flags.of),
        b2n(s_81.flags.cf),
    );
    assert(!s_81.flags.cf && !s_81.flags.of);
    lemma_sq_phase2b1_step2(
        a0_u, a1_u, a2_u, a3_u,
        spec_reg64(s_81, REG_R9), spec_reg64(s_81, REG_R10),
        spec_reg64(s_81, REG_R11), spec_reg64(s_81, REG_R12),
        spec_reg64(s_81, REG_R13), spec_reg64(s_81, REG_R14),
        spec_reg64(s_84, REG_RDI), spec_reg64(s_84, REG_RCX),
        spec_reg64(s_85, REG_R13), spec_reg64(s_86, REG_R14), spec_reg64(s_87, REG_R15),
        b2n(s_85.flags.cf), b2n(s_86.flags.cf), b2n(s_87.flags.cf),
    );
    assert(!s_87.flags.cf);
    s_87
}

proof fn lemma_sq_phase2b2(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(338u64),
        (spec_reg64(s0, REG_RSP) as nat) + 32 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 32),
        spec_reg64(s0, REG_R8) == 0u64,
        ({
            let rsp = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, rsp) as nat;
            let a1 = spec_read_u64_mem(s0.mem, (rsp + 8u64) as u64) as nat;
            let a2 = spec_read_u64_mem(s0.mem, (rsp + 16u64) as u64) as nat;
            let a3 = spec_read_u64_mem(s0.mem, (rsp + 24u64) as u64) as nat;
            val8(0u64, spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
                spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_R15))
            == a0 * a1 * p64() + a0 * a2 * p128() + (a0 * a3 + a1 * a2) * p192() + a1 * a3 * p256() + a2 * a3 * p320()
        }),
    ensures
        spec_exec_n_from(code, code_base, exts, 87, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(359u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == 0u64,
        ({
            let rsp = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, rsp) as nat;
            let a1 = spec_read_u64_mem(s0.mem, (rsp + 8u64) as u64) as nat;
            let a2 = spec_read_u64_mem(s0.mem, (rsp + 16u64) as u64) as nat;
            let a3 = spec_read_u64_mem(s0.mem, (rsp + 24u64) as u64) as nat;
            val8(0u64, spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11),
                spec_reg64(s, REG_R12), spec_reg64(s, REG_R13), spec_reg64(s, REG_R14), spec_reg64(s, REG_R15))
            == 2nat * (a0 * a1 * p64() + a0 * a2 * p128() + (a0 * a3 + a1 * a2) * p192() + a1 * a3 * p256() + a2 * a3 * p320())
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_87 = s0;
    // [87] off=338 (0x152) len=3: add    r9,r9
    lemma_decode_alu_rr64(code, 338, s_87.rip, 0x01u8, AluOp::Add, REG_R9, REG_R9);
    let s_88 = lemma_step_alu_reg_dst(code, code_base, exts[87], s_87, 3usize, AluOp::Add, Width::W64, true, REG_R9, Operand::Reg(REG_R9), spec_reg64(s_87, REG_R9), None);
    lemma_exec_snoc(code, code_base, exts, 87, s0, s_87, s_88, 0);
    // [88] off=341 (0x155) len=3: adc    r10,r10
    lemma_decode_alu_rr64(code, 341, s_88.rip, 0x11u8, AluOp::Adc, REG_R10, REG_R10);
    let s_89 = lemma_step_alu_reg_dst(code, code_base, exts[88], s_88, 3usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Reg(REG_R10), spec_reg64(s_88, REG_R10), None);
    lemma_exec_snoc(code, code_base, exts, 87, s0, s_88, s_89, 1);
    // [89] off=344 (0x158) len=3: adc    r11,r11
    lemma_decode_alu_rr64(code, 344, s_89.rip, 0x11u8, AluOp::Adc, REG_R11, REG_R11);
    let s_90 = lemma_step_alu_reg_dst(code, code_base, exts[89], s_89, 3usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Reg(REG_R11), spec_reg64(s_89, REG_R11), None);
    lemma_exec_snoc(code, code_base, exts, 87, s0, s_89, s_90, 2);
    // [90] off=347 (0x15b) len=3: adc    r12,r12
    lemma_decode_alu_rr64(code, 347, s_90.rip, 0x11u8, AluOp::Adc, REG_R12, REG_R12);
    let s_91 = lemma_step_alu_reg_dst(code, code_base, exts[90], s_90, 3usize, AluOp::Adc, Width::W64, true, REG_R12, Operand::Reg(REG_R12), spec_reg64(s_90, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 87, s0, s_90, s_91, 3);
    // [91] off=350 (0x15e) len=3: adc    r13,r13
    lemma_decode_alu_rr64(code, 350, s_91.rip, 0x11u8, AluOp::Adc, REG_R13, REG_R13);
    let s_92 = lemma_step_alu_reg_dst(code, code_base, exts[91], s_91, 3usize, AluOp::Adc, Width::W64, true, REG_R13, Operand::Reg(REG_R13), spec_reg64(s_91, REG_R13), None);
    lemma_exec_snoc(code, code_base, exts, 87, s0, s_91, s_92, 4);
    // [92] off=353 (0x161) len=3: adc    r14,r14
    lemma_decode_alu_rr64(code, 353, s_92.rip, 0x11u8, AluOp::Adc, REG_R14, REG_R14);
    let s_93 = lemma_step_alu_reg_dst(code, code_base, exts[92], s_92, 3usize, AluOp::Adc, Width::W64, true, REG_R14, Operand::Reg(REG_R14), spec_reg64(s_92, REG_R14), None);
    lemma_exec_snoc(code, code_base, exts, 87, s0, s_92, s_93, 5);
    // [93] off=356 (0x164) len=3: adc    r15,r15
    lemma_decode_alu_rr64(code, 356, s_93.rip, 0x11u8, AluOp::Adc, REG_R15, REG_R15);
    let s_94 = lemma_step_alu_reg_dst(code, code_base, exts[93], s_93, 3usize, AluOp::Adc, Width::W64, true, REG_R15, Operand::Reg(REG_R15), spec_reg64(s_93, REG_R15), None);
    lemma_exec_snoc(code, code_base, exts, 87, s0, s_93, s_94, 6);
    lemma_pow_rels();
    let a0_u = spec_read_u64_mem(s0.mem, sb);
    let a1_u = spec_read_u64_mem(s0.mem, (sb + 8u64) as u64);
    let a2_u = spec_read_u64_mem(s0.mem, (sb + 16u64) as u64);
    let a3_u = spec_read_u64_mem(s0.mem, (sb + 24u64) as u64);
    let r9_1 = spec_reg64(s_88, REG_R9);
    let r10_1 = spec_reg64(s_89, REG_R10);
    let r11_1 = spec_reg64(s_90, REG_R11);
    let r12_1 = spec_reg64(s_91, REG_R12);
    let r13_1 = spec_reg64(s_92, REG_R13);
    let r14_1 = spec_reg64(s_93, REG_R14);
    let r15_1 = spec_reg64(s_94, REG_R15);
    let c1 = b2n(s_88.flags.cf);
    let c2 = b2n(s_89.flags.cf);
    let c3 = b2n(s_90.flags.cf);
    let c4 = b2n(s_91.flags.cf);
    let c5 = b2n(s_92.flags.cf);
    let c6 = b2n(s_93.flags.cf);
    let c7 = b2n(s_94.flags.cf);
    assert(spec_reg64(s_94, REG_R9) == r9_1 && spec_reg64(s_94, REG_R10) == r10_1
        && spec_reg64(s_94, REG_R11) == r11_1 && spec_reg64(s_94, REG_R12) == r12_1
        && spec_reg64(s_94, REG_R13) == r13_1 && spec_reg64(s_94, REG_R14) == r14_1);
    lemma_add7_double_chain(
        spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_R15),
        r9_1, r10_1, r11_1, r12_1, r13_1, r14_1, r15_1,
        c1, c2, c3, c4, c5, c6, c7,
    );
    lemma_sq_phase2b2_cf_zero(
        a0_u, a1_u, a2_u, a3_u,
        val8(0u64, spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
            spec_reg64(s0, REG_R12), spec_reg64(s0, REG_R13), spec_reg64(s0, REG_R14), spec_reg64(s0, REG_R15)),
        val8(0u64, r9_1, r10_1, r11_1, r12_1, r13_1, r14_1, r15_1),
        c7,
    );
    s_94
}

proof fn lemma_sq_phase3a(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(359u64),
        (spec_reg64(s0, REG_RSP) as nat) + 32 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 32),
        spec_reg64(s0, REG_R8) == 0u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 94, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(387u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        ({
            let rsp = spec_reg64(s0, REG_RSP);
            let a0 = spec_read_u64_mem(s0.mem, rsp) as nat;
            let a1 = spec_read_u64_mem(s0.mem, (rsp + 8u64) as u64) as nat;
            (spec_reg64(s, REG_R8) as nat)
                + (spec_reg64(s, REG_R9) as nat) * p64()
                + (spec_reg64(s, REG_R10) as nat) * p128()
                + (spec_reg64(s, REG_R11) as nat) * p192()
                + b2n(s.flags.cf) * p256()
            == (spec_reg64(s0, REG_R9) as nat) * p64()
                + (spec_reg64(s0, REG_R10) as nat) * p128()
                + (spec_reg64(s0, REG_R11) as nat) * p192()
                + a0 * a0 + a1 * a1 * p128()
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_94 = s0;
    lemma_mem_range_readable_subrange(s_94, sb, 32, (sb + 0u64) as u64, 8);
    // [94] off=359 (0x167) len=4: mov    rdx,QWORD PTR [rsp]
    lemma_decode_mov_rm64_rsp_disp(code, 359, s_94.rip, REG_RDX, 0i8, false);
    let s_95 = lemma_step_mov_rm64(code, code_base, exts[94], s_94, 4usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_94, REG_RSP).wrapping_add((0i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 94, s0, s_94, s_95, 0);
    // [95] off=363 (0x16b) len=5: mulx   rcx,r8,rdx
    lemma_decode_mulx_rr64(code, 363, s_95.rip, REG_RCX, REG_R8, REG_RDX);
    let s_96 = lemma_step_mulx_rm64(code, code_base, exts[95], s_95, 5usize, REG_RCX, REG_R8, RegOrMem::Reg(REG_RDX), spec_reg64(s_95, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, 94, s0, s_95, s_96, 1);
    // [96] off=368 (0x170) len=3: add    r9,rcx
    lemma_decode_alu_rr64(code, 368, s_96.rip, 0x01u8, AluOp::Add, REG_R9, REG_RCX);
    let s_97 = lemma_step_alu_reg_dst(code, code_base, exts[96], s_96, 3usize, AluOp::Add, Width::W64, true, REG_R9, Operand::Reg(REG_RCX), spec_reg64(s_96, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 94, s0, s_96, s_97, 2);
    lemma_mem_range_readable_subrange(s_97, sb, 32, (sb + 8u64) as u64, 8);
    // [97] off=371 (0x173) len=5: mov    rdx,QWORD PTR [rsp+0x8]
    lemma_decode_mov_rm64_rsp_disp(code, 371, s_97.rip, REG_RDX, 8i8, true);
    let s_98 = lemma_step_mov_rm64(code, code_base, exts[97], s_97, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_97, REG_RSP).wrapping_add((8i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 94, s0, s_97, s_98, 3);
    // [98] off=376 (0x178) len=5: mulx   rcx,rdi,rdx
    lemma_decode_mulx_rr64(code, 376, s_98.rip, REG_RCX, REG_RDI, REG_RDX);
    let s_99 = lemma_step_mulx_rm64(code, code_base, exts[98], s_98, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_RDX), spec_reg64(s_98, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, 94, s0, s_98, s_99, 4);
    // [99] off=381 (0x17d) len=3: adc    r10,rdi
    lemma_decode_alu_rr64(code, 381, s_99.rip, 0x11u8, AluOp::Adc, REG_R10, REG_RDI);
    let s_100 = lemma_step_alu_reg_dst(code, code_base, exts[99], s_99, 3usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Reg(REG_RDI), spec_reg64(s_99, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 94, s0, s_99, s_100, 5);
    // [100] off=384 (0x180) len=3: adc    r11,rcx
    lemma_decode_alu_rr64(code, 384, s_100.rip, 0x11u8, AluOp::Adc, REG_R11, REG_RCX);
    let s_101 = lemma_step_alu_reg_dst(code, code_base, exts[100], s_100, 3usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Reg(REG_RCX), spec_reg64(s_100, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 94, s0, s_100, s_101, 6);
    lemma_pow_rels();
    let a0 = spec_read_u64_mem(s0.mem, sb) as nat;
    let a1 = spec_read_u64_mem(s0.mem, (sb + 8u64) as u64) as nat;
    assert((spec_reg64(s_101, REG_R8) as nat)
        + (spec_reg64(s_101, REG_R9) as nat) * p64()
        + (spec_reg64(s_101, REG_R10) as nat) * p128()
        + (spec_reg64(s_101, REG_R11) as nat) * p192()
        + b2n(s_101.flags.cf) * p256()
        == (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192()
            + a0 * a0 + a1 * a1 * p128())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (spec_reg64(s_96, REG_R8) as nat) + (spec_reg64(s_96, REG_RCX) as nat) * p64() == a0 * a0,
            (spec_reg64(s_99, REG_RDI) as nat) + (spec_reg64(s_99, REG_RCX) as nat) * p64() == a1 * a1,
            (spec_reg64(s_97, REG_R9) as nat) + b2n(s_97.flags.cf) * p64() == (spec_reg64(s0, REG_R9) as nat) + (spec_reg64(s_96, REG_RCX) as nat),
            (spec_reg64(s_100, REG_R10) as nat) + b2n(s_100.flags.cf) * p64() == (spec_reg64(s0, REG_R10) as nat) + (spec_reg64(s_99, REG_RDI) as nat) + b2n(s_97.flags.cf),
            (spec_reg64(s_101, REG_R11) as nat) + b2n(s_101.flags.cf) * p64() == (spec_reg64(s0, REG_R11) as nat) + (spec_reg64(s_99, REG_RCX) as nat) + b2n(s_100.flags.cf),
            spec_reg64(s_101, REG_R8) == spec_reg64(s_96, REG_R8),
            spec_reg64(s_101, REG_R9) == spec_reg64(s_97, REG_R9),
            spec_reg64(s_101, REG_R10) == spec_reg64(s_100, REG_R10);
    s_101
}

proof fn lemma_sq_phase3b(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(387u64),
        (spec_reg64(s0, REG_RSP) as nat) + 32 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 32),
    ensures
        spec_exec_n_from(code, code_base, exts, 101, s0, 8) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(419u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        ({
            let rsp = spec_reg64(s0, REG_RSP);
            let a2 = spec_read_u64_mem(s0.mem, (rsp + 16u64) as u64) as nat;
            let a3 = spec_read_u64_mem(s0.mem, (rsp + 24u64) as u64) as nat;
            (spec_reg64(s, REG_R12) as nat)
                + (spec_reg64(s, REG_R13) as nat) * p64()
                + (spec_reg64(s, REG_R14) as nat) * p128()
                + (spec_reg64(s, REG_R15) as nat) * p192()
                + b2n(s.flags.cf) * p256()
            == (spec_reg64(s0, REG_R12) as nat)
                + (spec_reg64(s0, REG_R13) as nat) * p64()
                + (spec_reg64(s0, REG_R14) as nat) * p128()
                + (spec_reg64(s0, REG_R15) as nat) * p192()
                + b2n(s0.flags.cf)
                + a2 * a2 + a3 * a3 * p128()
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_101 = s0;
    lemma_mem_range_readable_subrange(s_101, sb, 32, (sb + 16u64) as u64, 8);
    // [101] off=387 (0x183) len=5: mov    rdx,QWORD PTR [rsp+0x10]
    lemma_decode_mov_rm64_rsp_disp(code, 387, s_101.rip, REG_RDX, 16i8, true);
    let s_102 = lemma_step_mov_rm64(code, code_base, exts[101], s_101, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_101, REG_RSP).wrapping_add((16i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 101, s0, s_101, s_102, 0);
    // [102] off=392 (0x188) len=5: mulx   rcx,rdi,rdx
    lemma_decode_mulx_rr64(code, 392, s_102.rip, REG_RCX, REG_RDI, REG_RDX);
    let s_103 = lemma_step_mulx_rm64(code, code_base, exts[102], s_102, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_RDX), spec_reg64(s_102, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, 101, s0, s_102, s_103, 1);
    // [103] off=397 (0x18d) len=3: adc    r12,rdi
    lemma_decode_alu_rr64(code, 397, s_103.rip, 0x11u8, AluOp::Adc, REG_R12, REG_RDI);
    let s_104 = lemma_step_alu_reg_dst(code, code_base, exts[103], s_103, 3usize, AluOp::Adc, Width::W64, true, REG_R12, Operand::Reg(REG_RDI), spec_reg64(s_103, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 101, s0, s_103, s_104, 2);
    // [104] off=400 (0x190) len=3: adc    r13,rcx
    lemma_decode_alu_rr64(code, 400, s_104.rip, 0x11u8, AluOp::Adc, REG_R13, REG_RCX);
    let s_105 = lemma_step_alu_reg_dst(code, code_base, exts[104], s_104, 3usize, AluOp::Adc, Width::W64, true, REG_R13, Operand::Reg(REG_RCX), spec_reg64(s_104, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 101, s0, s_104, s_105, 3);
    lemma_mem_range_readable_subrange(s_105, sb, 32, (sb + 24u64) as u64, 8);
    // [105] off=403 (0x193) len=5: mov    rdx,QWORD PTR [rsp+0x18]
    lemma_decode_mov_rm64_rsp_disp(code, 403, s_105.rip, REG_RDX, 24i8, true);
    let s_106 = lemma_step_mov_rm64(code, code_base, exts[105], s_105, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_105, REG_RSP).wrapping_add((24i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 101, s0, s_105, s_106, 4);
    // [106] off=408 (0x198) len=5: mulx   rcx,rdi,rdx
    lemma_decode_mulx_rr64(code, 408, s_106.rip, REG_RCX, REG_RDI, REG_RDX);
    let s_107 = lemma_step_mulx_rm64(code, code_base, exts[106], s_106, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_RDX), spec_reg64(s_106, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, 101, s0, s_106, s_107, 5);
    // [107] off=413 (0x19d) len=3: adc    r14,rdi
    lemma_decode_alu_rr64(code, 413, s_107.rip, 0x11u8, AluOp::Adc, REG_R14, REG_RDI);
    let s_108 = lemma_step_alu_reg_dst(code, code_base, exts[107], s_107, 3usize, AluOp::Adc, Width::W64, true, REG_R14, Operand::Reg(REG_RDI), spec_reg64(s_107, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 101, s0, s_107, s_108, 6);
    // [108] off=416 (0x1a0) len=3: adc    r15,rcx
    lemma_decode_alu_rr64(code, 416, s_108.rip, 0x11u8, AluOp::Adc, REG_R15, REG_RCX);
    let s_109 = lemma_step_alu_reg_dst(code, code_base, exts[108], s_108, 3usize, AluOp::Adc, Width::W64, true, REG_R15, Operand::Reg(REG_RCX), spec_reg64(s_108, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 101, s0, s_108, s_109, 7);
    lemma_pow_rels();
    let a2 = spec_read_u64_mem(s0.mem, (sb + 16u64) as u64) as nat;
    let a3 = spec_read_u64_mem(s0.mem, (sb + 24u64) as u64) as nat;
    assert((spec_reg64(s_109, REG_R12) as nat)
        + (spec_reg64(s_109, REG_R13) as nat) * p64()
        + (spec_reg64(s_109, REG_R14) as nat) * p128()
        + (spec_reg64(s_109, REG_R15) as nat) * p192()
        + b2n(s_109.flags.cf) * p256()
        == (spec_reg64(s0, REG_R12) as nat)
            + (spec_reg64(s0, REG_R13) as nat) * p64()
            + (spec_reg64(s0, REG_R14) as nat) * p128()
            + (spec_reg64(s0, REG_R15) as nat) * p192()
            + b2n(s0.flags.cf)
            + a2 * a2 + a3 * a3 * p128())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (spec_reg64(s_103, REG_RDI) as nat) + (spec_reg64(s_103, REG_RCX) as nat) * p64() == a2 * a2,
            (spec_reg64(s_107, REG_RDI) as nat) + (spec_reg64(s_107, REG_RCX) as nat) * p64() == a3 * a3,
            (spec_reg64(s_104, REG_R12) as nat) + b2n(s_104.flags.cf) * p64() == (spec_reg64(s0, REG_R12) as nat) + (spec_reg64(s_103, REG_RDI) as nat) + b2n(s0.flags.cf),
            (spec_reg64(s_105, REG_R13) as nat) + b2n(s_105.flags.cf) * p64() == (spec_reg64(s0, REG_R13) as nat) + (spec_reg64(s_103, REG_RCX) as nat) + b2n(s_104.flags.cf),
            (spec_reg64(s_108, REG_R14) as nat) + b2n(s_108.flags.cf) * p64() == (spec_reg64(s0, REG_R14) as nat) + (spec_reg64(s_107, REG_RDI) as nat) + b2n(s_105.flags.cf),
            (spec_reg64(s_109, REG_R15) as nat) + b2n(s_109.flags.cf) * p64() == (spec_reg64(s0, REG_R15) as nat) + (spec_reg64(s_107, REG_RCX) as nat) + b2n(s_108.flags.cf),
            spec_reg64(s_109, REG_R12) == spec_reg64(s_104, REG_R12),
            spec_reg64(s_109, REG_R13) == spec_reg64(s_105, REG_R13),
            spec_reg64(s_109, REG_R14) == spec_reg64(s_108, REG_R14);
    s_109
}

proof fn lemma_sq_phase4a1(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(419u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 109, s0, 8) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(460u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RDX) == 38u64,
        spec_reg64(s, REG_RAX) == 0u64,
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
    let s_109 = s0;
    // [109] off=419 (0x1a3) len=5: mov    edx,0x26
    lemma_read_u32_le_bytes(code, 420, 0x26u8, 0x00u8, 0x00u8, 0x00u8, 0x26u32);
    lemma_decode_mov_ri32(code, 419, s_109.rip, REG_RDX, 0x26u32);
    let s_110 = lemma_step_mov_ri(code, code_base, exts[109], s_109, 5usize, Width::W32, true, REG_RDX, 0x26u64);
    lemma_exec_snoc(code, code_base, exts, 109, s0, s_109, s_110, 0);
    // [110] off=424 (0x1a8) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 424, s_110.rip, REG_RAX, REG_RAX);
    let s_111 = lemma_step_alu_reg_dst(code, code_base, exts[110], s_110, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_110.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 109, s0, s_110, s_111, 1);
    // [111] off=426 (0x1aa) len=5: mulx   rcx,rdi,r12
    lemma_decode_mulx_rr64(code, 426, s_111.rip, REG_RCX, REG_RDI, REG_R12);
    let s_112 = lemma_step_mulx_rm64(code, code_base, exts[111], s_111, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_R12), spec_reg64(s_111, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 109, s0, s_111, s_112, 2);
    // [112] off=431 (0x1af) len=6: adcx   r8,rdi
    lemma_decode_adcx_rr64(code, 431, s_112.rip, REG_R8, REG_RDI);
    let s_113 = lemma_step_adcx_rr64(code, code_base, exts[112], s_112, 6usize, REG_R8, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 109, s0, s_112, s_113, 3);
    // [113] off=437 (0x1b5) len=6: adox   r9,rcx
    lemma_decode_adox_rr64(code, 437, s_113.rip, REG_R9, REG_RCX);
    let s_114 = lemma_step_adox_rr64(code, code_base, exts[113], s_113, 6usize, REG_R9, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 109, s0, s_113, s_114, 4);
    // [114] off=443 (0x1bb) len=5: mulx   rcx,rdi,r13
    lemma_decode_mulx_rr64(code, 443, s_114.rip, REG_RCX, REG_RDI, REG_R13);
    let s_115 = lemma_step_mulx_rm64(code, code_base, exts[114], s_114, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_R13), spec_reg64(s_114, REG_R13), None);
    lemma_exec_snoc(code, code_base, exts, 109, s0, s_114, s_115, 5);
    // [115] off=448 (0x1c0) len=6: adcx   r9,rdi
    lemma_decode_adcx_rr64(code, 448, s_115.rip, REG_R9, REG_RDI);
    let s_116 = lemma_step_adcx_rr64(code, code_base, exts[115], s_115, 6usize, REG_R9, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 109, s0, s_115, s_116, 6);
    // [116] off=454 (0x1c6) len=6: adox   r10,rcx
    lemma_decode_adox_rr64(code, 454, s_116.rip, REG_R10, REG_RCX);
    let s_117 = lemma_step_adox_rr64(code, code_base, exts[116], s_116, 6usize, REG_R10, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 109, s0, s_116, s_117, 7);
    assert(!s_111.flags.cf && !s_111.flags.of);
    assert(spec_reg64(s_111, REG_RDX) == 38u64);
    assert(spec_reg64(s_114, REG_RDX) == 38u64);
    lemma_pow_rels();
    assert((spec_reg64(s_117, REG_R8) as nat)
        + (spec_reg64(s_117, REG_R9) as nat) * p64()
        + (spec_reg64(s_117, REG_R10) as nat) * p128()
        + b2n(s_117.flags.cf) * p128()
        + b2n(s_117.flags.of) * p192()
        == (spec_reg64(s0, REG_R8) as nat)
            + (spec_reg64(s0, REG_R9) as nat) * p64()
            + (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R12) as nat) * 38nat
            + (spec_reg64(s0, REG_R13) as nat) * 38nat * p64())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(),
            (spec_reg64(s_112, REG_RDI) as nat) + (spec_reg64(s_112, REG_RCX) as nat) * p64() == 38nat * (spec_reg64(s0, REG_R12) as nat),
            (spec_reg64(s_115, REG_RDI) as nat) + (spec_reg64(s_115, REG_RCX) as nat) * p64() == 38nat * (spec_reg64(s0, REG_R13) as nat),
            (spec_reg64(s_113, REG_R8) as nat) + b2n(s_113.flags.cf) * p64() == (spec_reg64(s0, REG_R8) as nat) + (spec_reg64(s_112, REG_RDI) as nat),
            (spec_reg64(s_114, REG_R9) as nat) + b2n(s_114.flags.of) * p64() == (spec_reg64(s0, REG_R9) as nat) + (spec_reg64(s_112, REG_RCX) as nat),
            (spec_reg64(s_116, REG_R9) as nat) + b2n(s_116.flags.cf) * p64() == (spec_reg64(s_114, REG_R9) as nat) + (spec_reg64(s_115, REG_RDI) as nat) + b2n(s_113.flags.cf),
            (spec_reg64(s_117, REG_R10) as nat) + b2n(s_117.flags.of) * p64() == (spec_reg64(s0, REG_R10) as nat) + (spec_reg64(s_115, REG_RCX) as nat) + b2n(s_114.flags.of),
            spec_reg64(s_117, REG_R8) == spec_reg64(s_113, REG_R8),
            spec_reg64(s_117, REG_R9) == spec_reg64(s_116, REG_R9),
            s_117.flags.cf == s_116.flags.cf;
    s_117
}

proof fn lemma_sq_phase4a2(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(460u64),
        spec_reg64(s0, REG_RDX) == 38u64,
        spec_reg64(s0, REG_RAX) == 0u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 117, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(500u64),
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
    let s_117 = s0;
    // [117] off=460 (0x1cc) len=5: mulx   rcx,rdi,r14
    lemma_decode_mulx_rr64(code, 460, s_117.rip, REG_RCX, REG_RDI, REG_R14);
    let s_118 = lemma_step_mulx_rm64(code, code_base, exts[117], s_117, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_R14), spec_reg64(s_117, REG_R14), None);
    lemma_exec_snoc(code, code_base, exts, 117, s0, s_117, s_118, 0);
    // [118] off=465 (0x1d1) len=6: adcx   r10,rdi
    lemma_decode_adcx_rr64(code, 465, s_118.rip, REG_R10, REG_RDI);
    let s_119 = lemma_step_adcx_rr64(code, code_base, exts[118], s_118, 6usize, REG_R10, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 117, s0, s_118, s_119, 1);
    // [119] off=471 (0x1d7) len=6: adox   r11,rcx
    lemma_decode_adox_rr64(code, 471, s_119.rip, REG_R11, REG_RCX);
    let s_120 = lemma_step_adox_rr64(code, code_base, exts[119], s_119, 6usize, REG_R11, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 117, s0, s_119, s_120, 2);
    // [120] off=477 (0x1dd) len=5: mulx   rcx,rdi,r15
    lemma_decode_mulx_rr64(code, 477, s_120.rip, REG_RCX, REG_RDI, REG_R15);
    let s_121 = lemma_step_mulx_rm64(code, code_base, exts[120], s_120, 5usize, REG_RCX, REG_RDI, RegOrMem::Reg(REG_R15), spec_reg64(s_120, REG_R15), None);
    lemma_exec_snoc(code, code_base, exts, 117, s0, s_120, s_121, 3);
    // [121] off=482 (0x1e2) len=6: adcx   r11,rdi
    lemma_decode_adcx_rr64(code, 482, s_121.rip, REG_R11, REG_RDI);
    let s_122 = lemma_step_adcx_rr64(code, code_base, exts[121], s_121, 6usize, REG_R11, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 117, s0, s_121, s_122, 4);
    // [122] off=488 (0x1e8) len=6: adox   rcx,rax
    lemma_decode_adox_rr64(code, 488, s_122.rip, REG_RCX, REG_RAX);
    let s_123 = lemma_step_adox_rr64(code, code_base, exts[122], s_122, 6usize, REG_RCX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 117, s0, s_122, s_123, 5);
    // [123] off=494 (0x1ee) len=6: adcx   rcx,rax
    lemma_decode_adcx_rr64(code, 494, s_123.rip, REG_RCX, REG_RAX);
    let s_124 = lemma_step_adcx_rr64(code, code_base, exts[123], s_123, 6usize, REG_RCX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 117, s0, s_123, s_124, 6);
    lemma_pow_rels();
    assert((spec_reg64(s_124, REG_R10) as nat) * p128()
        + (spec_reg64(s_124, REG_R11) as nat) * p192()
        + (spec_reg64(s_124, REG_RCX) as nat) * p256()
        + b2n(s_124.flags.cf) * p256() * p64()
        == (spec_reg64(s0, REG_R10) as nat) * p128()
            + (spec_reg64(s0, REG_R11) as nat) * p192()
            + b2n(s0.flags.cf) * p128()
            + b2n(s0.flags.of) * p192()
            + (spec_reg64(s0, REG_R14) as nat) * 38nat * p128()
            + (spec_reg64(s0, REG_R15) as nat) * 38nat * p192())
        by (nonlinear_arith)
        requires
            p128() == p64() * p64(), p192() == p64() * p128(), p256() == p64() * p192(),
            (spec_reg64(s_118, REG_RDI) as nat) + (spec_reg64(s_118, REG_RCX) as nat) * p64() == 38nat * (spec_reg64(s0, REG_R14) as nat),
            (spec_reg64(s_121, REG_RDI) as nat) + (spec_reg64(s_121, REG_RCX) as nat) * p64() == 38nat * (spec_reg64(s0, REG_R15) as nat),
            (spec_reg64(s_119, REG_R10) as nat) + b2n(s_119.flags.cf) * p64() == (spec_reg64(s0, REG_R10) as nat) + (spec_reg64(s_118, REG_RDI) as nat) + b2n(s0.flags.cf),
            (spec_reg64(s_120, REG_R11) as nat) + b2n(s_120.flags.of) * p64() == (spec_reg64(s0, REG_R11) as nat) + (spec_reg64(s_118, REG_RCX) as nat) + b2n(s0.flags.of),
            (spec_reg64(s_122, REG_R11) as nat) + b2n(s_122.flags.cf) * p64() == (spec_reg64(s_120, REG_R11) as nat) + (spec_reg64(s_121, REG_RDI) as nat) + b2n(s_119.flags.cf),
            (spec_reg64(s_123, REG_RCX) as nat) + b2n(s_123.flags.of) * p64() == (spec_reg64(s_121, REG_RCX) as nat) + b2n(s_120.flags.of),
            (spec_reg64(s_124, REG_RCX) as nat) + b2n(s_124.flags.cf) * p64() == (spec_reg64(s_123, REG_RCX) as nat) + b2n(s_122.flags.cf),
            spec_reg64(s_124, REG_R10) == spec_reg64(s_119, REG_R10),
            spec_reg64(s_124, REG_R11) == spec_reg64(s_122, REG_R11);
    s_124
}

proof fn lemma_sq_phase4b(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(500u64),
        spec_reg64(s0, REG_RCX) <= 38u64,
    ensures
        spec_exec_n_from(code, code_base, exts, 124, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(534u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
            == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
                + (spec_reg64(s0, REG_RCX) as nat) * 38nat,
{
    let c = spec_reg64(s0, REG_RCX);
    let s_124 = s0;
    // [124] off=500 (0x1f4) len=3: shl    rcx,1
    lemma_decode_shift_ri64(code, 500, s_124.rip, ShiftOp::Shl, 4u8, REG_RCX, 1u8, true);
    let s_125 = lemma_step_shift_imm64(code, code_base, exts[124], s_124, 3usize, ShiftOp::Shl, REG_RCX, 1u8);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_124, s_125, 0);
    // [125] off=503 (0x1f7) len=3: mov    rax,rcx
    lemma_decode_mov_rr64(code, 503, s_125.rip, REG_RAX, REG_RCX);
    let s_126 = lemma_step_mov_rr64(code, code_base, exts[125], s_125, 3usize, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_125, s_126, 1);
    // [126] off=506 (0x1fa) len=3: shl    rcx,1
    lemma_decode_shift_ri64(code, 506, s_126.rip, ShiftOp::Shl, 4u8, REG_RCX, 1u8, true);
    let s_127 = lemma_step_shift_imm64(code, code_base, exts[126], s_126, 3usize, ShiftOp::Shl, REG_RCX, 1u8);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_126, s_127, 2);
    // [127] off=509 (0x1fd) len=3: add    rax,rcx
    lemma_decode_alu_rr64(code, 509, s_127.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    let s_128 = lemma_step_alu_reg_dst(code, code_base, exts[127], s_127, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), spec_reg64(s_127, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_127, s_128, 3);
    // [128] off=512 (0x200) len=4: shl    rcx,0x3
    lemma_decode_shift_ri64(code, 512, s_128.rip, ShiftOp::Shl, 4u8, REG_RCX, 3u8, false);
    let s_129 = lemma_step_shift_imm64(code, code_base, exts[128], s_128, 4usize, ShiftOp::Shl, REG_RCX, 3u8);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_128, s_129, 4);
    // [129] off=516 (0x204) len=3: add    rcx,rax
    lemma_decode_alu_rr64(code, 516, s_129.rip, 0x01u8, AluOp::Add, REG_RCX, REG_RAX);
    let s_130 = lemma_step_alu_reg_dst(code, code_base, exts[129], s_129, 3usize, AluOp::Add, Width::W64, true, REG_RCX, Operand::Reg(REG_RAX), spec_reg64(s_129, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_129, s_130, 5);
    // [130] off=519 (0x207) len=3: add    r8,rcx
    lemma_decode_alu_rr64(code, 519, s_130.rip, 0x01u8, AluOp::Add, REG_R8, REG_RCX);
    let s_131 = lemma_step_alu_reg_dst(code, code_base, exts[130], s_130, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RCX), spec_reg64(s_130, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_130, s_131, 6);
    // [131] off=522 (0x20a) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 522, s_131.rip, REG_R9);
    let s_132 = lemma_step_alu_reg_dst(code, code_base, exts[131], s_131, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_131, s_132, 7);
    // [132] off=526 (0x20e) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 526, s_132.rip, REG_R10);
    let s_133 = lemma_step_alu_reg_dst(code, code_base, exts[132], s_132, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_132, s_133, 8);
    // [133] off=530 (0x212) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 530, s_133.rip, REG_R11);
    let s_134 = lemma_step_alu_reg_dst(code, code_base, exts[133], s_133, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 124, s0, s_133, s_134, 9);
    lemma_mul38_shifts(c);
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        (c as nat) * 38nat,
        spec_reg64(s_131, REG_R8), b2n(s_131.flags.cf),
        spec_reg64(s_132, REG_R9), b2n(s_132.flags.cf),
        spec_reg64(s_133, REG_R10), b2n(s_133.flags.cf),
        spec_reg64(s_134, REG_R11), b2n(s_134.flags.cf),
    );
    s_134
}

proof fn lemma_sq_phase4c(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(534u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 134, s0, 7) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(563u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        val4(spec_reg64(s, REG_R8), spec_reg64(s, REG_R9), spec_reg64(s, REG_R10), spec_reg64(s, REG_R11))
            + (if s.flags.cf { p256() } else { 0nat })
            == val4(spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11))
                + (if s0.flags.cf { 38nat } else { 0nat }),
{
    let s_134 = s0;
    // [134] off=534 (0x216) len=5: mov    eax,0x0
    lemma_read_u32_le_bytes(code, 535, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x0u32);
    lemma_decode_mov_ri32(code, 534, s_134.rip, REG_RAX, 0x0u32);
    let s_135 = lemma_step_mov_ri(code, code_base, exts[134], s_134, 5usize, Width::W32, true, REG_RAX, 0x0u64);
    lemma_exec_snoc(code, code_base, exts, 134, s0, s_134, s_135, 0);
    // [135] off=539 (0x21b) len=5: mov    ecx,0x26
    lemma_read_u32_le_bytes(code, 540, 0x26u8, 0x00u8, 0x00u8, 0x00u8, 0x26u32);
    lemma_decode_mov_ri32(code, 539, s_135.rip, REG_RCX, 0x26u32);
    let s_136 = lemma_step_mov_ri(code, code_base, exts[135], s_135, 5usize, Width::W32, true, REG_RCX, 0x26u64);
    lemma_exec_snoc(code, code_base, exts, 134, s0, s_135, s_136, 1);
    // [136] off=544 (0x220) len=4: cmovb  rax,rcx
    lemma_decode_cmovcc_rr64(code, 544, s_136.rip, 2u8, REG_RAX, REG_RCX);
    let s_137 = lemma_step_cmovcc_rr64(code, code_base, exts[136], s_136, 4usize, 2u8, REG_RAX, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, 134, s0, s_136, s_137, 2);
    // [137] off=548 (0x224) len=3: add    r8,rax
    lemma_decode_alu_rr64(code, 548, s_137.rip, 0x01u8, AluOp::Add, REG_R8, REG_RAX);
    let s_138 = lemma_step_alu_reg_dst(code, code_base, exts[137], s_137, 3usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Reg(REG_RAX), spec_reg64(s_137, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 134, s0, s_137, s_138, 3);
    // [138] off=551 (0x227) len=4: adc    r9,0x0
    lemma_decode_adc_r64_zero(code, 551, s_138.rip, REG_R9);
    let s_139 = lemma_step_alu_reg_dst(code, code_base, exts[138], s_138, 4usize, AluOp::Adc, Width::W64, true, REG_R9, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 134, s0, s_138, s_139, 4);
    // [139] off=555 (0x22b) len=4: adc    r10,0x0
    lemma_decode_adc_r64_zero(code, 555, s_139.rip, REG_R10);
    let s_140 = lemma_step_alu_reg_dst(code, code_base, exts[139], s_139, 4usize, AluOp::Adc, Width::W64, true, REG_R10, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 134, s0, s_139, s_140, 5);
    // [140] off=559 (0x22f) len=4: adc    r11,0x0
    lemma_decode_adc_r64_zero(code, 559, s_140.rip, REG_R11);
    let s_141 = lemma_step_alu_reg_dst(code, code_base, exts[140], s_140, 4usize, AluOp::Adc, Width::W64, true, REG_R11, Operand::Imm(0x0u64), 0x0u64, None);
    lemma_exec_snoc(code, code_base, exts, 134, s0, s_140, s_141, 6);
    assert(s_136.flags == s0.flags);
    assert(spec_reg64(s_137, REG_RAX) == if s0.flags.cf { 38u64 } else { 0u64 });
    lemma_add4_carry_chain(
        spec_reg64(s0, REG_R8), spec_reg64(s0, REG_R9), spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11),
        if s0.flags.cf { 38nat } else { 0nat },
        spec_reg64(s_138, REG_R8), b2n(s_138.flags.cf),
        spec_reg64(s_139, REG_R9), b2n(s_139.flags.cf),
        spec_reg64(s_140, REG_R10), b2n(s_140.flags.cf),
        spec_reg64(s_141, REG_R11), b2n(s_141.flags.cf),
    );
    s_141
}

proof fn lemma_sq_phase5a(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(563u64),
    ensures
        spec_exec_n_from(code, code_base, exts, 141, s0, 17) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(625u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == 0x0007_ffff_ffff_ffffu64,
        spec_reg64(s, REG_R14) == (spec_reg64(s0, REG_R8) & 0x0007_ffff_ffff_ffffu64).wrapping_add(mul(spec_reg64(s0, REG_R11) >> 63u64, 19u64)),
        spec_reg64(s, REG_RSI) == ((spec_reg64(s0, REG_R8) >> 51u64) | (spec_reg64(s0, REG_R9) << 13u64)),
{
    let s_141 = s0;
    // [141] off=563 (0x233) len=10: movabs r12,0x7ffffffffffff
    assert(spec_pack_u64(0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0x07u8, 0x00u8) == 0x7ffffffffffffu64) by (bit_vector);
    lemma_read_u64_le_bytes(code, 565, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0x07u8, 0x00u8, 0x7ffffffffffffu64);
    lemma_decode_mov_abs_ri64(code, 563, s_141.rip, REG_R12, 0x7ffffffffffffu64);
    let s_142 = lemma_step_mov_ri(code, code_base, exts[141], s_141, 10usize, Width::W64, true, REG_R12, 0x7ffffffffffffu64);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_141, s_142, 0);
    // [142] off=573 (0x23d) len=3: mov    r13,r11
    lemma_decode_mov_rr64(code, 573, s_142.rip, REG_R13, REG_R11);
    let s_143 = lemma_step_mov_rr64(code, code_base, exts[142], s_142, 3usize, REG_R13, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_142, s_143, 1);
    // [143] off=576 (0x240) len=4: shr    r13,0x3f
    lemma_decode_shift_ri64(code, 576, s_143.rip, ShiftOp::Shr, 5u8, REG_R13, 63u8, false);
    let s_144 = lemma_step_shift_imm64(code, code_base, exts[143], s_143, 4usize, ShiftOp::Shr, REG_R13, 63u8);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_143, s_144, 2);
    // [144] off=580 (0x244) len=3: mov    rax,r13
    lemma_decode_mov_rr64(code, 580, s_144.rip, REG_RAX, REG_R13);
    let s_145 = lemma_step_mov_rr64(code, code_base, exts[144], s_144, 3usize, REG_RAX, REG_R13);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_144, s_145, 3);
    // [145] off=583 (0x247) len=3: shl    rax,1
    lemma_decode_shift_ri64(code, 583, s_145.rip, ShiftOp::Shl, 4u8, REG_RAX, 1u8, true);
    let s_146 = lemma_step_shift_imm64(code, code_base, exts[145], s_145, 3usize, ShiftOp::Shl, REG_RAX, 1u8);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_145, s_146, 4);
    // [146] off=586 (0x24a) len=3: mov    rcx,rax
    lemma_decode_mov_rr64(code, 586, s_146.rip, REG_RCX, REG_RAX);
    let s_147 = lemma_step_mov_rr64(code, code_base, exts[146], s_146, 3usize, REG_RCX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_146, s_147, 5);
    // [147] off=589 (0x24d) len=4: shl    rax,0x3
    lemma_decode_shift_ri64(code, 589, s_147.rip, ShiftOp::Shl, 4u8, REG_RAX, 3u8, false);
    let s_148 = lemma_step_shift_imm64(code, code_base, exts[147], s_147, 4usize, ShiftOp::Shl, REG_RAX, 3u8);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_147, s_148, 6);
    // [148] off=593 (0x251) len=3: add    rax,rcx
    lemma_decode_alu_rr64(code, 593, s_148.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RCX);
    let s_149 = lemma_step_alu_reg_dst(code, code_base, exts[148], s_148, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RCX), spec_reg64(s_148, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_148, s_149, 7);
    // [149] off=596 (0x254) len=3: add    rax,r13
    lemma_decode_alu_rr64(code, 596, s_149.rip, 0x01u8, AluOp::Add, REG_RAX, REG_R13);
    let s_150 = lemma_step_alu_reg_dst(code, code_base, exts[149], s_149, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_R13), spec_reg64(s_149, REG_R13), None);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_149, s_150, 8);
    // [150] off=599 (0x257) len=3: mov    r14,r8
    lemma_decode_mov_rr64(code, 599, s_150.rip, REG_R14, REG_R8);
    let s_151 = lemma_step_mov_rr64(code, code_base, exts[150], s_150, 3usize, REG_R14, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_150, s_151, 9);
    // [151] off=602 (0x25a) len=3: and    r14,r12
    lemma_decode_alu_rr64(code, 602, s_151.rip, 0x21u8, AluOp::And, REG_R14, REG_R12);
    let s_152 = lemma_step_alu_reg_dst(code, code_base, exts[151], s_151, 3usize, AluOp::And, Width::W64, true, REG_R14, Operand::Reg(REG_R12), spec_reg64(s_151, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_151, s_152, 10);
    // [152] off=605 (0x25d) len=3: add    r14,rax
    lemma_decode_alu_rr64(code, 605, s_152.rip, 0x01u8, AluOp::Add, REG_R14, REG_RAX);
    let s_153 = lemma_step_alu_reg_dst(code, code_base, exts[152], s_152, 3usize, AluOp::Add, Width::W64, true, REG_R14, Operand::Reg(REG_RAX), spec_reg64(s_152, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_152, s_153, 11);
    // [153] off=608 (0x260) len=3: mov    rsi,r8
    lemma_decode_mov_rr64(code, 608, s_153.rip, REG_RSI, REG_R8);
    let s_154 = lemma_step_mov_rr64(code, code_base, exts[153], s_153, 3usize, REG_RSI, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_153, s_154, 12);
    // [154] off=611 (0x263) len=4: shr    rsi,0x33
    lemma_decode_shift_ri64(code, 611, s_154.rip, ShiftOp::Shr, 5u8, REG_RSI, 51u8, false);
    let s_155 = lemma_step_shift_imm64(code, code_base, exts[154], s_154, 4usize, ShiftOp::Shr, REG_RSI, 51u8);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_154, s_155, 13);
    // [155] off=615 (0x267) len=3: mov    rdi,r9
    lemma_decode_mov_rr64(code, 615, s_155.rip, REG_RDI, REG_R9);
    let s_156 = lemma_step_mov_rr64(code, code_base, exts[155], s_155, 3usize, REG_RDI, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_155, s_156, 14);
    // [156] off=618 (0x26a) len=4: shl    rdi,0xd
    lemma_decode_shift_ri64(code, 618, s_156.rip, ShiftOp::Shl, 4u8, REG_RDI, 13u8, false);
    let s_157 = lemma_step_shift_imm64(code, code_base, exts[156], s_156, 4usize, ShiftOp::Shl, REG_RDI, 13u8);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_156, s_157, 15);
    // [157] off=622 (0x26e) len=3: or     rsi,rdi
    lemma_decode_alu_rr64(code, 622, s_157.rip, 0x09u8, AluOp::Or, REG_RSI, REG_RDI);
    let s_158 = lemma_step_alu_reg_dst(code, code_base, exts[157], s_157, 3usize, AluOp::Or, Width::W64, true, REG_RSI, Operand::Reg(REG_RDI), spec_reg64(s_157, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 141, s0, s_157, s_158, 16);
    let r11 = spec_reg64(s0, REG_R11);
    let b255 = r11 >> 63u64;
    assert(b255 <= 1u64) by (bit_vector)
        requires b255 == (r11 >> 63u64);
    lemma_mul19_shifts(b255);
    s_158
}

proof fn lemma_sq_phase5b(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(625u64),
        (spec_reg64(s0, REG_RSP) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 40),
        spec_reg64(s0, REG_R12) == 0x0007_ffff_ffff_ffffu64,
    ensures
        spec_exec_n_from(code, code_base, exts, 158, s0, 16) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(680u64),
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_RSI) == (spec_reg64(s0, REG_RSI) & 0x0007_ffff_ffff_ffffu64),
        spec_reg64(s, REG_RBX) == (((spec_reg64(s0, REG_R9) >> 38u64) | (spec_reg64(s0, REG_R10) << 26u64)) & 0x0007_ffff_ffff_ffffu64),
        spec_reg64(s, REG_RBP) == (((spec_reg64(s0, REG_R10) >> 25u64) | (spec_reg64(s0, REG_R11) << 39u64)) & 0x0007_ffff_ffff_ffffu64),
        spec_reg64(s, REG_R11) == ((spec_reg64(s0, REG_R11) >> 12u64) & 0x0007_ffff_ffff_ffffu64),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 32u64) as u64),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_158 = s0;
    // [158] off=625 (0x271) len=3: and    rsi,r12
    lemma_decode_alu_rr64(code, 625, s_158.rip, 0x21u8, AluOp::And, REG_RSI, REG_R12);
    let s_159 = lemma_step_alu_reg_dst(code, code_base, exts[158], s_158, 3usize, AluOp::And, Width::W64, true, REG_RSI, Operand::Reg(REG_R12), spec_reg64(s_158, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_158, s_159, 0);
    // [159] off=628 (0x274) len=3: mov    rbx,r9
    lemma_decode_mov_rr64(code, 628, s_159.rip, REG_RBX, REG_R9);
    let s_160 = lemma_step_mov_rr64(code, code_base, exts[159], s_159, 3usize, REG_RBX, REG_R9);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_159, s_160, 1);
    // [160] off=631 (0x277) len=4: shr    rbx,0x26
    lemma_decode_shift_ri64(code, 631, s_160.rip, ShiftOp::Shr, 5u8, REG_RBX, 38u8, false);
    let s_161 = lemma_step_shift_imm64(code, code_base, exts[160], s_160, 4usize, ShiftOp::Shr, REG_RBX, 38u8);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_160, s_161, 2);
    // [161] off=635 (0x27b) len=3: mov    rdi,r10
    lemma_decode_mov_rr64(code, 635, s_161.rip, REG_RDI, REG_R10);
    let s_162 = lemma_step_mov_rr64(code, code_base, exts[161], s_161, 3usize, REG_RDI, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_161, s_162, 3);
    // [162] off=638 (0x27e) len=4: shl    rdi,0x1a
    lemma_decode_shift_ri64(code, 638, s_162.rip, ShiftOp::Shl, 4u8, REG_RDI, 26u8, false);
    let s_163 = lemma_step_shift_imm64(code, code_base, exts[162], s_162, 4usize, ShiftOp::Shl, REG_RDI, 26u8);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_162, s_163, 4);
    // [163] off=642 (0x282) len=3: or     rbx,rdi
    lemma_decode_alu_rr64(code, 642, s_163.rip, 0x09u8, AluOp::Or, REG_RBX, REG_RDI);
    let s_164 = lemma_step_alu_reg_dst(code, code_base, exts[163], s_163, 3usize, AluOp::Or, Width::W64, true, REG_RBX, Operand::Reg(REG_RDI), spec_reg64(s_163, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_163, s_164, 5);
    // [164] off=645 (0x285) len=3: and    rbx,r12
    lemma_decode_alu_rr64(code, 645, s_164.rip, 0x21u8, AluOp::And, REG_RBX, REG_R12);
    let s_165 = lemma_step_alu_reg_dst(code, code_base, exts[164], s_164, 3usize, AluOp::And, Width::W64, true, REG_RBX, Operand::Reg(REG_R12), spec_reg64(s_164, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_164, s_165, 6);
    // [165] off=648 (0x288) len=3: mov    rbp,r10
    lemma_decode_mov_rr64(code, 648, s_165.rip, REG_RBP, REG_R10);
    let s_166 = lemma_step_mov_rr64(code, code_base, exts[165], s_165, 3usize, REG_RBP, REG_R10);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_165, s_166, 7);
    // [166] off=651 (0x28b) len=4: shr    rbp,0x19
    lemma_decode_shift_ri64(code, 651, s_166.rip, ShiftOp::Shr, 5u8, REG_RBP, 25u8, false);
    let s_167 = lemma_step_shift_imm64(code, code_base, exts[166], s_166, 4usize, ShiftOp::Shr, REG_RBP, 25u8);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_166, s_167, 8);
    // [167] off=655 (0x28f) len=3: mov    rdi,r11
    lemma_decode_mov_rr64(code, 655, s_167.rip, REG_RDI, REG_R11);
    let s_168 = lemma_step_mov_rr64(code, code_base, exts[167], s_167, 3usize, REG_RDI, REG_R11);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_167, s_168, 9);
    // [168] off=658 (0x292) len=4: shl    rdi,0x27
    lemma_decode_shift_ri64(code, 658, s_168.rip, ShiftOp::Shl, 4u8, REG_RDI, 39u8, false);
    let s_169 = lemma_step_shift_imm64(code, code_base, exts[168], s_168, 4usize, ShiftOp::Shl, REG_RDI, 39u8);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_168, s_169, 10);
    // [169] off=662 (0x296) len=3: or     rbp,rdi
    lemma_decode_alu_rr64(code, 662, s_169.rip, 0x09u8, AluOp::Or, REG_RBP, REG_RDI);
    let s_170 = lemma_step_alu_reg_dst(code, code_base, exts[169], s_169, 3usize, AluOp::Or, Width::W64, true, REG_RBP, Operand::Reg(REG_RDI), spec_reg64(s_169, REG_RDI), None);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_169, s_170, 11);
    // [170] off=665 (0x299) len=3: and    rbp,r12
    lemma_decode_alu_rr64(code, 665, s_170.rip, 0x21u8, AluOp::And, REG_RBP, REG_R12);
    let s_171 = lemma_step_alu_reg_dst(code, code_base, exts[170], s_170, 3usize, AluOp::And, Width::W64, true, REG_RBP, Operand::Reg(REG_R12), spec_reg64(s_170, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_170, s_171, 12);
    // [171] off=668 (0x29c) len=4: shr    r11,0xc
    lemma_decode_shift_ri64(code, 668, s_171.rip, ShiftOp::Shr, 5u8, REG_R11, 12u8, false);
    let s_172 = lemma_step_shift_imm64(code, code_base, exts[171], s_171, 4usize, ShiftOp::Shr, REG_R11, 12u8);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_171, s_172, 13);
    // [172] off=672 (0x2a0) len=3: and    r11,r12
    lemma_decode_alu_rr64(code, 672, s_172.rip, 0x21u8, AluOp::And, REG_R11, REG_R12);
    let s_173 = lemma_step_alu_reg_dst(code, code_base, exts[172], s_172, 3usize, AluOp::And, Width::W64, true, REG_R11, Operand::Reg(REG_R12), spec_reg64(s_172, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_172, s_173, 14);
    lemma_mem_range_readable_subrange(s_173, sb, 40, (sb + 32u64) as u64, 8);
    // [173] off=675 (0x2a3) len=5: mov    rdx,QWORD PTR [rsp+0x20]
    lemma_decode_mov_rm64_rsp_disp(code, 675, s_173.rip, REG_RDX, 32i8, true);
    let s_174 = lemma_step_mov_rm64(code, code_base, exts[173], s_173, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_173, REG_RSP).wrapping_add((32i64) as u64));
    lemma_exec_snoc(code, code_base, exts, 158, s0, s_173, s_174, 15);
    s_174
}

proof fn lemma_sq_phase6a(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    out_ptr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(680u64),
        spec_reg64(s0, REG_RDX) == out_ptr,
        spec_mem_range_writable(s0, out_ptr, 40),
    ensures
        spec_exec_n_from(code, code_base, exts, 174, s0, 5) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(699u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_read_u64_array_5(s.mem, out_ptr) == [
            spec_reg64(s0, REG_R14), spec_reg64(s0, REG_RSI), spec_reg64(s0, REG_RBX),
            spec_reg64(s0, REG_RBP), spec_reg64(s0, REG_R11),
        ],
        spec_mem_eq_outside(s0.mem, s.mem, out_ptr, 40),
{
    let s_174 = s0;
    lemma_mem_range_writable_subrange(s_174, out_ptr, 40, (out_ptr + 0u64) as u64, 8);
    // [174] off=680 (0x2a8) len=3: mov    QWORD PTR [rdx],r14
    lemma_decode_mov_mr64_base_disp(code, 680, s_174.rip, REG_RDX, 0i8, REG_R14, false);
    let s_175 = lemma_step_mov_mr64(code, code_base, exts[174], s_174, 3usize, MemAddr { base: Some(REG_RDX), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_174, REG_RDX).wrapping_add((0i64) as u64), REG_R14);
    lemma_exec_snoc(code, code_base, exts, 174, s0, s_174, s_175, 0);
    lemma_mem_eq_outside_write_u64(s_174.mem, (out_ptr + 0u64) as u64, spec_reg64(s_174, REG_R14), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_174.mem, s_175.mem, out_ptr, 40);
    lemma_mem_range_writable_subrange(s_175, out_ptr, 40, (out_ptr + 8u64) as u64, 8);
    // [175] off=683 (0x2ab) len=4: mov    QWORD PTR [rdx+0x8],rsi
    lemma_decode_mov_mr64_base_disp(code, 683, s_175.rip, REG_RDX, 8i8, REG_RSI, true);
    let s_176 = lemma_step_mov_mr64(code, code_base, exts[175], s_175, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_175, REG_RDX).wrapping_add((8i64) as u64), REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 174, s0, s_175, s_176, 1);
    lemma_mem_eq_outside_write_u64(s_175.mem, (out_ptr + 8u64) as u64, spec_reg64(s_175, REG_RSI), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_175.mem, s_176.mem, out_ptr, 40);
    lemma_mem_range_writable_subrange(s_176, out_ptr, 40, (out_ptr + 16u64) as u64, 8);
    // [176] off=687 (0x2af) len=4: mov    QWORD PTR [rdx+0x10],rbx
    lemma_decode_mov_mr64_base_disp(code, 687, s_176.rip, REG_RDX, 16i8, REG_RBX, true);
    let s_177 = lemma_step_mov_mr64(code, code_base, exts[176], s_176, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_176, REG_RDX).wrapping_add((16i64) as u64), REG_RBX);
    lemma_exec_snoc(code, code_base, exts, 174, s0, s_176, s_177, 2);
    lemma_mem_eq_outside_write_u64(s_176.mem, (out_ptr + 16u64) as u64, spec_reg64(s_176, REG_RBX), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_176.mem, s_177.mem, out_ptr, 40);
    lemma_mem_range_writable_subrange(s_177, out_ptr, 40, (out_ptr + 24u64) as u64, 8);
    // [177] off=691 (0x2b3) len=4: mov    QWORD PTR [rdx+0x18],rbp
    lemma_decode_mov_mr64_base_disp(code, 691, s_177.rip, REG_RDX, 24i8, REG_RBP, true);
    let s_178 = lemma_step_mov_mr64(code, code_base, exts[177], s_177, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_177, REG_RDX).wrapping_add((24i64) as u64), REG_RBP);
    lemma_exec_snoc(code, code_base, exts, 174, s0, s_177, s_178, 3);
    lemma_mem_eq_outside_write_u64(s_177.mem, (out_ptr + 24u64) as u64, spec_reg64(s_177, REG_RBP), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_177.mem, s_178.mem, out_ptr, 40);
    lemma_mem_range_writable_subrange(s_178, out_ptr, 40, (out_ptr + 32u64) as u64, 8);
    // [178] off=695 (0x2b7) len=4: mov    QWORD PTR [rdx+0x20],r11
    lemma_decode_mov_mr64_base_disp(code, 695, s_178.rip, REG_RDX, 32i8, REG_R11, true);
    let s_179 = lemma_step_mov_mr64(code, code_base, exts[178], s_178, 4usize, MemAddr { base: Some(REG_RDX), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_178, REG_RDX).wrapping_add((32i64) as u64), REG_R11);
    lemma_exec_snoc(code, code_base, exts, 174, s0, s_178, s_179, 4);
    lemma_mem_eq_outside_write_u64(s_178.mem, (out_ptr + 32u64) as u64, spec_reg64(s_178, REG_R11), out_ptr, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_178.mem, s_179.mem, out_ptr, 40);
    lemma_read_write_mem64_same(s_174.mem, out_ptr, spec_reg64(s0, REG_R14));
    lemma_read_write_mem64_disjoint(s_175.mem, (out_ptr + 8u64) as u64, out_ptr, spec_reg64(s0, REG_RSI));
    lemma_read_write_mem64_disjoint(s_176.mem, (out_ptr + 16u64) as u64, out_ptr, spec_reg64(s0, REG_RBX));
    lemma_read_write_mem64_disjoint(s_177.mem, (out_ptr + 24u64) as u64, out_ptr, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_178.mem, (out_ptr + 32u64) as u64, out_ptr, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_175.mem, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_RSI));
    lemma_read_write_mem64_disjoint(s_176.mem, (out_ptr + 16u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_RBX));
    lemma_read_write_mem64_disjoint(s_177.mem, (out_ptr + 24u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_178.mem, (out_ptr + 32u64) as u64, (out_ptr + 8u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_176.mem, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_RBX));
    lemma_read_write_mem64_disjoint(s_177.mem, (out_ptr + 24u64) as u64, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_178.mem, (out_ptr + 32u64) as u64, (out_ptr + 16u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_177.mem, (out_ptr + 24u64) as u64, spec_reg64(s0, REG_RBP));
    lemma_read_write_mem64_disjoint(s_178.mem, (out_ptr + 32u64) as u64, (out_ptr + 24u64) as u64, spec_reg64(s0, REG_R11));
    lemma_read_write_mem64_same(s_178.mem, (out_ptr + 32u64) as u64, spec_reg64(s0, REG_R11));
    s_179
}

proof fn lemma_sq_phase6b(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(699u64),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RSP), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, 179, s0, 6) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.rip == code_base.wrapping_add(725u64),
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_mem_zeroed(s.mem, spec_reg64(s0, REG_RSP), 40),
        spec_mem_eq_outside(s0.mem, s.mem, spec_reg64(s0, REG_RSP), 40),
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_179 = s0;
    // [179] off=699 (0x2bb) len=2: xor    eax,eax
    lemma_decode_xor_rr32(code, 699, s_179.rip, REG_RAX, REG_RAX);
    let s_180 = lemma_step_alu_reg_dst(code, code_base, exts[179], s_179, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_179.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 179, s0, s_179, s_180, 0);
    lemma_mem_range_writable_subrange(s_180, sb, 40, (sb + 0u64) as u64, 8);
    // [180] off=701 (0x2bd) len=4: mov    QWORD PTR [rsp],rax
    lemma_decode_mov_mr64_rsp_disp(code, 701, s_180.rip, 0i8, REG_RAX, false);
    let s_181 = lemma_step_mov_mr64(code, code_base, exts[180], s_180, 4usize, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, spec_reg64(s_180, REG_RSP).wrapping_add((0i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 179, s0, s_180, s_181, 1);
    lemma_mem_eq_outside_write_u64(s_180.mem, (sb + 0u64) as u64, spec_reg64(s_180, REG_RAX), sb, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_180.mem, s_181.mem, sb, 40);
    lemma_mem_range_writable_subrange(s_181, sb, 40, (sb + 8u64) as u64, 8);
    // [181] off=705 (0x2c1) len=5: mov    QWORD PTR [rsp+0x8],rax
    lemma_decode_mov_mr64_rsp_disp(code, 705, s_181.rip, 8i8, REG_RAX, true);
    let s_182 = lemma_step_mov_mr64(code, code_base, exts[181], s_181, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, spec_reg64(s_181, REG_RSP).wrapping_add((8i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 179, s0, s_181, s_182, 2);
    lemma_mem_eq_outside_write_u64(s_181.mem, (sb + 8u64) as u64, spec_reg64(s_181, REG_RAX), sb, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_181.mem, s_182.mem, sb, 40);
    lemma_mem_range_writable_subrange(s_182, sb, 40, (sb + 16u64) as u64, 8);
    // [182] off=710 (0x2c6) len=5: mov    QWORD PTR [rsp+0x10],rax
    lemma_decode_mov_mr64_rsp_disp(code, 710, s_182.rip, 16i8, REG_RAX, true);
    let s_183 = lemma_step_mov_mr64(code, code_base, exts[182], s_182, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, spec_reg64(s_182, REG_RSP).wrapping_add((16i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 179, s0, s_182, s_183, 3);
    lemma_mem_eq_outside_write_u64(s_182.mem, (sb + 16u64) as u64, spec_reg64(s_182, REG_RAX), sb, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_182.mem, s_183.mem, sb, 40);
    lemma_mem_range_writable_subrange(s_183, sb, 40, (sb + 24u64) as u64, 8);
    // [183] off=715 (0x2cb) len=5: mov    QWORD PTR [rsp+0x18],rax
    lemma_decode_mov_mr64_rsp_disp(code, 715, s_183.rip, 24i8, REG_RAX, true);
    let s_184 = lemma_step_mov_mr64(code, code_base, exts[183], s_183, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }, spec_reg64(s_183, REG_RSP).wrapping_add((24i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 179, s0, s_183, s_184, 4);
    lemma_mem_eq_outside_write_u64(s_183.mem, (sb + 24u64) as u64, spec_reg64(s_183, REG_RAX), sb, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_183.mem, s_184.mem, sb, 40);
    lemma_mem_range_writable_subrange(s_184, sb, 40, (sb + 32u64) as u64, 8);
    // [184] off=720 (0x2d0) len=5: mov    QWORD PTR [rsp+0x20],rax
    lemma_decode_mov_mr64_rsp_disp(code, 720, s_184.rip, 32i8, REG_RAX, true);
    let s_185 = lemma_step_mov_mr64(code, code_base, exts[184], s_184, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }, spec_reg64(s_184, REG_RSP).wrapping_add((32i64) as u64), REG_RAX);
    lemma_exec_snoc(code, code_base, exts, 179, s0, s_184, s_185, 5);
    lemma_mem_eq_outside_write_u64(s_184.mem, (sb + 32u64) as u64, spec_reg64(s_184, REG_RAX), sb, 40);
    lemma_mem_eq_outside_trans(s0.mem, s_184.mem, s_185.mem, sb, 40);
    assert(spec_mem_zeroed(s_185.mem, sb, 40)) by {
        assert forall|k: nat| k < 40 implies #[trigger] s_185.mem[((sb as nat) + k) as u64] == 0u8 by {
            lemma_extract_byte_zero((k % 8) as int);
        };
    };
    s_185
}

proof fn lemma_sq_phase6c(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(725u64),
        (spec_reg64(s0, REG_RSP) as nat) + 112 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40u64) as u64, 72),
    ensures
        spec_exec_n_from(code, code_base, exts, 185, s0, 10) == Some(s),
        s.regs.len() == 128,
        s.ymm == s0.ymm,
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_add(112u64),
        s.rip == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 104u64) as u64),
        spec_reg64(s, REG_R15) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64),
        spec_reg64(s, REG_R14) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 48u64) as u64),
        spec_reg64(s, REG_R13) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 56u64) as u64),
        spec_reg64(s, REG_R12) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 64u64) as u64),
        spec_reg64(s, REG_RSI) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 72u64) as u64),
        spec_reg64(s, REG_RDI) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 80u64) as u64),
        spec_reg64(s, REG_RBP) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 88u64) as u64),
        spec_reg64(s, REG_RBX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 96u64) as u64),
{
    let sb = spec_reg64(s0, REG_RSP);
    let saved_base = (sb + 40u64) as u64;
    let s_185 = s0;
    lemma_decode_addsub_r64_imm8(code, 725, s_185.rip, 0u8, AluOp::Add, REG_RSP, 0x28u8);
    let s_186 = lemma_step_alu_reg_dst(code, code_base, exts[185], s_185, 4usize, AluOp::Add, Width::W64, true, REG_RSP, Operand::Imm(0x28u64), 0x28u64, None);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_185, s_186, 0);
    assert(!s_186.flags.cf);
    assert(spec_reg64(s_186, REG_RSP) == saved_base);
    lemma_mem_range_readable_subrange(s_186, saved_base, 72, spec_reg64(s_186, REG_RSP), 8);
    // [186] off=729 (0x2d9) len=2: pop    r15
    lemma_decode_pop_r64(code, 729, s_186.rip, REG_R15);
    let s_187 = lemma_step_pop_reg(code, code_base, exts[186], s_186, 2usize, REG_R15);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_186, s_187, 1);
    lemma_mem_range_readable_subrange(s_187, saved_base, 72, spec_reg64(s_187, REG_RSP), 8);
    // [187] off=731 (0x2db) len=2: pop    r14
    lemma_decode_pop_r64(code, 731, s_187.rip, REG_R14);
    let s_188 = lemma_step_pop_reg(code, code_base, exts[187], s_187, 2usize, REG_R14);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_187, s_188, 2);
    lemma_mem_range_readable_subrange(s_188, saved_base, 72, spec_reg64(s_188, REG_RSP), 8);
    // [188] off=733 (0x2dd) len=2: pop    r13
    lemma_decode_pop_r64(code, 733, s_188.rip, REG_R13);
    let s_189 = lemma_step_pop_reg(code, code_base, exts[188], s_188, 2usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_188, s_189, 3);
    lemma_mem_range_readable_subrange(s_189, saved_base, 72, spec_reg64(s_189, REG_RSP), 8);
    // [189] off=735 (0x2df) len=2: pop    r12
    lemma_decode_pop_r64(code, 735, s_189.rip, REG_R12);
    let s_190 = lemma_step_pop_reg(code, code_base, exts[189], s_189, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_189, s_190, 4);
    lemma_mem_range_readable_subrange(s_190, saved_base, 72, spec_reg64(s_190, REG_RSP), 8);
    // [190] off=737 (0x2e1) len=1: pop    rsi
    lemma_decode_pop_r64(code, 737, s_190.rip, REG_RSI);
    let s_191 = lemma_step_pop_reg(code, code_base, exts[190], s_190, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_190, s_191, 5);
    lemma_mem_range_readable_subrange(s_191, saved_base, 72, spec_reg64(s_191, REG_RSP), 8);
    // [191] off=738 (0x2e2) len=1: pop    rdi
    lemma_decode_pop_r64(code, 738, s_191.rip, REG_RDI);
    let s_192 = lemma_step_pop_reg(code, code_base, exts[191], s_191, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_191, s_192, 6);
    lemma_mem_range_readable_subrange(s_192, saved_base, 72, spec_reg64(s_192, REG_RSP), 8);
    // [192] off=739 (0x2e3) len=1: pop    rbp
    lemma_decode_pop_r64(code, 739, s_192.rip, REG_RBP);
    let s_193 = lemma_step_pop_reg(code, code_base, exts[192], s_192, 1usize, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_192, s_193, 7);
    lemma_mem_range_readable_subrange(s_193, saved_base, 72, spec_reg64(s_193, REG_RSP), 8);
    // [193] off=740 (0x2e4) len=1: pop    rbx
    lemma_decode_pop_r64(code, 740, s_193.rip, REG_RBX);
    let s_194 = lemma_step_pop_reg(code, code_base, exts[193], s_193, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_193, s_194, 8);
    lemma_mem_range_readable_subrange(s_194, saved_base, 72, spec_reg64(s_194, REG_RSP), 8);
    // [194] off=741 (0x2e5) len=1: ret
    lemma_decode_ret(code, 741, s_194.rip);
    let s_195 = lemma_step_ret(code, code_base, exts[194], s_194, 1usize);
    lemma_exec_snoc(code, code_base, exts, 185, s0, s_194, s_195, 9);
    s_195
}

#[verifier::rlimit(40)]
proof fn lemma_sq_stage_pack(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
) -> (s2: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        spec_win64_entry(s0, code_base, ret_addr, 104),
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 40, (spec_reg64(s0, REG_RSP) - 104u64) as u64, 104),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX)), FE_LIMB_MAX),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 57) == Some(s2),
        s2.regs.len() == 128,
        s2.ymm == s0.ymm,
        s2.rip == code_base.wrapping_add(197u64),
        spec_perms_eq(s0, s2),
        spec_reg64(s2, REG_RSP) == (spec_reg64(s0, REG_RSP) - 104u64) as u64,
        spec_mem_eq_outside(s0.mem, s2.mem, (spec_reg64(s0, REG_RSP) - 104u64) as u64, 104),
        ({
            let rsp0 = spec_reg64(s0, REG_RSP);
            let sb = (rsp0 - 104u64) as u64;
            spec_read_u64_mem(s2.mem, (sb + 32u64) as u64) == spec_reg64(s0, REG_RDX)
                && spec_read_u64_mem(s2.mem, (sb + 40u64) as u64) == spec_reg64(s0, REG_R15)
                && spec_read_u64_mem(s2.mem, (sb + 48u64) as u64) == spec_reg64(s0, REG_R14)
                && spec_read_u64_mem(s2.mem, (sb + 56u64) as u64) == spec_reg64(s0, REG_R13)
                && spec_read_u64_mem(s2.mem, (sb + 64u64) as u64) == spec_reg64(s0, REG_R12)
                && spec_read_u64_mem(s2.mem, (sb + 72u64) as u64) == spec_reg64(s0, REG_RSI)
                && spec_read_u64_mem(s2.mem, (sb + 80u64) as u64) == spec_reg64(s0, REG_RDI)
                && spec_read_u64_mem(s2.mem, (sb + 88u64) as u64) == spec_reg64(s0, REG_RBP)
                && spec_read_u64_mem(s2.mem, (sb + 96u64) as u64) == spec_reg64(s0, REG_RBX)
                && spec_read_u64_mem(s2.mem, (sb + 104u64) as u64) == ret_addr
                && (val4(
                    spec_read_u64_mem(s2.mem, sb),
                    spec_read_u64_mem(s2.mem, (sb + 8u64) as u64),
                    spec_read_u64_mem(s2.mem, (sb + 16u64) as u64),
                    spec_read_u64_mem(s2.mem, (sb + 24u64) as u64),
                ) as int) % prime_25519()
                    == spec_fe_val(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX))) % prime_25519()
        }),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 104u64) as u64;
    let a_ptr = spec_reg64(s0, REG_RCX);
    let a = spec_read_u64_array_5(s0.mem, a_ptr);

    lemma_mem_range_writable_subrange(s0, sb, 104, (rsp0 - 32u64) as u64, 32);
    let s0a = lemma_sq_phase0a(code, code_base, exts, s0);
    lemma_mem_range_writable_subrange(s0a, sb, 104, (rsp0 - 64u64) as u64, 32);
    let s0b = lemma_sq_phase0b(code, code_base, exts, s0a);
    lemma_exec_seq(code, code_base, exts, 0, s0, s0a, s0b, 4, 4);
    lemma_mem_range_writable_subrange(s0b, sb, 104, sb, 40);
    let s1 = lemma_sq_phase0c(code, code_base, exts, s0b);
    lemma_exec_seq(code, code_base, exts, 0, s0, s0b, s1, 8, 3);
    lemma_mem_eq_outside_mono(s0.mem, s0a.mem, (rsp0 - 32u64) as u64, 32, sb, 104);
    lemma_mem_eq_outside_mono(s0a.mem, s0b.mem, (rsp0 - 64u64) as u64, 32, sb, 104);
    lemma_mem_eq_outside_mono(s0b.mem, s1.mem, sb, 40, sb, 104);
    lemma_mem_eq_outside_trans(s0.mem, s0a.mem, s0b.mem, sb, 104);
    lemma_mem_eq_outside_trans(s0.mem, s0b.mem, s1.mem, sb, 104);

    lemma_mem_range_readable_subrange(s1, a_ptr, 40, a_ptr, 40);
    assert(spec_read_u64_array_5(s1.mem, a_ptr) == a);
    let s1a = lemma_sq_phase1a(code, code_base, exts, s1);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1, s1a, 11, 25);
    assert(spec_fe_val(&a) < 3 * (p256() as int));
    assert(spec_reg64(s1a, REG_R12) <= 2u64);
    let s1b1 = lemma_sq_phase1b1(code, code_base, exts, s1a);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1a, s1b1, 36, 10);
    let s1b2 = lemma_sq_phase1b2(code, code_base, exts, s1b1);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1b1, s1b2, 46, 7);
    lemma_mem_range_writable_subrange(s1b2, sb, 104, sb, 32);
    let s2 = lemma_sq_phase1b3(code, code_base, exts, s1b2);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1b2, s2, 53, 4);
    lemma_mem_eq_outside_mono(s1.mem, s2.mem, sb, 32, sb, 104);
    lemma_mem_eq_outside_trans(s0.mem, s1.mem, s2.mem, sb, 104);
    lemma_pack_5x51_math(
        a,
        spec_reg64(s1a, REG_R8), spec_reg64(s1a, REG_R9), spec_reg64(s1a, REG_R10), spec_reg64(s1a, REG_R11), spec_reg64(s1a, REG_R12),
        spec_reg64(s1b1, REG_R8), spec_reg64(s1b1, REG_R9), spec_reg64(s1b1, REG_R10), spec_reg64(s1b1, REG_R11), s1b1.flags.cf,
        spec_reg64(s1b2, REG_R8), spec_reg64(s1b2, REG_R9), spec_reg64(s1b2, REG_R10), spec_reg64(s1b2, REG_R11), s1b2.flags.cf,
    );
    s2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_sq_stage_compute(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s2: SpecConcreteState,
) -> (s5: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s2.regs.len() == 128,
        s2.rip == code_base.wrapping_add(197u64),
        (spec_reg64(s2, REG_RSP) as nat) + 32 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s2, spec_reg64(s2, REG_RSP), 32),
    ensures
        spec_exec_n_from(code, code_base, exts, 57, s2, 84) == Some(s5),
        s5.regs.len() == 128,
        s5.ymm == s2.ymm,
        s5.rip == code_base.wrapping_add(563u64),
        s5.mem == s2.mem,
        spec_perms_eq(s2, s5),
        spec_reg64(s5, REG_RSP) == spec_reg64(s2, REG_RSP),
        ({
            let sb = spec_reg64(s2, REG_RSP);
            let pv = val4(
                spec_read_u64_mem(s2.mem, sb), spec_read_u64_mem(s2.mem, (sb + 8u64) as u64),
                spec_read_u64_mem(s2.mem, (sb + 16u64) as u64), spec_read_u64_mem(s2.mem, (sb + 24u64) as u64),
            ) as int;
            (val4(spec_reg64(s5, REG_R8), spec_reg64(s5, REG_R9), spec_reg64(s5, REG_R10), spec_reg64(s5, REG_R11)) as int) % prime_25519()
                == (pv * pv) % prime_25519()
        }),
{
    let sb = spec_reg64(s2, REG_RSP);
    let s3a = lemma_sq_phase2a(code, code_base, exts, s2);
    let s3b1 = lemma_sq_phase2b1(code, code_base, exts, s3a);
    lemma_exec_seq(code, code_base, exts, 57, s2, s3a, s3b1, 18, 12);
    let s3 = lemma_sq_phase2b2(code, code_base, exts, s3b1);
    lemma_exec_seq(code, code_base, exts, 57, s2, s3b1, s3, 30, 7);
    let s3p = lemma_sq_phase3a(code, code_base, exts, s3);
    lemma_exec_seq(code, code_base, exts, 57, s2, s3, s3p, 37, 7);
    let s4 = lemma_sq_phase3b(code, code_base, exts, s3p);
    lemma_exec_seq(code, code_base, exts, 57, s2, s3p, s4, 44, 8);
    lemma_sq_phase3_combine(
        spec_read_u64_mem(s2.mem, sb), spec_read_u64_mem(s2.mem, (sb + 8u64) as u64),
        spec_read_u64_mem(s2.mem, (sb + 16u64) as u64), spec_read_u64_mem(s2.mem, (sb + 24u64) as u64),
        spec_reg64(s3, REG_R9), spec_reg64(s3, REG_R10), spec_reg64(s3, REG_R11),
        spec_reg64(s3, REG_R12), spec_reg64(s3, REG_R13), spec_reg64(s3, REG_R14), spec_reg64(s3, REG_R15),
        spec_reg64(s4, REG_R8), spec_reg64(s4, REG_R9), spec_reg64(s4, REG_R10), spec_reg64(s4, REG_R11),
        spec_reg64(s4, REG_R12), spec_reg64(s4, REG_R13), spec_reg64(s4, REG_R14), spec_reg64(s4, REG_R15),
        b2n(s3p.flags.cf), b2n(s4.flags.cf),
    );
    let s4p = lemma_sq_phase4a1(code, code_base, exts, s4);
    lemma_exec_seq(code, code_base, exts, 57, s2, s4, s4p, 52, 8);
    let s4a = lemma_sq_phase4a2(code, code_base, exts, s4p);
    lemma_exec_seq(code, code_base, exts, 57, s2, s4p, s4a, 60, 7);
    lemma_mul38_combine(
        spec_reg64(s4, REG_R8), spec_reg64(s4, REG_R9), spec_reg64(s4, REG_R10), spec_reg64(s4, REG_R11),
        spec_reg64(s4, REG_R12), spec_reg64(s4, REG_R13), spec_reg64(s4, REG_R14), spec_reg64(s4, REG_R15),
        spec_reg64(s4a, REG_R8), spec_reg64(s4a, REG_R9), spec_reg64(s4a, REG_R10), spec_reg64(s4a, REG_R11),
        spec_reg64(s4p, REG_R10), spec_reg64(s4a, REG_RCX),
        b2n(s4p.flags.cf), b2n(s4p.flags.of), b2n(s4a.flags.cf),
    );
    let s4b = lemma_sq_phase4b(code, code_base, exts, s4a);
    lemma_exec_seq(code, code_base, exts, 57, s2, s4a, s4b, 67, 10);
    let s5 = lemma_sq_phase4c(code, code_base, exts, s4b);
    lemma_exec_seq(code, code_base, exts, 57, s2, s4b, s5, 77, 7);
    lemma_reduce38_math(
        val4(spec_reg64(s4, REG_R8), spec_reg64(s4, REG_R9), spec_reg64(s4, REG_R10), spec_reg64(s4, REG_R11)),
        val4(spec_reg64(s4, REG_R12), spec_reg64(s4, REG_R13), spec_reg64(s4, REG_R14), spec_reg64(s4, REG_R15)),
        spec_reg64(s4a, REG_R8), spec_reg64(s4a, REG_R9), spec_reg64(s4a, REG_R10), spec_reg64(s4a, REG_R11), spec_reg64(s4a, REG_RCX),
        spec_reg64(s4b, REG_R8), spec_reg64(s4b, REG_R9), spec_reg64(s4b, REG_R10), spec_reg64(s4b, REG_R11), s4b.flags.cf,
        spec_reg64(s5, REG_R8), spec_reg64(s5, REG_R9), spec_reg64(s5, REG_R10), spec_reg64(s5, REG_R11), s5.flags.cf,
    );
    s5
}

proof fn lemma_sq_stage_store_ret(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s5: SpecConcreteState,
    out_ptr: u64,
) -> (s7: SpecConcreteState)
    requires
        code == UWS_X25519_FE_SQ_BMI2_ADX_BYTES@,
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        s5.regs.len() == 128,
        s5.rip == code_base.wrapping_add(563u64),
        (spec_reg64(s5, REG_RSP) as nat) + 112 <= u64::MAX as nat + 1,
        spec_mem_range_rw(s5, spec_reg64(s5, REG_RSP), 40),
        spec_mem_range_readable(s5, (spec_reg64(s5, REG_RSP) + 40u64) as u64, 72),
        spec_mem_range_writable(s5, out_ptr, 40),
        spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 32u64) as u64) == out_ptr,
        spec_ranges_disjoint(out_ptr, 40, spec_reg64(s5, REG_RSP), 112),
    ensures
        spec_exec_n_from(code, code_base, exts, 141, s5, 54) == Some(s7),
        s7.regs.len() == 128,
        s7.ymm == s5.ymm,
        spec_perms_eq(s5, s7),
        spec_reg64(s7, REG_RSP) == spec_reg64(s5, REG_RSP).wrapping_add(112u64),
        s7.rip == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 104u64) as u64),
        spec_reg64(s7, REG_R15) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 40u64) as u64),
        spec_reg64(s7, REG_R14) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 48u64) as u64),
        spec_reg64(s7, REG_R13) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 56u64) as u64),
        spec_reg64(s7, REG_R12) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 64u64) as u64),
        spec_reg64(s7, REG_RSI) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 72u64) as u64),
        spec_reg64(s7, REG_RDI) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 80u64) as u64),
        spec_reg64(s7, REG_RBP) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 88u64) as u64),
        spec_reg64(s7, REG_RBX) == spec_read_u64_mem(s5.mem, (spec_reg64(s5, REG_RSP) + 96u64) as u64),
        spec_mem_zeroed(s7.mem, spec_reg64(s5, REG_RSP), 40),
        ({
            let out = spec_read_u64_array_5(s7.mem, out_ptr);
            fe_bounded(&out, FE_RED_MAX)
                && spec_fe_val(&out) % prime_25519()
                    == (val4(spec_reg64(s5, REG_R8), spec_reg64(s5, REG_R9), spec_reg64(s5, REG_R10), spec_reg64(s5, REG_R11)) as int) % prime_25519()
        }),
        forall|addr: u64|
            !((out_ptr as nat) <= (addr as nat) && (addr as nat) < (out_ptr as nat) + 40)
            && !((spec_reg64(s5, REG_RSP) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s5, REG_RSP) as nat) + 40)
                ==> s7.mem[addr] == s5.mem[addr],
{
    let sb = spec_reg64(s5, REG_RSP);
    let s6a = lemma_sq_phase5a(code, code_base, exts, s5);
    lemma_mem_range_readable_subrange(s6a, sb, 40, sb, 40);
    let s6 = lemma_sq_phase5b(code, code_base, exts, s6a);
    lemma_exec_seq(code, code_base, exts, 141, s5, s6a, s6, 17, 16);
    lemma_unpack_4x64_to_5x51_math(
        spec_reg64(s5, REG_R8), spec_reg64(s5, REG_R9), spec_reg64(s5, REG_R10), spec_reg64(s5, REG_R11),
    );
    lemma_mem_range_writable_subrange(s6, out_ptr, 40, out_ptr, 40);
    let s6x = lemma_sq_phase6a(code, code_base, exts, s6, out_ptr);
    lemma_exec_seq(code, code_base, exts, 141, s5, s6, s6x, 33, 5);
    lemma_mem_range_writable_subrange(s6x, sb, 40, sb, 40);
    let s6y = lemma_sq_phase6b(code, code_base, exts, s6x);
    lemma_exec_seq(code, code_base, exts, 141, s5, s6x, s6y, 38, 6);
    lemma_mem_range_readable_subrange(s6y, (sb + 40u64) as u64, 72, (sb + 40u64) as u64, 72);
    let s7 = lemma_sq_phase6c(code, code_base, exts, s6y);
    lemma_exec_seq(code, code_base, exts, 141, s5, s6y, s7, 44, 10);
    s7
}

/// Full machine-code functional equivalence theorem for `uws_x25519_fe_sq_bmi2_adx`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_uws_x25519_fe_sq_bmi2_adx_equiv(
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        spec_win64_entry(s0, code_base, ret_addr, 104),
        code_base as nat + 742 <= u64::MAX as nat + 1,
        exts.len() >= 195,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RDX), 40),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 40, (spec_reg64(s0, REG_RSP) - 104u64) as u64, 112),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 40, (spec_reg64(s0, REG_RSP) - 104u64) as u64, 104),
        fe_bounded(&spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX)), FE_LIMB_MAX),
    ensures
        spec_exec_n(UWS_X25519_FE_SQ_BMI2_ADX_BYTES@, code_base, exts, s0, 195) == Some(s_end),
        s_end.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s_end),
        s_end.ymm == s0.ymm,
        spec_perms_eq(s0, s_end),
        spec_mem_zeroed(s_end.mem, (spec_reg64(s0, REG_RSP) - 104u64) as u64, 40),
        ({
            let a = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
            let out = spec_read_u64_array_5(s_end.mem, spec_reg64(s0, REG_RDX));
            fe_bounded(&out, FE_RED_MAX)
                && spec_fe_val(&out) % prime_25519() == (spec_fe_val(&a) * spec_fe_val(&a)) % prime_25519()
        }),
        forall|addr: u64|
            !((spec_reg64(s0, REG_RDX) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RDX) as nat) + 40)
            && !(((spec_reg64(s0, REG_RSP) - 104u64) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat))
                ==> s_end.mem[addr] == s0.mem[addr],
{
    let code = UWS_X25519_FE_SQ_BMI2_ADX_BYTES@;
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 104u64) as u64;
    let out_ptr = spec_reg64(s0, REG_RDX);
    let a = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));

    let s2 = lemma_sq_stage_pack(code, code_base, exts, s0, ret_addr);
    lemma_mem_range_readable_subrange(s2, sb, 104, sb, 32);
    let s5 = lemma_sq_stage_compute(code, code_base, exts, s2);
    lemma_exec_seq(code, code_base, exts, 0, s0, s2, s5, 57, 84);
    lemma_mem_range_readable_subrange(s5, sb, 104, sb, 40);
    lemma_mem_range_writable_subrange(s5, sb, 104, sb, 40);
    lemma_mem_range_readable_subrange(s5, sb, 104, (sb + 40u64) as u64, 64);
    lemma_mem_range_readable_concat(s5, (sb + 40u64) as u64, 64, 8);
    let s7 = lemma_sq_stage_store_ret(code, code_base, exts, s5, out_ptr);
    lemma_exec_seq(code, code_base, exts, 0, s0, s5, s7, 141, 54);

    let p = prime_25519();
    let pv = val4(
        spec_read_u64_mem(s2.mem, sb), spec_read_u64_mem(s2.mem, (sb + 8u64) as u64),
        spec_read_u64_mem(s2.mem, (sb + 16u64) as u64), spec_read_u64_mem(s2.mem, (sb + 24u64) as u64),
    ) as int;
    let av = spec_fe_val(&a);
    assert(pv % p == av % p);
    lemma_pow_rels();
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(pv, pv, p);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop(av, av, p);
    assert((pv * pv) % p == (av * av) % p);
    s7
}

} // verus!
