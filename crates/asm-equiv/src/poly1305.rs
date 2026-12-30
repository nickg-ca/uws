//! Machine-code functional equivalence proof for `uws_poly1305_blocks_fast_x86`
//! (`BOOTX64.EFI` `0x140005390..0x1400056b6`, 236 instructions, 806 bytes).

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::{spec_ranges_disjoint, *};
use crate::kernel_bytes::UWS_POLY1305_BLOCKS_FAST_X86_BYTES;
use crate::poly1305_math::*;
use uws_tls::aead::chacha20_poly1305::{
    lemma_poly1305_block_step_mod, spec_poly1305_b4, spec_poly1305_block_step,
    spec_poly1305_blocks, spec_poly1305_blocks_from, spec_poly1305_eval5, spec_poly1305_p,
};
use uws_tls::aead::spec_read_u32_le;
use uws_x86_ct::isa::decoder::{spec_sext_u32_to_u64, spec_sext_u8_to_u64};
use uws_x86_ct::isa::model::*;

pub const POLY1305_CODE_LEN: usize = 806;

pub open spec fn spec_read_u64_array_5(mem: Map<u64, u8>, addr: u64) -> [u64; 5] {
    [
        spec_read_u64_mem(mem, addr),
        spec_read_u64_mem(mem, (addr + 8u64) as u64),
        spec_read_u64_mem(mem, (addr + 16u64) as u64),
        spec_read_u64_mem(mem, (addr + 24u64) as u64),
        spec_read_u64_mem(mem, (addr + 32u64) as u64),
    ]
}

pub open spec fn spec_read_bytes(mem: Map<u64, u8>, addr: u64, len: nat) -> Seq<u8> {
    Seq::new(len, |i: int| mem[(addr + i) as u64])
}

pub open spec fn spec_p1305_r_ready(s: SpecConcreteState, r_arr: [u64; 5]) -> bool {
    let r0 = r_arr[0] & 0x03ff_ffffu64;
    let r1 = r_arr[1] & 0x03ff_ffffu64;
    let r2 = r_arr[2] & 0x03ff_ffffu64;
    let r3 = r_arr[3] & 0x03ff_ffffu64;
    let r4 = r_arr[4] & 0x03ff_ffffu64;
    let r13 = spec_reg64(s, REG_R13);
    let r14 = spec_reg64(s, REG_R14);
    let r15 = spec_reg64(s, REG_R15);
    &&& spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64
    &&& (r13 as nat) < b44()
    &&& (r14 as nat) < b44()
    &&& (r15 as nat) < b42()
    &&& spec_reg64(s, REG_RSI) == (r14 * 20u64) as u64
    &&& spec_reg64(s, REG_RDI) == (r15 * 20u64) as u64
    &&& eval3_u(r13, r14, r15) == eval5_u(r0, r1, r2, r3, r4)
}

pub open spec fn spec_p1305_frame_ok(s: SpecConcreteState, s0: SpecConcreteState, h_ptr: u64, hibi: u64) -> bool {
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 120u64) as u64;
    &&& s.regs.len() == 128
    &&& s.ymm == s0.ymm
    &&& spec_perms_eq(s0, s)
    &&& spec_reg64(s, REG_RSP) == sb
    &&& spec_read_u64_mem(s.mem, (sb + 0x10u64) as u64) == h_ptr
    &&& spec_read_u64_mem(s.mem, (sb + 0x18u64) as u64) == (hibi << 16u64)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 8u64) as u64) == spec_reg64(s0, REG_RBX)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 16u64) as u64) == spec_reg64(s0, REG_RBP)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 24u64) as u64) == spec_reg64(s0, REG_RSI)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 32u64) as u64) == spec_reg64(s0, REG_RDI)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 40u64) as u64) == spec_reg64(s0, REG_R12)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 48u64) as u64) == spec_reg64(s0, REG_R13)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 56u64) as u64) == spec_reg64(s0, REG_R14)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 64u64) as u64) == spec_reg64(s0, REG_R15)
    &&& (forall|addr: u64|
        !((sb as nat) <= (addr as nat) && (addr as nat) < (rsp0 as nat))
            ==> s.mem[addr] == s0.mem[addr])
}

proof fn lemma_u64_split_u32_le(mem: Map<u64, u8>, addr: u64)
    ensures
        ({
            let v = spec_read_u64_mem(mem, addr);
            let s = Seq::new(8, |i: int| mem[(addr + i) as u64]);
            (v & 0xffff_ffffu64) == spec_read_u32_le(s, 0) as u64
                && (v >> 32u64) == spec_read_u32_le(s, 4) as u64
        }),
{
    let b0 = mem[addr];
    let b1 = mem[(addr + 1u64) as u64];
    let b2 = mem[(addr + 2u64) as u64];
    let b3 = mem[(addr + 3u64) as u64];
    let b4 = mem[(addr + 4u64) as u64];
    let b5 = mem[(addr + 5u64) as u64];
    let b6 = mem[(addr + 6u64) as u64];
    let b7 = mem[(addr + 7u64) as u64];
    let v = spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7);
    let lo = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
    let hi = (b4 as u32) | ((b5 as u32) << 8u32) | ((b6 as u32) << 16u32) | ((b7 as u32) << 24u32);
    assert((v & 0xffff_ffffu64) == (lo as u64) && (v >> 32u64) == (hi as u64)) by (bit_vector)
        requires
            v == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)),
            lo == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)),
            hi == ((b4 as u32) | ((b5 as u32) << 8u32) | ((b6 as u32) << 16u32) | ((b7 as u32) << 24u32));
}

proof fn lemma_test_r64_zf(a: u64, cf_in: bool, df_in: bool)
    ensures
        spec_compute_alu(AluOp::Test, Width::W64, a, a, cf_in, df_in).1.zf == (a == 0u64),
{
    assert(spec_compute_alu(AluOp::Test, Width::W64, a, a, cf_in, df_in).1.zf == (a == 0u64)) by {
        reveal(spec_compute_alu);
        assert(((a & 0xffff_ffff_ffff_ffffu64) & (a & 0xffff_ffff_ffff_ffffu64)) == a) by (bit_vector);
    };
}

proof fn lemma_cmp_r64_cf(a: u64, b: u64, cf_in: bool, df_in: bool)
    ensures
        spec_compute_alu(AluOp::Cmp, Width::W64, a, b, cf_in, df_in).1.cf == (a < b),
{
    assert(spec_compute_alu(AluOp::Cmp, Width::W64, a, b, cf_in, df_in).1.cf == (a < b)) by {
        reveal(spec_compute_alu);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a && (b & 0xffff_ffff_ffff_ffffu64) == b) by (bit_vector);
    };
}

proof fn lemma_eval_cond_cc(f: ArchFlags, cc: u8)
    requires cc == 2u8 || cc == 3u8 || cc == 4u8 || cc == 5u8,
    ensures
        cc == 2u8 ==> spec_eval_cond(f, cc) == f.cf,
        cc == 3u8 ==> spec_eval_cond(f, cc) == !f.cf,
        cc == 4u8 ==> spec_eval_cond(f, cc) == f.zf,
        cc == 5u8 ==> spec_eval_cond(f, cc) == !f.zf,
{
    assert((2u8 & 0xfu8) == 2u8 && (3u8 & 0xfu8) == 3u8 && (4u8 & 0xfu8) == 4u8 && (5u8 & 0xfu8) == 5u8) by (bit_vector);
    assert(
        (cc == 2u8 ==> spec_eval_cond(f, cc) == f.cf)
            && (cc == 3u8 ==> spec_eval_cond(f, cc) == !f.cf)
            && (cc == 4u8 ==> spec_eval_cond(f, cc) == f.zf)
            && (cc == 5u8 ==> spec_eval_cond(f, cc) == !f.zf)
    ) by {
        reveal(spec_eval_cond);
    };
}

proof fn lemma_and_w32_imm(va: u64, imm: u64, cf_in: bool, df_in: bool)
    requires imm <= 0xffff_ffffu64,
    ensures
        (spec_compute_alu(AluOp::And, Width::W32, va, imm, cf_in, df_in).0 & 0xffff_ffffu64)
            == ((va & 0xffff_ffffu64) & imm),
{
    assert((spec_compute_alu(AluOp::And, Width::W32, va, imm, cf_in, df_in).0 & 0xffff_ffffu64)
        == ((va & 0xffff_ffffu64) & imm)) by {
        reveal(spec_compute_alu);
        assert((((va & 0xffff_ffffu64) & (imm & 0xffff_ffffu64)) & 0xffff_ffffu64)
            == ((va & 0xffff_ffffu64) & imm)) by (bit_vector)
            requires imm <= 0xffff_ffffu64;
    };
}

proof fn lemma_read_reg32_eq_lo32(regs: Seq<u8>, r: u8)
    requires regs.len() == 128, r < 16u8,
    ensures
        spec_read_reg_concrete(regs, r, Width::W32, true)
            == (spec_read_reg_concrete(regs, r, Width::W64, true) & 0xffff_ffffu64),
{
    let base = (r as int) * 8;
    let b0 = regs[base]; let b1 = regs[base + 1]; let b2 = regs[base + 2]; let b3 = regs[base + 3];
    let b4 = regs[base + 4]; let b5 = regs[base + 5]; let b6 = regs[base + 6]; let b7 = regs[base + 7];
    let v32 = spec_pack_u64(b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8);
    let v64 = spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7);
    assert(v32 == (v64 & 0xffff_ffffu64)) by (bit_vector)
        requires
            v32 == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                | ((0u8 as u64) << 32u64) | ((0u8 as u64) << 40u64) | ((0u8 as u64) << 48u64) | ((0u8 as u64) << 56u64)),
            v64 == ((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64));
    assert(spec_read_reg_concrete(regs, r, Width::W32, true) == v32 && spec_read_reg_concrete(regs, r, Width::W64, true) == v64) by {
        reveal(spec_read_reg_concrete);
    };
}

proof fn lemma_write_u64_zero_bytes(mem: Map<u64, u8>, addr: u64)
    requires (addr as nat) + 8 <= u64::MAX as nat + 1,
    ensures
        forall|k: int| 0 <= k < 8 ==> #[trigger] spec_write_u64_mem(mem, addr, 0u64)[(addr + k) as u64] == 0u8,
{
    lemma_extract_byte_zero(0);
    lemma_extract_byte_zero(1);
    lemma_extract_byte_zero(2);
    lemma_extract_byte_zero(3);
    lemma_extract_byte_zero(4);
    lemma_extract_byte_zero(5);
    lemma_extract_byte_zero(6);
    lemma_extract_byte_zero(7);
    assert(spec_write_u64_mem(mem, addr, 0u64)[addr] == 0u8);
    assert(spec_write_u64_mem(mem, addr, 0u64)[(addr + 1) as u64] == 0u8);
    assert(spec_write_u64_mem(mem, addr, 0u64)[(addr + 2) as u64] == 0u8);
    assert(spec_write_u64_mem(mem, addr, 0u64)[(addr + 3) as u64] == 0u8);
    assert(spec_write_u64_mem(mem, addr, 0u64)[(addr + 4) as u64] == 0u8);
    assert(spec_write_u64_mem(mem, addr, 0u64)[(addr + 5) as u64] == 0u8);
    assert(spec_write_u64_mem(mem, addr, 0u64)[(addr + 6) as u64] == 0u8);
    assert(spec_write_u64_mem(mem, addr, 0u64)[(addr + 7) as u64] == 0u8);
}

proof fn lemma_p1305_prologue_a1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    ret_addr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        spec_win64_entry(s0, code_base, ret_addr, 120),
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 4 <= exts.len(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(4u64),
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
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 24u64) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64) == spec_reg64(s0, REG_RDI),
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) - 32u64) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 32u64) as u64;
    lemma_mem_range_writable_subrange(s0, (rsp0 - 120u64) as u64, 120, sb, 32);
    let s_0 = s0;
    // [0] off=0 (len=1): push   rbx
    lemma_mem_range_writable_subrange(s_0, sb, 32, (spec_reg64(s_0, REG_RSP) - 8u64) as u64, 8);
    lemma_decode_push_r64(code, 0, s_0.rip, REG_RBX);
    let s_1 = lemma_step_push_reg(code, code_base, exts[(idx + 0) as int], s_0, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_0, s_1, 0);
    let rp_0_0 = s_0.rip; let rn_0_0 = s_1.rip;
    assert(rn_0_0 == code_base.wrapping_add(1u64)) by (bit_vector) requires rp_0_0 == code_base.wrapping_add(0u64), rn_0_0 == rp_0_0.wrapping_add(1u64);
    lemma_mem_eq_outside_write_u64(s_0.mem, (spec_reg64(s_0, REG_RSP) - 8u64) as u64, spec_reg64(s_0, REG_RBX), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_0.mem, s_1.mem, sb, 32);
    // [1] off=1 (len=1): push   rbp
    lemma_mem_range_writable_subrange(s_1, sb, 32, (spec_reg64(s_1, REG_RSP) - 8u64) as u64, 8);
    lemma_decode_push_r64(code, 1, s_1.rip, REG_RBP);
    let s_2 = lemma_step_push_reg(code, code_base, exts[(idx + 1) as int], s_1, 1usize, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_1, s_2, 1);
    let rp_1_1 = s_1.rip; let rn_1_1 = s_2.rip;
    assert(rn_1_1 == code_base.wrapping_add(2u64)) by (bit_vector) requires rp_1_1 == code_base.wrapping_add(1u64), rn_1_1 == rp_1_1.wrapping_add(1u64);
    lemma_mem_eq_outside_write_u64(s_1.mem, (spec_reg64(s_1, REG_RSP) - 8u64) as u64, spec_reg64(s_1, REG_RBP), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_1.mem, s_2.mem, sb, 32);
    // [2] off=2 (len=1): push   rsi
    lemma_mem_range_writable_subrange(s_2, sb, 32, (spec_reg64(s_2, REG_RSP) - 8u64) as u64, 8);
    lemma_decode_push_r64(code, 2, s_2.rip, REG_RSI);
    let s_3 = lemma_step_push_reg(code, code_base, exts[(idx + 2) as int], s_2, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_2, s_3, 2);
    let rp_2_2 = s_2.rip; let rn_2_2 = s_3.rip;
    assert(rn_2_2 == code_base.wrapping_add(3u64)) by (bit_vector) requires rp_2_2 == code_base.wrapping_add(2u64), rn_2_2 == rp_2_2.wrapping_add(1u64);
    lemma_mem_eq_outside_write_u64(s_2.mem, (spec_reg64(s_2, REG_RSP) - 8u64) as u64, spec_reg64(s_2, REG_RSI), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_2.mem, s_3.mem, sb, 32);
    // [3] off=3 (len=1): push   rdi
    lemma_mem_range_writable_subrange(s_3, sb, 32, (spec_reg64(s_3, REG_RSP) - 8u64) as u64, 8);
    lemma_decode_push_r64(code, 3, s_3.rip, REG_RDI);
    let s_4 = lemma_step_push_reg(code, code_base, exts[(idx + 3) as int], s_3, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_3, s_4, 3);
    let rp_3_3 = s_3.rip; let rn_3_3 = s_4.rip;
    assert(rn_3_3 == code_base.wrapping_add(4u64)) by (bit_vector) requires rp_3_3 == code_base.wrapping_add(3u64), rn_3_3 == rp_3_3.wrapping_add(1u64);
    lemma_mem_eq_outside_write_u64(s_3.mem, (spec_reg64(s_3, REG_RSP) - 8u64) as u64, spec_reg64(s_3, REG_RDI), sb, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_3.mem, s_4.mem, sb, 32);
    lemma_read_write_mem64_same(s_0.mem, (rsp0 - 8u64) as u64, spec_reg64(s_0, REG_RBX));
    lemma_read_write_mem64_same(s_1.mem, (rsp0 - 16u64) as u64, spec_reg64(s_1, REG_RBP));
    lemma_read_write_mem64_same(s_2.mem, (rsp0 - 24u64) as u64, spec_reg64(s_2, REG_RSI));
    lemma_read_write_mem64_same(s_3.mem, (rsp0 - 32u64) as u64, spec_reg64(s_3, REG_RDI));
    lemma_read_write_mem64_disjoint(s_1.mem, (rsp0 - 16u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s_1, REG_RBP));
    lemma_read_write_mem64_disjoint(s_2.mem, (rsp0 - 24u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s_2, REG_RSI));
    lemma_read_write_mem64_disjoint(s_2.mem, (rsp0 - 24u64) as u64, (rsp0 - 16u64) as u64, spec_reg64(s_2, REG_RSI));
    lemma_read_write_mem64_disjoint(s_3.mem, (rsp0 - 32u64) as u64, (rsp0 - 8u64) as u64, spec_reg64(s_3, REG_RDI));
    lemma_read_write_mem64_disjoint(s_3.mem, (rsp0 - 32u64) as u64, (rsp0 - 16u64) as u64, spec_reg64(s_3, REG_RDI));
    lemma_read_write_mem64_disjoint(s_3.mem, (rsp0 - 32u64) as u64, (rsp0 - 24u64) as u64, spec_reg64(s_3, REG_RDI));
    assert(spec_reg64(s_1, REG_RBP) == spec_reg64(s0, REG_RBP));
    assert(spec_reg64(s_2, REG_RSI) == spec_reg64(s0, REG_RSI));
    assert(spec_reg64(s_3, REG_RDI) == spec_reg64(s0, REG_RDI));
    s_4
}

proof fn lemma_p1305_prologue_a2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    rsp0: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 4 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(4u64),
        rsp0 >= 64u64,
        spec_reg64(s0, REG_RSP) == (rsp0 - 32u64) as u64,
        spec_mem_range_writable(s0, (rsp0 - 64u64) as u64, 32),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(12u64),
        spec_reg64(s, REG_RSP) == (rsp0 - 64u64) as u64,
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_read_u64_mem(s.mem, (rsp0 - 40u64) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s.mem, (rsp0 - 48u64) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s.mem, (rsp0 - 56u64) as u64) == spec_reg64(s0, REG_R14),
        spec_read_u64_mem(s.mem, (rsp0 - 64u64) as u64) == spec_reg64(s0, REG_R15),
        forall|addr: u64|
            !(((rsp0 - 64u64) as nat) <= (addr as nat) && (addr as nat) < ((rsp0 - 32u64) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let sb2 = (rsp0 - 64u64) as u64;
    let s_4 = s0;
    // [4] off=4 (len=2): push   r12
    lemma_mem_range_writable_subrange(s_4, sb2, 32, (spec_reg64(s_4, REG_RSP) - 8u64) as u64, 8);
    lemma_decode_push_r64(code, 4, s_4.rip, REG_R12);
    let s_5 = lemma_step_push_reg(code, code_base, exts[(idx + 0) as int], s_4, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_4, s_5, 0);
    let rp_4_0 = s_4.rip; let rn_4_0 = s_5.rip;
    assert(rn_4_0 == code_base.wrapping_add(6u64)) by (bit_vector) requires rp_4_0 == code_base.wrapping_add(4u64), rn_4_0 == rp_4_0.wrapping_add(2u64);
    lemma_mem_eq_outside_write_u64(s_4.mem, (spec_reg64(s_4, REG_RSP) - 8u64) as u64, spec_reg64(s_4, REG_R12), sb2, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_4.mem, s_5.mem, sb2, 32);
    // [5] off=6 (len=2): push   r13
    lemma_mem_range_writable_subrange(s_5, sb2, 32, (spec_reg64(s_5, REG_RSP) - 8u64) as u64, 8);
    lemma_decode_push_r64(code, 6, s_5.rip, REG_R13);
    let s_6 = lemma_step_push_reg(code, code_base, exts[(idx + 1) as int], s_5, 2usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_5, s_6, 1);
    let rp_5_1 = s_5.rip; let rn_5_1 = s_6.rip;
    assert(rn_5_1 == code_base.wrapping_add(8u64)) by (bit_vector) requires rp_5_1 == code_base.wrapping_add(6u64), rn_5_1 == rp_5_1.wrapping_add(2u64);
    lemma_mem_eq_outside_write_u64(s_5.mem, (spec_reg64(s_5, REG_RSP) - 8u64) as u64, spec_reg64(s_5, REG_R13), sb2, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_5.mem, s_6.mem, sb2, 32);
    // [6] off=8 (len=2): push   r14
    lemma_mem_range_writable_subrange(s_6, sb2, 32, (spec_reg64(s_6, REG_RSP) - 8u64) as u64, 8);
    lemma_decode_push_r64(code, 8, s_6.rip, REG_R14);
    let s_7 = lemma_step_push_reg(code, code_base, exts[(idx + 2) as int], s_6, 2usize, REG_R14);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_6, s_7, 2);
    let rp_6_2 = s_6.rip; let rn_6_2 = s_7.rip;
    assert(rn_6_2 == code_base.wrapping_add(10u64)) by (bit_vector) requires rp_6_2 == code_base.wrapping_add(8u64), rn_6_2 == rp_6_2.wrapping_add(2u64);
    lemma_mem_eq_outside_write_u64(s_6.mem, (spec_reg64(s_6, REG_RSP) - 8u64) as u64, spec_reg64(s_6, REG_R14), sb2, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_6.mem, s_7.mem, sb2, 32);
    // [7] off=10 (len=2): push   r15
    lemma_mem_range_writable_subrange(s_7, sb2, 32, (spec_reg64(s_7, REG_RSP) - 8u64) as u64, 8);
    lemma_decode_push_r64(code, 10, s_7.rip, REG_R15);
    let s_8 = lemma_step_push_reg(code, code_base, exts[(idx + 3) as int], s_7, 2usize, REG_R15);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_7, s_8, 3);
    let rp_7_3 = s_7.rip; let rn_7_3 = s_8.rip;
    assert(rn_7_3 == code_base.wrapping_add(12u64)) by (bit_vector) requires rp_7_3 == code_base.wrapping_add(10u64), rn_7_3 == rp_7_3.wrapping_add(2u64);
    lemma_mem_eq_outside_write_u64(s_7.mem, (spec_reg64(s_7, REG_RSP) - 8u64) as u64, spec_reg64(s_7, REG_R15), sb2, 32);
    lemma_mem_eq_outside_trans(s0.mem, s_7.mem, s_8.mem, sb2, 32);
    lemma_read_write_mem64_same(s_4.mem, (rsp0 - 40u64) as u64, spec_reg64(s_4, REG_R12));
    lemma_read_write_mem64_same(s_5.mem, (rsp0 - 48u64) as u64, spec_reg64(s_5, REG_R13));
    lemma_read_write_mem64_same(s_6.mem, (rsp0 - 56u64) as u64, spec_reg64(s_6, REG_R14));
    lemma_read_write_mem64_same(s_7.mem, (rsp0 - 64u64) as u64, spec_reg64(s_7, REG_R15));
    lemma_read_write_mem64_disjoint(s_5.mem, (rsp0 - 48u64) as u64, (rsp0 - 40u64) as u64, spec_reg64(s_5, REG_R13));
    lemma_read_write_mem64_disjoint(s_6.mem, (rsp0 - 56u64) as u64, (rsp0 - 40u64) as u64, spec_reg64(s_6, REG_R14));
    lemma_read_write_mem64_disjoint(s_6.mem, (rsp0 - 56u64) as u64, (rsp0 - 48u64) as u64, spec_reg64(s_6, REG_R14));
    lemma_read_write_mem64_disjoint(s_7.mem, (rsp0 - 64u64) as u64, (rsp0 - 40u64) as u64, spec_reg64(s_7, REG_R15));
    lemma_read_write_mem64_disjoint(s_7.mem, (rsp0 - 64u64) as u64, (rsp0 - 48u64) as u64, spec_reg64(s_7, REG_R15));
    lemma_read_write_mem64_disjoint(s_7.mem, (rsp0 - 64u64) as u64, (rsp0 - 56u64) as u64, spec_reg64(s_7, REG_R15));
    assert(spec_reg64(s_5, REG_R13) == spec_reg64(s0, REG_R13));
    assert(spec_reg64(s_6, REG_R14) == spec_reg64(s0, REG_R14));
    assert(spec_reg64(s_7, REG_R15) == spec_reg64(s0, REG_R15));
    s_8
}

proof fn lemma_p1305_prologue_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    ret_addr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        spec_win64_entry(s0, code_base, ret_addr, 120),
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 8 <= exts.len(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 8) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(12u64),
        spec_reg64(s, REG_RSP) == (spec_reg64(s0, REG_RSP) - 64u64) as u64,
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 16u64) as u64) == spec_reg64(s0, REG_RBP),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 24u64) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 40u64) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 48u64) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 56u64) as u64) == spec_reg64(s0, REG_R14),
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) - 64u64) as u64) == spec_reg64(s0, REG_R15),
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) - 64u64) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 32u64) as u64;
    let sb2 = (rsp0 - 64u64) as u64;
    let s4 = lemma_p1305_prologue_a1(code, code_base, exts, idx, s0, ret_addr);
    lemma_mem_range_writable_subrange(s4, (rsp0 - 120u64) as u64, 120, sb2, 32);
    let s8 = lemma_p1305_prologue_a2(code, code_base, exts, idx + 4, s4, rsp0);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s8, 4, 4);
    lemma_mem_eq_outside_mono(s0.mem, s4.mem, sb, 32, sb2, 64);
    lemma_mem_eq_outside_mono(s4.mem, s8.mem, sb2, 32, sb2, 64);
    lemma_mem_eq_outside_trans(s0.mem, s4.mem, s8.mem, sb2, 64);
    s8
}

proof fn lemma_p1305_prologue_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    s_entry: SpecConcreteState, hibi: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 5 <= exts.len(),
        s0.regs.len() == 128, s0.ymm == s_entry.ymm, spec_perms_eq(s_entry, s0),
        s0.rip == code_base.wrapping_add(12u64),
        hibi <= 0x0100_0000u64,
        spec_reg64(s0, REG_RSP) == (spec_reg64(s_entry, REG_RSP) - 64u64) as u64,
        spec_reg64(s_entry, REG_RSP) >= 120u64,
        (spec_reg64(s_entry, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s_entry, REG_RSP) - 120u64) as u64, 56),
        spec_mem_range_readable(s0, (spec_reg64(s_entry, REG_RSP) + 40u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) + 40u64) as u64) == hibi,
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 8u64) as u64) == spec_reg64(s_entry, REG_RBX),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 16u64) as u64) == spec_reg64(s_entry, REG_RBP),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 24u64) as u64) == spec_reg64(s_entry, REG_RSI),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 32u64) as u64) == spec_reg64(s_entry, REG_RDI),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 40u64) as u64) == spec_reg64(s_entry, REG_R12),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 48u64) as u64) == spec_reg64(s_entry, REG_R13),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 56u64) as u64) == spec_reg64(s_entry, REG_R14),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 64u64) as u64) == spec_reg64(s_entry, REG_R15),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s),
        s.regs.len() == 128, s.ymm == s_entry.ymm, spec_perms_eq(s_entry, s),
        s.rip == code_base.wrapping_add(38u64),
        spec_reg64(s, REG_RSP) == (spec_reg64(s_entry, REG_RSP) - 120u64) as u64,
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_read_u64_mem(s.mem, (spec_reg64(s_entry, REG_RSP) - 120u64 + 0x10u64) as u64) == spec_reg64(s0, REG_RCX),
        spec_read_u64_mem(s.mem, (spec_reg64(s_entry, REG_RSP) - 120u64 + 0x18u64) as u64) == (hibi << 16u64),
        forall|addr: u64|
            !(((spec_reg64(s_entry, REG_RSP) - 120u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s_entry, REG_RSP) - 64u64) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let rsp0 = spec_reg64(s_entry, REG_RSP);
    let sb = (rsp0 - 120u64) as u64;
    let s_8 = s0;
    // [8] off=12 (len=4): sub    rsp,0x38
    lemma_decode_addsub_r64_imm8(code, 12, s_8.rip, 5u8, AluOp::Sub, REG_RSP, 0x38u8);
    let s_9 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 0) as int], s_8, 4usize, AluOp::Sub, Width::W64, true, REG_RSP, Operand::Imm(0x38u64), 0x38u64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_8, s_9, 0);
    let rp_8_0 = s_8.rip; let rn_8_0 = s_9.rip;
    assert(rn_8_0 == code_base.wrapping_add(16u64)) by (bit_vector) requires rp_8_0 == code_base.wrapping_add(12u64), rn_8_0 == rp_8_0.wrapping_add(4u64);
    let rsp8 = spec_reg64(s_8, REG_RSP);
    let rsp9 = spec_reg64(s_9, REG_RSP);
    assert(rsp9 == sb) by (bit_vector)
        requires rsp0 >= 120u64, sb == (rsp0 - 120u64) as u64, rsp8 == (rsp0 - 64u64) as u64,
            rsp9 == rsp8.wrapping_sub(0x38u64);
    // [9] off=16 (len=5): mov    QWORD PTR [rsp+0x10],rcx
    lemma_mem_range_writable_subrange(s_9, sb, 56, (sb + 16u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 16, s_9.rip, 16i8, REG_RCX, true);
    let s_10 = lemma_step_mov_mr64(code, code_base, exts[(idx + 1) as int], s_9, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, (spec_reg64(s_9, REG_RSP) + 16u64) as u64, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_9, s_10, 1);
    let rp_9_1 = s_9.rip; let rn_9_1 = s_10.rip;
    assert(rn_9_1 == code_base.wrapping_add(21u64)) by (bit_vector) requires rp_9_1 == code_base.wrapping_add(16u64), rn_9_1 == rp_9_1.wrapping_add(5u64);
    lemma_mem_eq_outside_write_u64(s_9.mem, (sb + 16u64) as u64, spec_reg64(s_9, REG_RCX), sb, 56);
    assert(s_9.mem == s0.mem);
    lemma_mem_read_u64_frame(s0.mem, s_10.mem, sb, 56, (rsp0 + 40u64) as u64);
    assert((sb + 160u64) as u64 == (rsp0 + 40u64) as u64);
    // [10] off=21 (len=8): mov    rax,QWORD PTR [rsp+0xa0]
    assert((0xa0u32 & 0xffu32) as u8 == 0xa0u8 && ((0xa0u32 >> 8u32) & 0xffu32) as u8 == 0x0u8 && ((0xa0u32 >> 16u32) & 0xffu32) as u8 == 0x0u8 && ((0xa0u32 >> 24u32) & 0xffu32) as u8 == 0x0u8) by (bit_vector);
    lemma_decode_mov_rm64_rsp_disp32(code, 21, s_10.rip, REG_RAX, 0xa0u32);
    let s_11 = lemma_step_mov_rm64(code, code_base, exts[(idx + 2) as int], s_10, 8usize, REG_RAX, MemAddr { base: Some(REG_RSP), index: None, disp: 160i64, rip_rel: false }, (spec_reg64(s_10, REG_RSP) + 160u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_10, s_11, 2);
    let rp_10_2 = s_10.rip; let rn_10_2 = s_11.rip;
    assert(rn_10_2 == code_base.wrapping_add(29u64)) by (bit_vector) requires rp_10_2 == code_base.wrapping_add(21u64), rn_10_2 == rp_10_2.wrapping_add(8u64);
    assert(spec_reg64(s_11, REG_RAX) == hibi);
    // [11] off=29 (len=4): shl    rax,0x10
    lemma_decode_shift_ri64(code, 29, s_11.rip, ShiftOp::Shl, 4u8, REG_RAX, 16u8, false);
    let s_12 = lemma_step_shift_imm64(code, code_base, exts[(idx + 3) as int], s_11, 4usize, ShiftOp::Shl, REG_RAX, 16u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_11, s_12, 3);
    let rp_11_3 = s_11.rip; let rn_11_3 = s_12.rip;
    assert(rn_11_3 == code_base.wrapping_add(33u64)) by (bit_vector) requires rp_11_3 == code_base.wrapping_add(29u64), rn_11_3 == rp_11_3.wrapping_add(4u64);
    assert(spec_reg64(s_12, REG_RAX) == (hibi << 16u64));
    // [12] off=33 (len=5): mov    QWORD PTR [rsp+0x18],rax
    lemma_mem_range_writable_subrange(s_12, sb, 56, (sb + 24u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 33, s_12.rip, 24i8, REG_RAX, true);
    let s_13 = lemma_step_mov_mr64(code, code_base, exts[(idx + 4) as int], s_12, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }, (spec_reg64(s_12, REG_RSP) + 24u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_12, s_13, 4);
    let rp_12_4 = s_12.rip; let rn_12_4 = s_13.rip;
    assert(rn_12_4 == code_base.wrapping_add(38u64)) by (bit_vector) requires rp_12_4 == code_base.wrapping_add(33u64), rn_12_4 == rp_12_4.wrapping_add(5u64);
    lemma_mem_eq_outside_write_u64(s_12.mem, (sb + 24u64) as u64, spec_reg64(s_12, REG_RAX), sb, 56);
    lemma_mem_eq_outside_trans(s0.mem, s_10.mem, s_13.mem, sb, 56);
    lemma_read_write_mem64_same(s_12.mem, (sb + 24u64) as u64, spec_reg64(s_12, REG_RAX));
    lemma_read_write_mem64_disjoint(s_12.mem, (sb + 24u64) as u64, (sb + 16u64) as u64, spec_reg64(s_12, REG_RAX));
    lemma_read_write_mem64_same(s_9.mem, (sb + 16u64) as u64, spec_reg64(s_9, REG_RCX));
    assert(spec_reg64(s_9, REG_RCX) == spec_reg64(s0, REG_RCX));
    assert(spec_reg64(s_10, REG_RCX) == spec_reg64(s_9, REG_RCX));
    assert(spec_reg64(s_11, REG_RCX) == spec_reg64(s_10, REG_RCX));
    assert(spec_reg64(s_12, REG_RCX) == spec_reg64(s_11, REG_RCX));
    assert(spec_reg64(s_13, REG_RCX) == spec_reg64(s0, REG_RCX));
    assert(spec_reg64(s_9, REG_RDX) == spec_reg64(s0, REG_RDX));
    assert(spec_reg64(s_11, REG_RDX) == spec_reg64(s_10, REG_RDX));
    assert(spec_reg64(s_12, REG_RDX) == spec_reg64(s_11, REG_RDX));
    assert(spec_reg64(s_13, REG_RDX) == spec_reg64(s0, REG_RDX));
    assert(spec_reg64(s_9, REG_R8) == spec_reg64(s0, REG_R8));
    assert(spec_reg64(s_11, REG_R8) == spec_reg64(s_10, REG_R8));
    assert(spec_reg64(s_12, REG_R8) == spec_reg64(s_11, REG_R8));
    assert(spec_reg64(s_13, REG_R8) == spec_reg64(s0, REG_R8));
    assert(spec_reg64(s_9, REG_R9) == spec_reg64(s0, REG_R9));
    assert(spec_reg64(s_11, REG_R9) == spec_reg64(s_10, REG_R9));
    assert(spec_reg64(s_12, REG_R9) == spec_reg64(s_11, REG_R9));
    assert(spec_reg64(s_13, REG_R9) == spec_reg64(s0, REG_R9));
    s_13
}

proof fn lemma_p1305_prologue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    ret_addr: u64, hibi: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        spec_win64_entry(s0, code_base, ret_addr, 120),
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 13 <= exts.len(),
        hibi <= 0x0100_0000u64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_RSP) >= 120u64,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64) == hibi,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 13) == Some(s),
        s.rip == code_base.wrapping_add(38u64),
        spec_p1305_frame_ok(s, s0, spec_reg64(s0, REG_RCX), hibi),
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 120u64) as u64;
    let s1 = lemma_p1305_prologue_a(code, code_base, exts, idx, s0, ret_addr);
    lemma_mem_range_writable_subrange(s1, sb, 120, sb, 56);
    lemma_mem_read_u64_frame(s0.mem, s1.mem, (rsp0 - 64u64) as u64, 64, (rsp0 + 40u64) as u64);
    let s2 = lemma_p1305_prologue_b(code, code_base, exts, idx + 8, s1, s0, hibi);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 8, 5);
    lemma_mem_eq_outside_mono(s0.mem, s1.mem, (rsp0 - 64u64) as u64, 64, sb, 120);
    lemma_mem_eq_outside_mono(s1.mem, s2.mem, sb, 56, sb, 120);
    lemma_mem_eq_outside_trans(s0.mem, s1.mem, s2.mem, sb, 120);
    lemma_mem_read_u64_frame(s1.mem, s2.mem, sb, 56, (rsp0 - 8u64) as u64);
    lemma_mem_read_u64_frame(s1.mem, s2.mem, sb, 56, (rsp0 - 16u64) as u64);
    lemma_mem_read_u64_frame(s1.mem, s2.mem, sb, 56, (rsp0 - 24u64) as u64);
    lemma_mem_read_u64_frame(s1.mem, s2.mem, sb, 56, (rsp0 - 32u64) as u64);
    lemma_mem_read_u64_frame(s1.mem, s2.mem, sb, 56, (rsp0 - 40u64) as u64);
    lemma_mem_read_u64_frame(s1.mem, s2.mem, sb, 56, (rsp0 - 48u64) as u64);
    lemma_mem_read_u64_frame(s1.mem, s2.mem, sb, 56, (rsp0 - 56u64) as u64);
    lemma_mem_read_u64_frame(s1.mem, s2.mem, sb, 56, (rsp0 - 64u64) as u64);
    s2
}

proof fn lemma_p1305_pack_r_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 12 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(38u64),
        (spec_reg64(s0, REG_RDX) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(89u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s, REG_RBX) == 0x03ff_ffffu64,
        ({
            let r = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX));
            spec_reg64(s, REG_RAX) == (r[0] & 0x03ff_ffffu64)
                && spec_reg64(s, REG_R10) == (r[1] & 0x03ff_ffffu64)
                && spec_reg64(s, REG_R11) == (r[2] & 0x03ff_ffffu64)
                && spec_reg64(s, REG_R12) == (r[3] & 0x03ff_ffffu64)
                && spec_reg64(s, REG_RSI) == (r[4] & 0x03ff_ffffu64)
        }),
{
    let r_ptr = spec_reg64(s0, REG_RDX);
    let s_13 = s0;
    // [13] off=38 (len=10): movabs rbp,0xfffffffffff
    assert(0xfffffffffffu64 == spec_pack_u64(0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xfu8, 0x0u8, 0x0u8)) by (bit_vector);
    lemma_read_u64_le_bytes(code, 40, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xffu8, 0xfu8, 0x0u8, 0x0u8, 0xfffffffffffu64);
    lemma_decode_mov_abs_ri64(code, 38, s_13.rip, REG_RBP, 0xfffffffffffu64);
    let s_14 = lemma_step_mov_ri(code, code_base, exts[(idx + 0) as int], s_13, 10usize, Width::W64, true, REG_RBP, 0xfffffffffffu64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_13, s_14, 0);
    let rp_13_0 = s_13.rip; let rn_13_0 = s_14.rip;
    assert(rn_13_0 == code_base.wrapping_add(48u64)) by (bit_vector) requires rp_13_0 == code_base.wrapping_add(38u64), rn_13_0 == rp_13_0.wrapping_add(10u64);
    // [14] off=48 (len=7): mov    rbx,0x3ffffff
    assert((0x3ffffffu32 & 0xffu32) as u8 == 0xffu8 && ((0x3ffffffu32 >> 8u32) & 0xffu32) as u8 == 0xffu8 && ((0x3ffffffu32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0x3ffffffu32 >> 24u32) & 0xffu32) as u8 == 0x3u8) by (bit_vector);
    lemma_decode_mov_r64_imm32_c7(code, 48, s_14.rip, REG_RBX, 0x3ffffffu32);
    let s_15 = lemma_step_mov_ri(code, code_base, exts[(idx + 1) as int], s_14, 7usize, Width::W64, true, REG_RBX, 0x3ffffffu64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_14, s_15, 1);
    let rp_14_1 = s_14.rip; let rn_14_1 = s_15.rip;
    assert(rn_14_1 == code_base.wrapping_add(55u64)) by (bit_vector) requires rp_14_1 == code_base.wrapping_add(48u64), rn_14_1 == rp_14_1.wrapping_add(7u64);
    // [15] off=55 (len=3): mov    rax,QWORD PTR [rdx]
    lemma_mem_range_readable_subrange(s_15, r_ptr, 40, (r_ptr + 0u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 55, s_15.rip, REG_RAX, REG_RDX, 0i8, false);
    let s_16 = lemma_step_mov_rm64(code, code_base, exts[(idx + 2) as int], s_15, 3usize, REG_RAX, MemAddr { base: Some(REG_RDX), index: None, disp: 0i64, rip_rel: false }, (spec_reg64(s_15, REG_RDX) + 0u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_15, s_16, 2);
    let rp_15_2 = s_15.rip; let rn_15_2 = s_16.rip;
    assert(rn_15_2 == code_base.wrapping_add(58u64)) by (bit_vector) requires rp_15_2 == code_base.wrapping_add(55u64), rn_15_2 == rp_15_2.wrapping_add(3u64);
    // [16] off=58 (len=3): and    rax,rbx
    lemma_decode_alu_rr64(code, 58, s_16.rip, 0x21u8, AluOp::And, REG_RAX, REG_RBX);
    let s_17 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_16, 3usize, AluOp::And, Width::W64, true, REG_RAX, Operand::Reg(REG_RBX), spec_reg64(s_16, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_16, s_17, 3);
    let rp_16_3 = s_16.rip; let rn_16_3 = s_17.rip;
    assert(rn_16_3 == code_base.wrapping_add(61u64)) by (bit_vector) requires rp_16_3 == code_base.wrapping_add(58u64), rn_16_3 == rp_16_3.wrapping_add(3u64);
    // [17] off=61 (len=4): mov    r10,QWORD PTR [rdx+0x8]
    lemma_mem_range_readable_subrange(s_17, r_ptr, 40, (r_ptr + 8u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 61, s_17.rip, REG_R10, REG_RDX, 8i8, true);
    let s_18 = lemma_step_mov_rm64(code, code_base, exts[(idx + 4) as int], s_17, 4usize, REG_R10, MemAddr { base: Some(REG_RDX), index: None, disp: 8i64, rip_rel: false }, (spec_reg64(s_17, REG_RDX) + 8u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_17, s_18, 4);
    let rp_17_4 = s_17.rip; let rn_17_4 = s_18.rip;
    assert(rn_17_4 == code_base.wrapping_add(65u64)) by (bit_vector) requires rp_17_4 == code_base.wrapping_add(61u64), rn_17_4 == rp_17_4.wrapping_add(4u64);
    // [18] off=65 (len=3): and    r10,rbx
    lemma_decode_alu_rr64(code, 65, s_18.rip, 0x21u8, AluOp::And, REG_R10, REG_RBX);
    let s_19 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s_18, 3usize, AluOp::And, Width::W64, true, REG_R10, Operand::Reg(REG_RBX), spec_reg64(s_18, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_18, s_19, 5);
    let rp_18_5 = s_18.rip; let rn_18_5 = s_19.rip;
    assert(rn_18_5 == code_base.wrapping_add(68u64)) by (bit_vector) requires rp_18_5 == code_base.wrapping_add(65u64), rn_18_5 == rp_18_5.wrapping_add(3u64);
    // [19] off=68 (len=4): mov    r11,QWORD PTR [rdx+0x10]
    lemma_mem_range_readable_subrange(s_19, r_ptr, 40, (r_ptr + 16u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 68, s_19.rip, REG_R11, REG_RDX, 16i8, true);
    let s_20 = lemma_step_mov_rm64(code, code_base, exts[(idx + 6) as int], s_19, 4usize, REG_R11, MemAddr { base: Some(REG_RDX), index: None, disp: 16i64, rip_rel: false }, (spec_reg64(s_19, REG_RDX) + 16u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_19, s_20, 6);
    let rp_19_6 = s_19.rip; let rn_19_6 = s_20.rip;
    assert(rn_19_6 == code_base.wrapping_add(72u64)) by (bit_vector) requires rp_19_6 == code_base.wrapping_add(68u64), rn_19_6 == rp_19_6.wrapping_add(4u64);
    // [20] off=72 (len=3): and    r11,rbx
    lemma_decode_alu_rr64(code, 72, s_20.rip, 0x21u8, AluOp::And, REG_R11, REG_RBX);
    let s_21 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s_20, 3usize, AluOp::And, Width::W64, true, REG_R11, Operand::Reg(REG_RBX), spec_reg64(s_20, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_20, s_21, 7);
    let rp_20_7 = s_20.rip; let rn_20_7 = s_21.rip;
    assert(rn_20_7 == code_base.wrapping_add(75u64)) by (bit_vector) requires rp_20_7 == code_base.wrapping_add(72u64), rn_20_7 == rp_20_7.wrapping_add(3u64);
    // [21] off=75 (len=4): mov    r12,QWORD PTR [rdx+0x18]
    lemma_mem_range_readable_subrange(s_21, r_ptr, 40, (r_ptr + 24u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 75, s_21.rip, REG_R12, REG_RDX, 24i8, true);
    let s_22 = lemma_step_mov_rm64(code, code_base, exts[(idx + 8) as int], s_21, 4usize, REG_R12, MemAddr { base: Some(REG_RDX), index: None, disp: 24i64, rip_rel: false }, (spec_reg64(s_21, REG_RDX) + 24u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_21, s_22, 8);
    let rp_21_8 = s_21.rip; let rn_21_8 = s_22.rip;
    assert(rn_21_8 == code_base.wrapping_add(79u64)) by (bit_vector) requires rp_21_8 == code_base.wrapping_add(75u64), rn_21_8 == rp_21_8.wrapping_add(4u64);
    // [22] off=79 (len=3): and    r12,rbx
    lemma_decode_alu_rr64(code, 79, s_22.rip, 0x21u8, AluOp::And, REG_R12, REG_RBX);
    let s_23 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 9) as int], s_22, 3usize, AluOp::And, Width::W64, true, REG_R12, Operand::Reg(REG_RBX), spec_reg64(s_22, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_22, s_23, 9);
    let rp_22_9 = s_22.rip; let rn_22_9 = s_23.rip;
    assert(rn_22_9 == code_base.wrapping_add(82u64)) by (bit_vector) requires rp_22_9 == code_base.wrapping_add(79u64), rn_22_9 == rp_22_9.wrapping_add(3u64);
    // [23] off=82 (len=4): mov    rsi,QWORD PTR [rdx+0x20]
    lemma_mem_range_readable_subrange(s_23, r_ptr, 40, (r_ptr + 32u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 82, s_23.rip, REG_RSI, REG_RDX, 32i8, true);
    let s_24 = lemma_step_mov_rm64(code, code_base, exts[(idx + 10) as int], s_23, 4usize, REG_RSI, MemAddr { base: Some(REG_RDX), index: None, disp: 32i64, rip_rel: false }, (spec_reg64(s_23, REG_RDX) + 32u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_23, s_24, 10);
    let rp_23_10 = s_23.rip; let rn_23_10 = s_24.rip;
    assert(rn_23_10 == code_base.wrapping_add(86u64)) by (bit_vector) requires rp_23_10 == code_base.wrapping_add(82u64), rn_23_10 == rp_23_10.wrapping_add(4u64);
    // [24] off=86 (len=3): and    rsi,rbx
    lemma_decode_alu_rr64(code, 86, s_24.rip, 0x21u8, AluOp::And, REG_RSI, REG_RBX);
    let s_25 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 11) as int], s_24, 3usize, AluOp::And, Width::W64, true, REG_RSI, Operand::Reg(REG_RBX), spec_reg64(s_24, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_24, s_25, 11);
    let rp_24_11 = s_24.rip; let rn_24_11 = s_25.rip;
    assert(rn_24_11 == code_base.wrapping_add(89u64)) by (bit_vector) requires rp_24_11 == code_base.wrapping_add(86u64), rn_24_11 == rp_24_11.wrapping_add(3u64);
    s_25
}

proof fn lemma_p1305_pack_r_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 13 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(89u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 13) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(132u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_R13) == (((spec_reg64(s0, REG_R10) << 26u64) | spec_reg64(s0, REG_RAX)) & 0x0fff_ffff_ffffu64),
        spec_reg64(s, REG_R14) == ((((spec_reg64(s0, REG_R10) >> 18u64) | (spec_reg64(s0, REG_R11) << 8u64)) | (spec_reg64(s0, REG_R12) << 34u64)) & 0x0fff_ffff_ffffu64),
{
    let s_25 = s0;
    // [25] off=89 (len=3): mov    r13,r10
    lemma_decode_mov_rr64(code, 89, s_25.rip, REG_R13, REG_R10);
    let s_26 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_25, 3usize, REG_R13, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_25, s_26, 0);
    let rp_25_0 = s_25.rip; let rn_25_0 = s_26.rip;
    assert(rn_25_0 == code_base.wrapping_add(92u64)) by (bit_vector) requires rp_25_0 == code_base.wrapping_add(89u64), rn_25_0 == rp_25_0.wrapping_add(3u64);
    // [26] off=92 (len=4): shl    r13,0x1a
    lemma_decode_shift_ri64(code, 92, s_26.rip, ShiftOp::Shl, 4u8, REG_R13, 26u8, false);
    let s_27 = lemma_step_shift_imm64(code, code_base, exts[(idx + 1) as int], s_26, 4usize, ShiftOp::Shl, REG_R13, 26u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_26, s_27, 1);
    let rp_26_1 = s_26.rip; let rn_26_1 = s_27.rip;
    assert(rn_26_1 == code_base.wrapping_add(96u64)) by (bit_vector) requires rp_26_1 == code_base.wrapping_add(92u64), rn_26_1 == rp_26_1.wrapping_add(4u64);
    // [27] off=96 (len=3): or     r13,rax
    lemma_decode_alu_rr64(code, 96, s_27.rip, 0x09u8, AluOp::Or, REG_R13, REG_RAX);
    let s_28 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_27, 3usize, AluOp::Or, Width::W64, true, REG_R13, Operand::Reg(REG_RAX), spec_reg64(s_27, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_27, s_28, 2);
    let rp_27_2 = s_27.rip; let rn_27_2 = s_28.rip;
    assert(rn_27_2 == code_base.wrapping_add(99u64)) by (bit_vector) requires rp_27_2 == code_base.wrapping_add(96u64), rn_27_2 == rp_27_2.wrapping_add(3u64);
    // [28] off=99 (len=3): and    r13,rbp
    lemma_decode_alu_rr64(code, 99, s_28.rip, 0x21u8, AluOp::And, REG_R13, REG_RBP);
    let s_29 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_28, 3usize, AluOp::And, Width::W64, true, REG_R13, Operand::Reg(REG_RBP), spec_reg64(s_28, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_28, s_29, 3);
    let rp_28_3 = s_28.rip; let rn_28_3 = s_29.rip;
    assert(rn_28_3 == code_base.wrapping_add(102u64)) by (bit_vector) requires rp_28_3 == code_base.wrapping_add(99u64), rn_28_3 == rp_28_3.wrapping_add(3u64);
    // [29] off=102 (len=3): mov    r14,r10
    lemma_decode_mov_rr64(code, 102, s_29.rip, REG_R14, REG_R10);
    let s_30 = lemma_step_mov_rr64(code, code_base, exts[(idx + 4) as int], s_29, 3usize, REG_R14, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_29, s_30, 4);
    let rp_29_4 = s_29.rip; let rn_29_4 = s_30.rip;
    assert(rn_29_4 == code_base.wrapping_add(105u64)) by (bit_vector) requires rp_29_4 == code_base.wrapping_add(102u64), rn_29_4 == rp_29_4.wrapping_add(3u64);
    // [30] off=105 (len=4): shr    r14,0x12
    lemma_decode_shift_ri64(code, 105, s_30.rip, ShiftOp::Shr, 5u8, REG_R14, 18u8, false);
    let s_31 = lemma_step_shift_imm64(code, code_base, exts[(idx + 5) as int], s_30, 4usize, ShiftOp::Shr, REG_R14, 18u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_30, s_31, 5);
    let rp_30_5 = s_30.rip; let rn_30_5 = s_31.rip;
    assert(rn_30_5 == code_base.wrapping_add(109u64)) by (bit_vector) requires rp_30_5 == code_base.wrapping_add(105u64), rn_30_5 == rp_30_5.wrapping_add(4u64);
    // [31] off=109 (len=3): mov    rax,r11
    lemma_decode_mov_rr64(code, 109, s_31.rip, REG_RAX, REG_R11);
    let s_32 = lemma_step_mov_rr64(code, code_base, exts[(idx + 6) as int], s_31, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_31, s_32, 6);
    let rp_31_6 = s_31.rip; let rn_31_6 = s_32.rip;
    assert(rn_31_6 == code_base.wrapping_add(112u64)) by (bit_vector) requires rp_31_6 == code_base.wrapping_add(109u64), rn_31_6 == rp_31_6.wrapping_add(3u64);
    // [32] off=112 (len=4): shl    rax,0x8
    lemma_decode_shift_ri64(code, 112, s_32.rip, ShiftOp::Shl, 4u8, REG_RAX, 8u8, false);
    let s_33 = lemma_step_shift_imm64(code, code_base, exts[(idx + 7) as int], s_32, 4usize, ShiftOp::Shl, REG_RAX, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_32, s_33, 7);
    let rp_32_7 = s_32.rip; let rn_32_7 = s_33.rip;
    assert(rn_32_7 == code_base.wrapping_add(116u64)) by (bit_vector) requires rp_32_7 == code_base.wrapping_add(112u64), rn_32_7 == rp_32_7.wrapping_add(4u64);
    // [33] off=116 (len=3): or     r14,rax
    lemma_decode_alu_rr64(code, 116, s_33.rip, 0x09u8, AluOp::Or, REG_R14, REG_RAX);
    let s_34 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 8) as int], s_33, 3usize, AluOp::Or, Width::W64, true, REG_R14, Operand::Reg(REG_RAX), spec_reg64(s_33, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_33, s_34, 8);
    let rp_33_8 = s_33.rip; let rn_33_8 = s_34.rip;
    assert(rn_33_8 == code_base.wrapping_add(119u64)) by (bit_vector) requires rp_33_8 == code_base.wrapping_add(116u64), rn_33_8 == rp_33_8.wrapping_add(3u64);
    // [34] off=119 (len=3): mov    rax,r12
    lemma_decode_mov_rr64(code, 119, s_34.rip, REG_RAX, REG_R12);
    let s_35 = lemma_step_mov_rr64(code, code_base, exts[(idx + 9) as int], s_34, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_34, s_35, 9);
    let rp_34_9 = s_34.rip; let rn_34_9 = s_35.rip;
    assert(rn_34_9 == code_base.wrapping_add(122u64)) by (bit_vector) requires rp_34_9 == code_base.wrapping_add(119u64), rn_34_9 == rp_34_9.wrapping_add(3u64);
    // [35] off=122 (len=4): shl    rax,0x22
    lemma_decode_shift_ri64(code, 122, s_35.rip, ShiftOp::Shl, 4u8, REG_RAX, 34u8, false);
    let s_36 = lemma_step_shift_imm64(code, code_base, exts[(idx + 10) as int], s_35, 4usize, ShiftOp::Shl, REG_RAX, 34u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_35, s_36, 10);
    let rp_35_10 = s_35.rip; let rn_35_10 = s_36.rip;
    assert(rn_35_10 == code_base.wrapping_add(126u64)) by (bit_vector) requires rp_35_10 == code_base.wrapping_add(122u64), rn_35_10 == rp_35_10.wrapping_add(4u64);
    // [36] off=126 (len=3): or     r14,rax
    lemma_decode_alu_rr64(code, 126, s_36.rip, 0x09u8, AluOp::Or, REG_R14, REG_RAX);
    let s_37 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 11) as int], s_36, 3usize, AluOp::Or, Width::W64, true, REG_R14, Operand::Reg(REG_RAX), spec_reg64(s_36, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_36, s_37, 11);
    let rp_36_11 = s_36.rip; let rn_36_11 = s_37.rip;
    assert(rn_36_11 == code_base.wrapping_add(129u64)) by (bit_vector) requires rp_36_11 == code_base.wrapping_add(126u64), rn_36_11 == rp_36_11.wrapping_add(3u64);
    // [37] off=129 (len=3): and    r14,rbp
    lemma_decode_alu_rr64(code, 129, s_37.rip, 0x21u8, AluOp::And, REG_R14, REG_RBP);
    let s_38 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 12) as int], s_37, 3usize, AluOp::And, Width::W64, true, REG_R14, Operand::Reg(REG_RBP), spec_reg64(s_37, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_37, s_38, 12);
    let rp_37_12 = s_37.rip; let rn_37_12 = s_38.rip;
    assert(rn_37_12 == code_base.wrapping_add(132u64)) by (bit_vector) requires rp_37_12 == code_base.wrapping_add(129u64), rn_37_12 == rp_37_12.wrapping_add(3u64);
    s_38
}

proof fn lemma_p1305_pack_r_c(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 12 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(132u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_R14) as nat) < b44(),
        spec_reg64(s0, REG_R12) < 0x0400_0000u64,
        spec_reg64(s0, REG_RSI) < 0x0400_0000u64,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(175u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == (((spec_reg64(s0, REG_R12) >> 10u64) | (spec_reg64(s0, REG_RSI) << 16u64)) & (0x0fff_ffff_ffffu64 >> 2u64)),
        spec_reg64(s, REG_RSI) == (spec_reg64(s0, REG_R14) * 20u64) as u64,
        spec_reg64(s, REG_RDI) == (spec_reg64(s, REG_R15) * 20u64) as u64,
{
    let s_38 = s0;
    // [38] off=132 (len=3): mov    r15,r12
    lemma_decode_mov_rr64(code, 132, s_38.rip, REG_R15, REG_R12);
    let s_39 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_38, 3usize, REG_R15, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_38, s_39, 0);
    let rp_38_0 = s_38.rip; let rn_38_0 = s_39.rip;
    assert(rn_38_0 == code_base.wrapping_add(135u64)) by (bit_vector) requires rp_38_0 == code_base.wrapping_add(132u64), rn_38_0 == rp_38_0.wrapping_add(3u64);
    // [39] off=135 (len=4): shr    r15,0xa
    lemma_decode_shift_ri64(code, 135, s_39.rip, ShiftOp::Shr, 5u8, REG_R15, 10u8, false);
    let s_40 = lemma_step_shift_imm64(code, code_base, exts[(idx + 1) as int], s_39, 4usize, ShiftOp::Shr, REG_R15, 10u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_39, s_40, 1);
    let rp_39_1 = s_39.rip; let rn_39_1 = s_40.rip;
    assert(rn_39_1 == code_base.wrapping_add(139u64)) by (bit_vector) requires rp_39_1 == code_base.wrapping_add(135u64), rn_39_1 == rp_39_1.wrapping_add(4u64);
    // [40] off=139 (len=3): mov    rax,rsi
    lemma_decode_mov_rr64(code, 139, s_40.rip, REG_RAX, REG_RSI);
    let s_41 = lemma_step_mov_rr64(code, code_base, exts[(idx + 2) as int], s_40, 3usize, REG_RAX, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_40, s_41, 2);
    let rp_40_2 = s_40.rip; let rn_40_2 = s_41.rip;
    assert(rn_40_2 == code_base.wrapping_add(142u64)) by (bit_vector) requires rp_40_2 == code_base.wrapping_add(139u64), rn_40_2 == rp_40_2.wrapping_add(3u64);
    // [41] off=142 (len=4): shl    rax,0x10
    lemma_decode_shift_ri64(code, 142, s_41.rip, ShiftOp::Shl, 4u8, REG_RAX, 16u8, false);
    let s_42 = lemma_step_shift_imm64(code, code_base, exts[(idx + 3) as int], s_41, 4usize, ShiftOp::Shl, REG_RAX, 16u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_41, s_42, 3);
    let rp_41_3 = s_41.rip; let rn_41_3 = s_42.rip;
    assert(rn_41_3 == code_base.wrapping_add(146u64)) by (bit_vector) requires rp_41_3 == code_base.wrapping_add(142u64), rn_41_3 == rp_41_3.wrapping_add(4u64);
    // [42] off=146 (len=3): or     r15,rax
    lemma_decode_alu_rr64(code, 146, s_42.rip, 0x09u8, AluOp::Or, REG_R15, REG_RAX);
    let s_43 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s_42, 3usize, AluOp::Or, Width::W64, true, REG_R15, Operand::Reg(REG_RAX), spec_reg64(s_42, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_42, s_43, 4);
    let rp_42_4 = s_42.rip; let rn_42_4 = s_43.rip;
    assert(rn_42_4 == code_base.wrapping_add(149u64)) by (bit_vector) requires rp_42_4 == code_base.wrapping_add(146u64), rn_42_4 == rp_42_4.wrapping_add(3u64);
    // [43] off=149 (len=3): mov    rax,rbp
    lemma_decode_mov_rr64(code, 149, s_43.rip, REG_RAX, REG_RBP);
    let s_44 = lemma_step_mov_rr64(code, code_base, exts[(idx + 5) as int], s_43, 3usize, REG_RAX, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_43, s_44, 5);
    let rp_43_5 = s_43.rip; let rn_43_5 = s_44.rip;
    assert(rn_43_5 == code_base.wrapping_add(152u64)) by (bit_vector) requires rp_43_5 == code_base.wrapping_add(149u64), rn_43_5 == rp_43_5.wrapping_add(3u64);
    // [44] off=152 (len=4): shr    rax,0x2
    lemma_decode_shift_ri64(code, 152, s_44.rip, ShiftOp::Shr, 5u8, REG_RAX, 2u8, false);
    let s_45 = lemma_step_shift_imm64(code, code_base, exts[(idx + 6) as int], s_44, 4usize, ShiftOp::Shr, REG_RAX, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_44, s_45, 6);
    let rp_44_6 = s_44.rip; let rn_44_6 = s_45.rip;
    assert(rn_44_6 == code_base.wrapping_add(156u64)) by (bit_vector) requires rp_44_6 == code_base.wrapping_add(152u64), rn_44_6 == rp_44_6.wrapping_add(4u64);
    // [45] off=156 (len=3): and    r15,rax
    lemma_decode_alu_rr64(code, 156, s_45.rip, 0x21u8, AluOp::And, REG_R15, REG_RAX);
    let s_46 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s_45, 3usize, AluOp::And, Width::W64, true, REG_R15, Operand::Reg(REG_RAX), spec_reg64(s_45, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_45, s_46, 7);
    let rp_45_7 = s_45.rip; let rn_45_7 = s_46.rip;
    assert(rn_45_7 == code_base.wrapping_add(159u64)) by (bit_vector) requires rp_45_7 == code_base.wrapping_add(156u64), rn_45_7 == rp_45_7.wrapping_add(3u64);
    // [46] off=159 (len=4): lea    rsi,[r14+r14*4]
    assert((REG_R14 & 7u8) != 5u8) by (bit_vector);
    lemma_decode_lea_r64_sib_x4(code, 159, s_46.rip, REG_RSI, REG_R14, REG_R14);
    let s_47 = lemma_step_lea64(code, code_base, exts[(idx + 8) as int], s_46, 4usize, REG_RSI, MemAddr { base: Some(REG_R14), index: Some((REG_R14, 4u8)), disp: 0i64, rip_rel: false }, spec_reg64(s_46, REG_R14).wrapping_add(spec_reg64(s_46, REG_R14).wrapping_mul(4u64)));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_46, s_47, 8);
    let rp_46_8 = s_46.rip; let rn_46_8 = s_47.rip;
    assert(rn_46_8 == code_base.wrapping_add(163u64)) by (bit_vector) requires rp_46_8 == code_base.wrapping_add(159u64), rn_46_8 == rp_46_8.wrapping_add(4u64);
    // [47] off=163 (len=4): shl    rsi,0x2
    lemma_decode_shift_ri64(code, 163, s_47.rip, ShiftOp::Shl, 4u8, REG_RSI, 2u8, false);
    let s_48 = lemma_step_shift_imm64(code, code_base, exts[(idx + 9) as int], s_47, 4usize, ShiftOp::Shl, REG_RSI, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_47, s_48, 9);
    let rp_47_9 = s_47.rip; let rn_47_9 = s_48.rip;
    assert(rn_47_9 == code_base.wrapping_add(167u64)) by (bit_vector) requires rp_47_9 == code_base.wrapping_add(163u64), rn_47_9 == rp_47_9.wrapping_add(4u64);
    // [48] off=167 (len=4): lea    rdi,[r15+r15*4]
    assert((REG_R15 & 7u8) != 5u8) by (bit_vector);
    lemma_decode_lea_r64_sib_x4(code, 167, s_48.rip, REG_RDI, REG_R15, REG_R15);
    let s_49 = lemma_step_lea64(code, code_base, exts[(idx + 10) as int], s_48, 4usize, REG_RDI, MemAddr { base: Some(REG_R15), index: Some((REG_R15, 4u8)), disp: 0i64, rip_rel: false }, spec_reg64(s_48, REG_R15).wrapping_add(spec_reg64(s_48, REG_R15).wrapping_mul(4u64)));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_48, s_49, 10);
    let rp_48_10 = s_48.rip; let rn_48_10 = s_49.rip;
    assert(rn_48_10 == code_base.wrapping_add(171u64)) by (bit_vector) requires rp_48_10 == code_base.wrapping_add(167u64), rn_48_10 == rp_48_10.wrapping_add(4u64);
    // [49] off=171 (len=4): shl    rdi,0x2
    lemma_decode_shift_ri64(code, 171, s_49.rip, ShiftOp::Shl, 4u8, REG_RDI, 2u8, false);
    let s_50 = lemma_step_shift_imm64(code, code_base, exts[(idx + 11) as int], s_49, 4usize, ShiftOp::Shl, REG_RDI, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_49, s_50, 11);
    let rp_49_11 = s_49.rip; let rn_49_11 = s_50.rip;
    assert(rn_49_11 == code_base.wrapping_add(175u64)) by (bit_vector) requires rp_49_11 == code_base.wrapping_add(171u64), rn_49_11 == rp_49_11.wrapping_add(4u64);
    assert(spec_reg64(s_50, REG_RSI) == (spec_reg64(s0, REG_R14) * 20u64) as u64) by {
        let u = spec_reg64(s0, REG_R14);
        assert((u.wrapping_add(u.wrapping_mul(4u64)) << 2u64) == (u * 20u64) as u64) by (bit_vector)
            requires u < 0x1000_0000_0000u64;
    };
    assert(spec_reg64(s_50, REG_RDI) == (spec_reg64(s_50, REG_R15) * 20u64) as u64) by {
        let v = spec_reg64(s_50, REG_R15);
        let r12_0 = spec_reg64(s0, REG_R12);
        let rsi_0 = spec_reg64(s0, REG_RSI);
        assert(v < 0x0400_0000_0000u64) by (bit_vector)
            requires v == (((r12_0 >> 10u64) | (rsi_0 << 16u64)) & (0x0fff_ffff_ffffu64 >> 2u64));
        assert((v.wrapping_add(v.wrapping_mul(4u64)) << 2u64) == (v * 20u64) as u64) by (bit_vector)
            requires v < 0x0400_0000_0000u64;
    };
    s_50
}

proof fn lemma_p1305_pack_r(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 37 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(38u64),
        (spec_reg64(s0, REG_RDX) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 37) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(175u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_p1305_r_ready(s, spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX))),
{
    let r = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX));
    let rx0 = r[0]; let rx1 = r[1]; let rx2 = r[2]; let rx3 = r[3]; let rx4 = r[4];
    let r0 = rx0 & 0x03ff_ffffu64;
    let r1 = rx1 & 0x03ff_ffffu64;
    let r2 = rx2 & 0x03ff_ffffu64;
    let r3 = rx3 & 0x03ff_ffffu64;
    let r4 = rx4 & 0x03ff_ffffu64;
    assert(r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64
        && r3 < 0x0400_0000u64 && r4 < 0x0400_0000u64) by (bit_vector)
        requires r0 == (rx0 & 0x03ff_ffffu64), r1 == (rx1 & 0x03ff_ffffu64),
            r2 == (rx2 & 0x03ff_ffffu64), r3 == (rx3 & 0x03ff_ffffu64),
            r4 == (rx4 & 0x03ff_ffffu64);
    lemma_poly1305_pack_r(r0, r1, r2, r3, r4);
    let s1 = lemma_p1305_pack_r_a(code, code_base, exts, idx, s0);
    let s2 = lemma_p1305_pack_r_b(code, code_base, exts, idx + 12, s1);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 12, 13);
    let s3 = lemma_p1305_pack_r_c(code, code_base, exts, idx + 25, s2);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 25, 12);
    s3
}

proof fn lemma_p1305_pack_h_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 14 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(175u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_RCX) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 14) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(226u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s, REG_RBX) == 0x07ff_ffffu64,
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        ({
            let h = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
            let h0 = h[0] & 0x07ff_ffffu64;
            let h1 = h[1] & 0x07ff_ffffu64;
            let h2 = h[2] & 0x07ff_ffffu64;
            let a0 = h0.wrapping_add(h1 << 26u64);
            spec_reg64(s, REG_R10) == (a0 & 0x0fff_ffff_ffffu64)
                && spec_reg64(s, REG_R11) == (h2 << 8u64).wrapping_add(a0 >> 44u64)
        }),
{
    let h_ptr = spec_reg64(s0, REG_RCX);
    let s_50 = s0;
    // [50] off=175 (len=7): mov    rbx,0x7ffffff
    assert((0x7ffffffu32 & 0xffu32) as u8 == 0xffu8 && ((0x7ffffffu32 >> 8u32) & 0xffu32) as u8 == 0xffu8 && ((0x7ffffffu32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0x7ffffffu32 >> 24u32) & 0xffu32) as u8 == 0x7u8) by (bit_vector);
    lemma_decode_mov_r64_imm32_c7(code, 175, s_50.rip, REG_RBX, 0x7ffffffu32);
    let s_51 = lemma_step_mov_ri(code, code_base, exts[(idx + 0) as int], s_50, 7usize, Width::W64, true, REG_RBX, 0x7ffffffu64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_50, s_51, 0);
    let rp_50_0 = s_50.rip; let rn_50_0 = s_51.rip;
    assert(rn_50_0 == code_base.wrapping_add(182u64)) by (bit_vector) requires rp_50_0 == code_base.wrapping_add(175u64), rn_50_0 == rp_50_0.wrapping_add(7u64);
    // [51] off=182 (len=3): mov    r10,QWORD PTR [rcx]
    lemma_mem_range_readable_subrange(s_51, h_ptr, 40, (h_ptr + 0u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 182, s_51.rip, REG_R10, REG_RCX, 0i8, false);
    let s_52 = lemma_step_mov_rm64(code, code_base, exts[(idx + 1) as int], s_51, 3usize, REG_R10, MemAddr { base: Some(REG_RCX), index: None, disp: 0i64, rip_rel: false }, (spec_reg64(s_51, REG_RCX) + 0u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_51, s_52, 1);
    let rp_51_1 = s_51.rip; let rn_51_1 = s_52.rip;
    assert(rn_51_1 == code_base.wrapping_add(185u64)) by (bit_vector) requires rp_51_1 == code_base.wrapping_add(182u64), rn_51_1 == rp_51_1.wrapping_add(3u64);
    // [52] off=185 (len=3): and    r10,rbx
    lemma_decode_alu_rr64(code, 185, s_52.rip, 0x21u8, AluOp::And, REG_R10, REG_RBX);
    let s_53 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_52, 3usize, AluOp::And, Width::W64, true, REG_R10, Operand::Reg(REG_RBX), spec_reg64(s_52, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_52, s_53, 2);
    let rp_52_2 = s_52.rip; let rn_52_2 = s_53.rip;
    assert(rn_52_2 == code_base.wrapping_add(188u64)) by (bit_vector) requires rp_52_2 == code_base.wrapping_add(185u64), rn_52_2 == rp_52_2.wrapping_add(3u64);
    // [53] off=188 (len=4): mov    rax,QWORD PTR [rcx+0x8]
    lemma_mem_range_readable_subrange(s_53, h_ptr, 40, (h_ptr + 8u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 188, s_53.rip, REG_RAX, REG_RCX, 8i8, true);
    let s_54 = lemma_step_mov_rm64(code, code_base, exts[(idx + 3) as int], s_53, 4usize, REG_RAX, MemAddr { base: Some(REG_RCX), index: None, disp: 8i64, rip_rel: false }, (spec_reg64(s_53, REG_RCX) + 8u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_53, s_54, 3);
    let rp_53_3 = s_53.rip; let rn_53_3 = s_54.rip;
    assert(rn_53_3 == code_base.wrapping_add(192u64)) by (bit_vector) requires rp_53_3 == code_base.wrapping_add(188u64), rn_53_3 == rp_53_3.wrapping_add(4u64);
    // [54] off=192 (len=3): and    rax,rbx
    lemma_decode_alu_rr64(code, 192, s_54.rip, 0x21u8, AluOp::And, REG_RAX, REG_RBX);
    let s_55 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s_54, 3usize, AluOp::And, Width::W64, true, REG_RAX, Operand::Reg(REG_RBX), spec_reg64(s_54, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_54, s_55, 4);
    let rp_54_4 = s_54.rip; let rn_54_4 = s_55.rip;
    assert(rn_54_4 == code_base.wrapping_add(195u64)) by (bit_vector) requires rp_54_4 == code_base.wrapping_add(192u64), rn_54_4 == rp_54_4.wrapping_add(3u64);
    // [55] off=195 (len=4): shl    rax,0x1a
    lemma_decode_shift_ri64(code, 195, s_55.rip, ShiftOp::Shl, 4u8, REG_RAX, 26u8, false);
    let s_56 = lemma_step_shift_imm64(code, code_base, exts[(idx + 5) as int], s_55, 4usize, ShiftOp::Shl, REG_RAX, 26u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_55, s_56, 5);
    let rp_55_5 = s_55.rip; let rn_55_5 = s_56.rip;
    assert(rn_55_5 == code_base.wrapping_add(199u64)) by (bit_vector) requires rp_55_5 == code_base.wrapping_add(195u64), rn_55_5 == rp_55_5.wrapping_add(4u64);
    // [56] off=199 (len=3): add    r10,rax
    lemma_decode_alu_rr64(code, 199, s_56.rip, 0x01u8, AluOp::Add, REG_R10, REG_RAX);
    let s_57 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s_56, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RAX), spec_reg64(s_56, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_56, s_57, 6);
    let rp_56_6 = s_56.rip; let rn_56_6 = s_57.rip;
    assert(rn_56_6 == code_base.wrapping_add(202u64)) by (bit_vector) requires rp_56_6 == code_base.wrapping_add(199u64), rn_56_6 == rp_56_6.wrapping_add(3u64);
    // [57] off=202 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 202, s_57.rip, REG_RAX, REG_R10);
    let s_58 = lemma_step_mov_rr64(code, code_base, exts[(idx + 7) as int], s_57, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_57, s_58, 7);
    let rp_57_7 = s_57.rip; let rn_57_7 = s_58.rip;
    assert(rn_57_7 == code_base.wrapping_add(205u64)) by (bit_vector) requires rp_57_7 == code_base.wrapping_add(202u64), rn_57_7 == rp_57_7.wrapping_add(3u64);
    // [58] off=205 (len=4): shr    rax,0x2c
    lemma_decode_shift_ri64(code, 205, s_58.rip, ShiftOp::Shr, 5u8, REG_RAX, 44u8, false);
    let s_59 = lemma_step_shift_imm64(code, code_base, exts[(idx + 8) as int], s_58, 4usize, ShiftOp::Shr, REG_RAX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_58, s_59, 8);
    let rp_58_8 = s_58.rip; let rn_58_8 = s_59.rip;
    assert(rn_58_8 == code_base.wrapping_add(209u64)) by (bit_vector) requires rp_58_8 == code_base.wrapping_add(205u64), rn_58_8 == rp_58_8.wrapping_add(4u64);
    // [59] off=209 (len=3): and    r10,rbp
    lemma_decode_alu_rr64(code, 209, s_59.rip, 0x21u8, AluOp::And, REG_R10, REG_RBP);
    let s_60 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 9) as int], s_59, 3usize, AluOp::And, Width::W64, true, REG_R10, Operand::Reg(REG_RBP), spec_reg64(s_59, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_59, s_60, 9);
    let rp_59_9 = s_59.rip; let rn_59_9 = s_60.rip;
    assert(rn_59_9 == code_base.wrapping_add(212u64)) by (bit_vector) requires rp_59_9 == code_base.wrapping_add(209u64), rn_59_9 == rp_59_9.wrapping_add(3u64);
    // [60] off=212 (len=4): mov    r11,QWORD PTR [rcx+0x10]
    lemma_mem_range_readable_subrange(s_60, h_ptr, 40, (h_ptr + 16u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 212, s_60.rip, REG_R11, REG_RCX, 16i8, true);
    let s_61 = lemma_step_mov_rm64(code, code_base, exts[(idx + 10) as int], s_60, 4usize, REG_R11, MemAddr { base: Some(REG_RCX), index: None, disp: 16i64, rip_rel: false }, (spec_reg64(s_60, REG_RCX) + 16u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_60, s_61, 10);
    let rp_60_10 = s_60.rip; let rn_60_10 = s_61.rip;
    assert(rn_60_10 == code_base.wrapping_add(216u64)) by (bit_vector) requires rp_60_10 == code_base.wrapping_add(212u64), rn_60_10 == rp_60_10.wrapping_add(4u64);
    // [61] off=216 (len=3): and    r11,rbx
    lemma_decode_alu_rr64(code, 216, s_61.rip, 0x21u8, AluOp::And, REG_R11, REG_RBX);
    let s_62 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 11) as int], s_61, 3usize, AluOp::And, Width::W64, true, REG_R11, Operand::Reg(REG_RBX), spec_reg64(s_61, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_61, s_62, 11);
    let rp_61_11 = s_61.rip; let rn_61_11 = s_62.rip;
    assert(rn_61_11 == code_base.wrapping_add(219u64)) by (bit_vector) requires rp_61_11 == code_base.wrapping_add(216u64), rn_61_11 == rp_61_11.wrapping_add(3u64);
    // [62] off=219 (len=4): shl    r11,0x8
    lemma_decode_shift_ri64(code, 219, s_62.rip, ShiftOp::Shl, 4u8, REG_R11, 8u8, false);
    let s_63 = lemma_step_shift_imm64(code, code_base, exts[(idx + 12) as int], s_62, 4usize, ShiftOp::Shl, REG_R11, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_62, s_63, 12);
    let rp_62_12 = s_62.rip; let rn_62_12 = s_63.rip;
    assert(rn_62_12 == code_base.wrapping_add(223u64)) by (bit_vector) requires rp_62_12 == code_base.wrapping_add(219u64), rn_62_12 == rp_62_12.wrapping_add(4u64);
    // [63] off=223 (len=3): add    r11,rax
    lemma_decode_alu_rr64(code, 223, s_63.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_64 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 13) as int], s_63, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_63, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_63, s_64, 13);
    let rp_63_13 = s_63.rip; let rn_63_13 = s_64.rip;
    assert(rn_63_13 == code_base.wrapping_add(226u64)) by (bit_vector) requires rp_63_13 == code_base.wrapping_add(223u64), rn_63_13 == rp_63_13.wrapping_add(3u64);
    s_64
}

proof fn lemma_p1305_pack_h_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 11 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(226u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s0, REG_RBX) == 0x07ff_ffffu64,
        (spec_reg64(s0, REG_RCX) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 11) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(264u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        ({
            let h = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
            let h3 = h[3] & 0x07ff_ffffu64;
            let h4 = h[4] & 0x07ff_ffffu64;
            let a1 = spec_reg64(s0, REG_R11).wrapping_add(h3 << 34u64);
            spec_reg64(s, REG_R11) == (a1 & 0x0fff_ffff_ffffu64)
                && spec_reg64(s, REG_R12) == (h4 << 16u64).wrapping_add(a1 >> 44u64)
        }),
{
    let h_ptr = spec_reg64(s0, REG_RCX);
    let s_64 = s0;
    // [64] off=226 (len=4): mov    rax,QWORD PTR [rcx+0x18]
    lemma_mem_range_readable_subrange(s_64, h_ptr, 40, (h_ptr + 24u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 226, s_64.rip, REG_RAX, REG_RCX, 24i8, true);
    let s_65 = lemma_step_mov_rm64(code, code_base, exts[(idx + 0) as int], s_64, 4usize, REG_RAX, MemAddr { base: Some(REG_RCX), index: None, disp: 24i64, rip_rel: false }, (spec_reg64(s_64, REG_RCX) + 24u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_64, s_65, 0);
    let rp_64_0 = s_64.rip; let rn_64_0 = s_65.rip;
    assert(rn_64_0 == code_base.wrapping_add(230u64)) by (bit_vector) requires rp_64_0 == code_base.wrapping_add(226u64), rn_64_0 == rp_64_0.wrapping_add(4u64);
    // [65] off=230 (len=3): and    rax,rbx
    lemma_decode_alu_rr64(code, 230, s_65.rip, 0x21u8, AluOp::And, REG_RAX, REG_RBX);
    let s_66 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s_65, 3usize, AluOp::And, Width::W64, true, REG_RAX, Operand::Reg(REG_RBX), spec_reg64(s_65, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_65, s_66, 1);
    let rp_65_1 = s_65.rip; let rn_65_1 = s_66.rip;
    assert(rn_65_1 == code_base.wrapping_add(233u64)) by (bit_vector) requires rp_65_1 == code_base.wrapping_add(230u64), rn_65_1 == rp_65_1.wrapping_add(3u64);
    // [66] off=233 (len=4): shl    rax,0x22
    lemma_decode_shift_ri64(code, 233, s_66.rip, ShiftOp::Shl, 4u8, REG_RAX, 34u8, false);
    let s_67 = lemma_step_shift_imm64(code, code_base, exts[(idx + 2) as int], s_66, 4usize, ShiftOp::Shl, REG_RAX, 34u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_66, s_67, 2);
    let rp_66_2 = s_66.rip; let rn_66_2 = s_67.rip;
    assert(rn_66_2 == code_base.wrapping_add(237u64)) by (bit_vector) requires rp_66_2 == code_base.wrapping_add(233u64), rn_66_2 == rp_66_2.wrapping_add(4u64);
    // [67] off=237 (len=3): add    r11,rax
    lemma_decode_alu_rr64(code, 237, s_67.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_68 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_67, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_67, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_67, s_68, 3);
    let rp_67_3 = s_67.rip; let rn_67_3 = s_68.rip;
    assert(rn_67_3 == code_base.wrapping_add(240u64)) by (bit_vector) requires rp_67_3 == code_base.wrapping_add(237u64), rn_67_3 == rp_67_3.wrapping_add(3u64);
    // [68] off=240 (len=3): mov    rax,r11
    lemma_decode_mov_rr64(code, 240, s_68.rip, REG_RAX, REG_R11);
    let s_69 = lemma_step_mov_rr64(code, code_base, exts[(idx + 4) as int], s_68, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_68, s_69, 4);
    let rp_68_4 = s_68.rip; let rn_68_4 = s_69.rip;
    assert(rn_68_4 == code_base.wrapping_add(243u64)) by (bit_vector) requires rp_68_4 == code_base.wrapping_add(240u64), rn_68_4 == rp_68_4.wrapping_add(3u64);
    // [69] off=243 (len=4): shr    rax,0x2c
    lemma_decode_shift_ri64(code, 243, s_69.rip, ShiftOp::Shr, 5u8, REG_RAX, 44u8, false);
    let s_70 = lemma_step_shift_imm64(code, code_base, exts[(idx + 5) as int], s_69, 4usize, ShiftOp::Shr, REG_RAX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_69, s_70, 5);
    let rp_69_5 = s_69.rip; let rn_69_5 = s_70.rip;
    assert(rn_69_5 == code_base.wrapping_add(247u64)) by (bit_vector) requires rp_69_5 == code_base.wrapping_add(243u64), rn_69_5 == rp_69_5.wrapping_add(4u64);
    // [70] off=247 (len=3): and    r11,rbp
    lemma_decode_alu_rr64(code, 247, s_70.rip, 0x21u8, AluOp::And, REG_R11, REG_RBP);
    let s_71 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s_70, 3usize, AluOp::And, Width::W64, true, REG_R11, Operand::Reg(REG_RBP), spec_reg64(s_70, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_70, s_71, 6);
    let rp_70_6 = s_70.rip; let rn_70_6 = s_71.rip;
    assert(rn_70_6 == code_base.wrapping_add(250u64)) by (bit_vector) requires rp_70_6 == code_base.wrapping_add(247u64), rn_70_6 == rp_70_6.wrapping_add(3u64);
    // [71] off=250 (len=4): mov    r12,QWORD PTR [rcx+0x20]
    lemma_mem_range_readable_subrange(s_71, h_ptr, 40, (h_ptr + 32u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 250, s_71.rip, REG_R12, REG_RCX, 32i8, true);
    let s_72 = lemma_step_mov_rm64(code, code_base, exts[(idx + 7) as int], s_71, 4usize, REG_R12, MemAddr { base: Some(REG_RCX), index: None, disp: 32i64, rip_rel: false }, (spec_reg64(s_71, REG_RCX) + 32u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_71, s_72, 7);
    let rp_71_7 = s_71.rip; let rn_71_7 = s_72.rip;
    assert(rn_71_7 == code_base.wrapping_add(254u64)) by (bit_vector) requires rp_71_7 == code_base.wrapping_add(250u64), rn_71_7 == rp_71_7.wrapping_add(4u64);
    // [72] off=254 (len=3): and    r12,rbx
    lemma_decode_alu_rr64(code, 254, s_72.rip, 0x21u8, AluOp::And, REG_R12, REG_RBX);
    let s_73 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 8) as int], s_72, 3usize, AluOp::And, Width::W64, true, REG_R12, Operand::Reg(REG_RBX), spec_reg64(s_72, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_72, s_73, 8);
    let rp_72_8 = s_72.rip; let rn_72_8 = s_73.rip;
    assert(rn_72_8 == code_base.wrapping_add(257u64)) by (bit_vector) requires rp_72_8 == code_base.wrapping_add(254u64), rn_72_8 == rp_72_8.wrapping_add(3u64);
    // [73] off=257 (len=4): shl    r12,0x10
    lemma_decode_shift_ri64(code, 257, s_73.rip, ShiftOp::Shl, 4u8, REG_R12, 16u8, false);
    let s_74 = lemma_step_shift_imm64(code, code_base, exts[(idx + 9) as int], s_73, 4usize, ShiftOp::Shl, REG_R12, 16u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_73, s_74, 9);
    let rp_73_9 = s_73.rip; let rn_73_9 = s_74.rip;
    assert(rn_73_9 == code_base.wrapping_add(261u64)) by (bit_vector) requires rp_73_9 == code_base.wrapping_add(257u64), rn_73_9 == rp_73_9.wrapping_add(4u64);
    // [74] off=261 (len=3): add    r12,rax
    lemma_decode_alu_rr64(code, 261, s_74.rip, 0x01u8, AluOp::Add, REG_R12, REG_RAX);
    let s_75 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 10) as int], s_74, 3usize, AluOp::Add, Width::W64, true, REG_R12, Operand::Reg(REG_RAX), spec_reg64(s_74, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_74, s_75, 10);
    let rp_74_10 = s_74.rip; let rn_74_10 = s_75.rip;
    assert(rn_74_10 == code_base.wrapping_add(264u64)) by (bit_vector) requires rp_74_10 == code_base.wrapping_add(261u64), rn_74_10 == rp_74_10.wrapping_add(3u64);
    s_75
}

proof fn lemma_p1305_pack_h_c(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 11 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(264u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_R12) >> 42u64) <= 3u64,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 11) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(301u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        ({
            let c2 = spec_reg64(s0, REG_R12) >> 42u64;
            let b0 = spec_reg64(s0, REG_R10).wrapping_add(c2.wrapping_add(c2 << 2u64));
            spec_reg64(s, REG_R12) == (spec_reg64(s0, REG_R12) & (0x0fff_ffff_ffffu64 >> 2u64))
                && spec_reg64(s, REG_R10) == (b0 & 0x0fff_ffff_ffffu64)
                && spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11).wrapping_add(b0 >> 44u64)
        }),
{
    let s_75 = s0;
    // [75] off=264 (len=3): mov    rcx,rbp
    lemma_decode_mov_rr64(code, 264, s_75.rip, REG_RCX, REG_RBP);
    let s_76 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_75, 3usize, REG_RCX, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_75, s_76, 0);
    let rp_75_0 = s_75.rip; let rn_75_0 = s_76.rip;
    assert(rn_75_0 == code_base.wrapping_add(267u64)) by (bit_vector) requires rp_75_0 == code_base.wrapping_add(264u64), rn_75_0 == rp_75_0.wrapping_add(3u64);
    // [76] off=267 (len=4): shr    rcx,0x2
    lemma_decode_shift_ri64(code, 267, s_76.rip, ShiftOp::Shr, 5u8, REG_RCX, 2u8, false);
    let s_77 = lemma_step_shift_imm64(code, code_base, exts[(idx + 1) as int], s_76, 4usize, ShiftOp::Shr, REG_RCX, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_76, s_77, 1);
    let rp_76_1 = s_76.rip; let rn_76_1 = s_77.rip;
    assert(rn_76_1 == code_base.wrapping_add(271u64)) by (bit_vector) requires rp_76_1 == code_base.wrapping_add(267u64), rn_76_1 == rp_76_1.wrapping_add(4u64);
    // [77] off=271 (len=3): mov    rax,r12
    lemma_decode_mov_rr64(code, 271, s_77.rip, REG_RAX, REG_R12);
    let s_78 = lemma_step_mov_rr64(code, code_base, exts[(idx + 2) as int], s_77, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_77, s_78, 2);
    let rp_77_2 = s_77.rip; let rn_77_2 = s_78.rip;
    assert(rn_77_2 == code_base.wrapping_add(274u64)) by (bit_vector) requires rp_77_2 == code_base.wrapping_add(271u64), rn_77_2 == rp_77_2.wrapping_add(3u64);
    // [78] off=274 (len=4): shr    rax,0x2a
    lemma_decode_shift_ri64(code, 274, s_78.rip, ShiftOp::Shr, 5u8, REG_RAX, 42u8, false);
    let s_79 = lemma_step_shift_imm64(code, code_base, exts[(idx + 3) as int], s_78, 4usize, ShiftOp::Shr, REG_RAX, 42u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_78, s_79, 3);
    let rp_78_3 = s_78.rip; let rn_78_3 = s_79.rip;
    assert(rn_78_3 == code_base.wrapping_add(278u64)) by (bit_vector) requires rp_78_3 == code_base.wrapping_add(274u64), rn_78_3 == rp_78_3.wrapping_add(4u64);
    // [79] off=278 (len=3): and    r12,rcx
    lemma_decode_alu_rr64(code, 278, s_79.rip, 0x21u8, AluOp::And, REG_R12, REG_RCX);
    let s_80 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s_79, 3usize, AluOp::And, Width::W64, true, REG_R12, Operand::Reg(REG_RCX), spec_reg64(s_79, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_79, s_80, 4);
    let rp_79_4 = s_79.rip; let rn_79_4 = s_80.rip;
    assert(rn_79_4 == code_base.wrapping_add(281u64)) by (bit_vector) requires rp_79_4 == code_base.wrapping_add(278u64), rn_79_4 == rp_79_4.wrapping_add(3u64);
    // [80] off=281 (len=4): lea    rax,[rax+rax*4]
    assert((REG_RAX & 7u8) != 5u8) by (bit_vector);
    lemma_decode_lea_r64_sib_x4(code, 281, s_80.rip, REG_RAX, REG_RAX, REG_RAX);
    let s_81 = lemma_step_lea64(code, code_base, exts[(idx + 5) as int], s_80, 4usize, REG_RAX, MemAddr { base: Some(REG_RAX), index: Some((REG_RAX, 4u8)), disp: 0i64, rip_rel: false }, spec_reg64(s_80, REG_RAX).wrapping_add(spec_reg64(s_80, REG_RAX).wrapping_mul(4u64)));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_80, s_81, 5);
    let rp_80_5 = s_80.rip; let rn_80_5 = s_81.rip;
    assert(rn_80_5 == code_base.wrapping_add(285u64)) by (bit_vector) requires rp_80_5 == code_base.wrapping_add(281u64), rn_80_5 == rp_80_5.wrapping_add(4u64);
    // [81] off=285 (len=3): add    r10,rax
    lemma_decode_alu_rr64(code, 285, s_81.rip, 0x01u8, AluOp::Add, REG_R10, REG_RAX);
    let s_82 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s_81, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RAX), spec_reg64(s_81, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_81, s_82, 6);
    let rp_81_6 = s_81.rip; let rn_81_6 = s_82.rip;
    assert(rn_81_6 == code_base.wrapping_add(288u64)) by (bit_vector) requires rp_81_6 == code_base.wrapping_add(285u64), rn_81_6 == rp_81_6.wrapping_add(3u64);
    // [82] off=288 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 288, s_82.rip, REG_RAX, REG_R10);
    let s_83 = lemma_step_mov_rr64(code, code_base, exts[(idx + 7) as int], s_82, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_82, s_83, 7);
    let rp_82_7 = s_82.rip; let rn_82_7 = s_83.rip;
    assert(rn_82_7 == code_base.wrapping_add(291u64)) by (bit_vector) requires rp_82_7 == code_base.wrapping_add(288u64), rn_82_7 == rp_82_7.wrapping_add(3u64);
    // [83] off=291 (len=4): shr    rax,0x2c
    lemma_decode_shift_ri64(code, 291, s_83.rip, ShiftOp::Shr, 5u8, REG_RAX, 44u8, false);
    let s_84 = lemma_step_shift_imm64(code, code_base, exts[(idx + 8) as int], s_83, 4usize, ShiftOp::Shr, REG_RAX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_83, s_84, 8);
    let rp_83_8 = s_83.rip; let rn_83_8 = s_84.rip;
    assert(rn_83_8 == code_base.wrapping_add(295u64)) by (bit_vector) requires rp_83_8 == code_base.wrapping_add(291u64), rn_83_8 == rp_83_8.wrapping_add(4u64);
    // [84] off=295 (len=3): and    r10,rbp
    lemma_decode_alu_rr64(code, 295, s_84.rip, 0x21u8, AluOp::And, REG_R10, REG_RBP);
    let s_85 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 9) as int], s_84, 3usize, AluOp::And, Width::W64, true, REG_R10, Operand::Reg(REG_RBP), spec_reg64(s_84, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_84, s_85, 9);
    let rp_84_9 = s_84.rip; let rn_84_9 = s_85.rip;
    assert(rn_84_9 == code_base.wrapping_add(298u64)) by (bit_vector) requires rp_84_9 == code_base.wrapping_add(295u64), rn_84_9 == rp_84_9.wrapping_add(3u64);
    // [85] off=298 (len=3): add    r11,rax
    lemma_decode_alu_rr64(code, 298, s_85.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_86 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 10) as int], s_85, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_85, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_85, s_86, 10);
    let rp_85_10 = s_85.rip; let rn_85_10 = s_86.rip;
    assert(rn_85_10 == code_base.wrapping_add(301u64)) by (bit_vector) requires rp_85_10 == code_base.wrapping_add(298u64), rn_85_10 == rp_85_10.wrapping_add(3u64);
    assert(spec_reg64(s_81, REG_RAX) == ((spec_reg64(s0, REG_R12) >> 42u64).wrapping_add((spec_reg64(s0, REG_R12) >> 42u64) << 2u64))) by {
        let c = spec_reg64(s0, REG_R12) >> 42u64;
        assert(c.wrapping_add(c.wrapping_mul(4u64)) == c.wrapping_add(c << 2u64)) by (bit_vector)
            requires c <= 3u64;
    };
    s_86
}

proof fn lemma_p1305_pack_h(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 36 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(175u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_RCX) as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 36) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(301u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        (spec_reg64(s, REG_R10) as nat) < b44(),
        (spec_reg64(s, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s, REG_R12) as nat) < b42(),
        ({
            let h = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
            eval3_u(spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12)) % (spec_poly1305_p() as int)
                == eval5_u(h[0] & 0x07ff_ffffu64, h[1] & 0x07ff_ffffu64, h[2] & 0x07ff_ffffu64, h[3] & 0x07ff_ffffu64, h[4] & 0x07ff_ffffu64) % (spec_poly1305_p() as int)
        }),
{
    let h = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
    let hx0 = h[0]; let hx1 = h[1]; let hx2 = h[2]; let hx3 = h[3]; let hx4 = h[4];
    let h0 = hx0 & 0x07ff_ffffu64;
    let h1 = hx1 & 0x07ff_ffffu64;
    let h2 = hx2 & 0x07ff_ffffu64;
    let h3 = hx3 & 0x07ff_ffffu64;
    let h4 = hx4 & 0x07ff_ffffu64;
    assert(h0 < 0x0800_0000u64 && h1 < 0x0800_0000u64 && h2 < 0x0800_0000u64
        && h3 < 0x0800_0000u64 && h4 < 0x0800_0000u64) by (bit_vector)
        requires h0 == (hx0 & 0x07ff_ffffu64), h1 == (hx1 & 0x07ff_ffffu64),
            h2 == (hx2 & 0x07ff_ffffu64), h3 == (hx3 & 0x07ff_ffffu64),
            h4 == (hx4 & 0x07ff_ffffu64);
    lemma_poly1305_pack_h(h0, h1, h2, h3, h4);
    let s1 = lemma_p1305_pack_h_a(code, code_base, exts, idx, s0);
    let s2 = lemma_p1305_pack_h_b(code, code_base, exts, idx + 14, s1);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 14, 11);
    let r12_2 = spec_reg64(s2, REG_R12);
    assert(r12_2 < 0x0000_0800_0003_0000u64) by {
        assert((h4 << 16u64) < 0x0000_0800_0000_0000u64) by (bit_vector) requires h4 < 0x0800_0000u64;
        assert(((h0.wrapping_add(h1 << 26u64)) >> 44u64) <= 512u64) by (bit_vector)
            requires h0 < 0x0800_0000u64, h1 < 0x0800_0000u64;
        let a0_s = h0.wrapping_add(h1 << 26u64);
        assert((((h2 << 8u64).wrapping_add(a0_s >> 44u64).wrapping_add(h3 << 34u64)) >> 44u64) <= 0x2_0001u64) by (bit_vector)
            requires h2 < 0x0800_0000u64, h3 < 0x0800_0000u64, (a0_s >> 44u64) <= 512u64;
    };
    assert((r12_2 >> 42u64) <= 3u64) by (bit_vector)
        requires r12_2 < 0x0000_0800_0003_0000u64;
    let s3 = lemma_p1305_pack_h_c(code, code_base, exts, idx + 25, s2);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 25, 11);
    s3
}

proof fn lemma_p1305_body_add(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    hibi: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 9 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(326u64),
        hibi <= 0x0100_0000u64,
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 0x18u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x18u64) as u64) == (hibi << 16u64),
        (spec_reg64(s0, REG_R10) as nat) < b44(),
        (spec_reg64(s0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s0, REG_R12) as nat) < b42(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 9) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(358u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        (spec_reg64(s, REG_R10) as nat) < 2nat * b44(),
        (spec_reg64(s, REG_R11) as nat) < 2nat * b44() + 128nat,
        (spec_reg64(s, REG_R12) as nat) < 2nat * b42(),
        ({
            let m0 = spec_reg64(s0, REG_RAX);
            let m1 = spec_reg64(s0, REG_RDX);
            let block_val = ((m0 & 0xffff_ffffu64) as int)
                + ((m0 >> 32u64) as int) * 0x1_0000_0000int
                + ((m1 & 0xffff_ffffu64) as int) * 0x1_0000_0000_0000_0000int
                + ((m1 >> 32u64) as int) * 0x1_0000_0000_0000_0000_0000_0000int
                + (hibi as int) * spec_poly1305_b4();
            eval3_u(spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12))
                == eval3_u(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12)) + block_val
        }),
{
    let sb = spec_reg64(s0, REG_RSP);
    lemma_poly1305_block_msg_split(spec_reg64(s0, REG_RAX), spec_reg64(s0, REG_RDX), hibi);
    let s_92 = s0;
    // [92] off=326 (len=3): mov    rcx,rax
    lemma_decode_mov_rr64(code, 326, s_92.rip, REG_RCX, REG_RAX);
    let s_93 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_92, 3usize, REG_RCX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_92, s_93, 0);
    let rp_92_0 = s_92.rip; let rn_92_0 = s_93.rip;
    assert(rn_92_0 == code_base.wrapping_add(329u64)) by (bit_vector) requires rp_92_0 == code_base.wrapping_add(326u64), rn_92_0 == rp_92_0.wrapping_add(3u64);
    // [93] off=329 (len=3): and    rcx,rbp
    lemma_decode_alu_rr64(code, 329, s_93.rip, 0x21u8, AluOp::And, REG_RCX, REG_RBP);
    let s_94 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s_93, 3usize, AluOp::And, Width::W64, true, REG_RCX, Operand::Reg(REG_RBP), spec_reg64(s_93, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_93, s_94, 1);
    let rp_93_1 = s_93.rip; let rn_93_1 = s_94.rip;
    assert(rn_93_1 == code_base.wrapping_add(332u64)) by (bit_vector) requires rp_93_1 == code_base.wrapping_add(329u64), rn_93_1 == rp_93_1.wrapping_add(3u64);
    // [94] off=332 (len=3): add    r10,rcx
    lemma_decode_alu_rr64(code, 332, s_94.rip, 0x01u8, AluOp::Add, REG_R10, REG_RCX);
    let s_95 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_94, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RCX), spec_reg64(s_94, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_94, s_95, 2);
    let rp_94_2 = s_94.rip; let rn_94_2 = s_95.rip;
    assert(rn_94_2 == code_base.wrapping_add(335u64)) by (bit_vector) requires rp_94_2 == code_base.wrapping_add(332u64), rn_94_2 == rp_94_2.wrapping_add(3u64);
    // [95] off=335 (len=5): shrd   rax,rdx,0x2c
    lemma_decode_shrd_rri64(code, 335, s_95.rip, REG_RAX, REG_RDX, 44u8);
    let s_96 = lemma_step_shrd_rri64(code, code_base, exts[(idx + 3) as int], s_95, 5usize, REG_RAX, REG_RDX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_95, s_96, 3);
    let rp_95_3 = s_95.rip; let rn_95_3 = s_96.rip;
    assert(rn_95_3 == code_base.wrapping_add(340u64)) by (bit_vector) requires rp_95_3 == code_base.wrapping_add(335u64), rn_95_3 == rp_95_3.wrapping_add(5u64);
    // [96] off=340 (len=3): and    rax,rbp
    lemma_decode_alu_rr64(code, 340, s_96.rip, 0x21u8, AluOp::And, REG_RAX, REG_RBP);
    let s_97 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s_96, 3usize, AluOp::And, Width::W64, true, REG_RAX, Operand::Reg(REG_RBP), spec_reg64(s_96, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_96, s_97, 4);
    let rp_96_4 = s_96.rip; let rn_96_4 = s_97.rip;
    assert(rn_96_4 == code_base.wrapping_add(343u64)) by (bit_vector) requires rp_96_4 == code_base.wrapping_add(340u64), rn_96_4 == rp_96_4.wrapping_add(3u64);
    // [97] off=343 (len=3): add    r11,rax
    lemma_decode_alu_rr64(code, 343, s_97.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_98 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s_97, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_97, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_97, s_98, 5);
    let rp_97_5 = s_97.rip; let rn_97_5 = s_98.rip;
    assert(rn_97_5 == code_base.wrapping_add(346u64)) by (bit_vector) requires rp_97_5 == code_base.wrapping_add(343u64), rn_97_5 == rp_97_5.wrapping_add(3u64);
    // [98] off=346 (len=4): shr    rdx,0x18
    lemma_decode_shift_ri64(code, 346, s_98.rip, ShiftOp::Shr, 5u8, REG_RDX, 24u8, false);
    let s_99 = lemma_step_shift_imm64(code, code_base, exts[(idx + 6) as int], s_98, 4usize, ShiftOp::Shr, REG_RDX, 24u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_98, s_99, 6);
    let rp_98_6 = s_98.rip; let rn_98_6 = s_99.rip;
    assert(rn_98_6 == code_base.wrapping_add(350u64)) by (bit_vector) requires rp_98_6 == code_base.wrapping_add(346u64), rn_98_6 == rp_98_6.wrapping_add(4u64);
    // [99] off=350 (len=5): add    rdx,QWORD PTR [rsp+0x18]
    lemma_decode_add_rm64_rsp_disp8(code, 350, s_99.rip, REG_RDX, 24i8);
    let s_100 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s_99, 5usize, AluOp::Add, Width::W64, true, REG_RDX, Operand::Mem(MemAddr { base: Some(REG_RSP), index: None, disp: 24i64, rip_rel: false }), spec_read_u64_mem(s_99.mem, (spec_reg64(s_99, REG_RSP) + 24u64) as u64), Some(((spec_reg64(s_99, REG_RSP) + 24u64) as u64, 8u8)));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_99, s_100, 7);
    let rp_99_7 = s_99.rip; let rn_99_7 = s_100.rip;
    assert(rn_99_7 == code_base.wrapping_add(355u64)) by (bit_vector) requires rp_99_7 == code_base.wrapping_add(350u64), rn_99_7 == rp_99_7.wrapping_add(5u64);
    // [100] off=355 (len=3): add    r12,rdx
    lemma_decode_alu_rr64(code, 355, s_100.rip, 0x01u8, AluOp::Add, REG_R12, REG_RDX);
    let s_101 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 8) as int], s_100, 3usize, AluOp::Add, Width::W64, true, REG_R12, Operand::Reg(REG_RDX), spec_reg64(s_100, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_100, s_101, 8);
    let rp_100_8 = s_100.rip; let rn_100_8 = s_101.rip;
    assert(rn_100_8 == code_base.wrapping_add(358u64)) by (bit_vector) requires rp_100_8 == code_base.wrapping_add(355u64), rn_100_8 == rp_100_8.wrapping_add(3u64);
    s_101
}

proof fn lemma_p1305_body_c0(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 12 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(358u64),
        (spec_reg64(s0, REG_R10) as nat) * (spec_reg64(s0, REG_R13) as nat)
            + (spec_reg64(s0, REG_R11) as nat) * (spec_reg64(s0, REG_RDI) as nat)
            + (spec_reg64(s0, REG_R12) as nat) * (spec_reg64(s0, REG_RSI) as nat) < b64() * b64(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(394u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        (spec_reg64(s, REG_RBX) as nat) + (spec_reg64(s, REG_RCX) as nat) * p64()
            == (spec_reg64(s0, REG_R10) as nat) * (spec_reg64(s0, REG_R13) as nat)
                + (spec_reg64(s0, REG_R11) as nat) * (spec_reg64(s0, REG_RDI) as nat)
                + (spec_reg64(s0, REG_R12) as nat) * (spec_reg64(s0, REG_RSI) as nat),
{
    let s_101 = s0;
    // [101] off=358 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 358, s_101.rip, REG_RAX, REG_R10);
    let s_102 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_101, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_101, s_102, 0);
    let rp_101_0 = s_101.rip; let rn_101_0 = s_102.rip;
    assert(rn_101_0 == code_base.wrapping_add(361u64)) by (bit_vector) requires rp_101_0 == code_base.wrapping_add(358u64), rn_101_0 == rp_101_0.wrapping_add(3u64);
    // [102] off=361 (len=3): mul    r13
    lemma_decode_mul_r64(code, 361, s_102.rip, REG_R13);
    let s_103 = lemma_step_mul_r64(code, code_base, exts[(idx + 1) as int], s_102, 3usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_102, s_103, 1);
    let rp_102_1 = s_102.rip; let rn_102_1 = s_103.rip;
    assert(rn_102_1 == code_base.wrapping_add(364u64)) by (bit_vector) requires rp_102_1 == code_base.wrapping_add(361u64), rn_102_1 == rp_102_1.wrapping_add(3u64);
    // [103] off=364 (len=3): mov    rbx,rax
    lemma_decode_mov_rr64(code, 364, s_103.rip, REG_RBX, REG_RAX);
    let s_104 = lemma_step_mov_rr64(code, code_base, exts[(idx + 2) as int], s_103, 3usize, REG_RBX, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_103, s_104, 2);
    let rp_103_2 = s_103.rip; let rn_103_2 = s_104.rip;
    assert(rn_103_2 == code_base.wrapping_add(367u64)) by (bit_vector) requires rp_103_2 == code_base.wrapping_add(364u64), rn_103_2 == rp_103_2.wrapping_add(3u64);
    // [104] off=367 (len=3): mov    rcx,rdx
    lemma_decode_mov_rr64(code, 367, s_104.rip, REG_RCX, REG_RDX);
    let s_105 = lemma_step_mov_rr64(code, code_base, exts[(idx + 3) as int], s_104, 3usize, REG_RCX, REG_RDX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_104, s_105, 3);
    let rp_104_3 = s_104.rip; let rn_104_3 = s_105.rip;
    assert(rn_104_3 == code_base.wrapping_add(370u64)) by (bit_vector) requires rp_104_3 == code_base.wrapping_add(367u64), rn_104_3 == rp_104_3.wrapping_add(3u64);
    // [105] off=370 (len=3): mov    rax,r11
    lemma_decode_mov_rr64(code, 370, s_105.rip, REG_RAX, REG_R11);
    let s_106 = lemma_step_mov_rr64(code, code_base, exts[(idx + 4) as int], s_105, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_105, s_106, 4);
    let rp_105_4 = s_105.rip; let rn_105_4 = s_106.rip;
    assert(rn_105_4 == code_base.wrapping_add(373u64)) by (bit_vector) requires rp_105_4 == code_base.wrapping_add(370u64), rn_105_4 == rp_105_4.wrapping_add(3u64);
    // [106] off=373 (len=3): mul    rdi
    lemma_decode_mul_r64(code, 373, s_106.rip, REG_RDI);
    let s_107 = lemma_step_mul_r64(code, code_base, exts[(idx + 5) as int], s_106, 3usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_106, s_107, 5);
    let rp_106_5 = s_106.rip; let rn_106_5 = s_107.rip;
    assert(rn_106_5 == code_base.wrapping_add(376u64)) by (bit_vector) requires rp_106_5 == code_base.wrapping_add(373u64), rn_106_5 == rp_106_5.wrapping_add(3u64);
    // [107] off=376 (len=3): add    rbx,rax
    lemma_decode_alu_rr64(code, 376, s_107.rip, 0x01u8, AluOp::Add, REG_RBX, REG_RAX);
    let s_108 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s_107, 3usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Reg(REG_RAX), spec_reg64(s_107, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_107, s_108, 6);
    let rp_107_6 = s_107.rip; let rn_107_6 = s_108.rip;
    assert(rn_107_6 == code_base.wrapping_add(379u64)) by (bit_vector) requires rp_107_6 == code_base.wrapping_add(376u64), rn_107_6 == rp_107_6.wrapping_add(3u64);
    // [108] off=379 (len=3): adc    rcx,rdx
    lemma_decode_alu_rr64(code, 379, s_108.rip, 0x11u8, AluOp::Adc, REG_RCX, REG_RDX);
    let s_109 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s_108, 3usize, AluOp::Adc, Width::W64, true, REG_RCX, Operand::Reg(REG_RDX), spec_reg64(s_108, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_108, s_109, 7);
    let rp_108_7 = s_108.rip; let rn_108_7 = s_109.rip;
    assert(rn_108_7 == code_base.wrapping_add(382u64)) by (bit_vector) requires rp_108_7 == code_base.wrapping_add(379u64), rn_108_7 == rp_108_7.wrapping_add(3u64);
    // [109] off=382 (len=3): mov    rax,r12
    lemma_decode_mov_rr64(code, 382, s_109.rip, REG_RAX, REG_R12);
    let s_110 = lemma_step_mov_rr64(code, code_base, exts[(idx + 8) as int], s_109, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_109, s_110, 8);
    let rp_109_8 = s_109.rip; let rn_109_8 = s_110.rip;
    assert(rn_109_8 == code_base.wrapping_add(385u64)) by (bit_vector) requires rp_109_8 == code_base.wrapping_add(382u64), rn_109_8 == rp_109_8.wrapping_add(3u64);
    // [110] off=385 (len=3): mul    rsi
    lemma_decode_mul_r64(code, 385, s_110.rip, REG_RSI);
    let s_111 = lemma_step_mul_r64(code, code_base, exts[(idx + 9) as int], s_110, 3usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_110, s_111, 9);
    let rp_110_9 = s_110.rip; let rn_110_9 = s_111.rip;
    assert(rn_110_9 == code_base.wrapping_add(388u64)) by (bit_vector) requires rp_110_9 == code_base.wrapping_add(385u64), rn_110_9 == rp_110_9.wrapping_add(3u64);
    // [111] off=388 (len=3): add    rbx,rax
    lemma_decode_alu_rr64(code, 388, s_111.rip, 0x01u8, AluOp::Add, REG_RBX, REG_RAX);
    let s_112 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 10) as int], s_111, 3usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Reg(REG_RAX), spec_reg64(s_111, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_111, s_112, 10);
    let rp_111_10 = s_111.rip; let rn_111_10 = s_112.rip;
    assert(rn_111_10 == code_base.wrapping_add(391u64)) by (bit_vector) requires rp_111_10 == code_base.wrapping_add(388u64), rn_111_10 == rp_111_10.wrapping_add(3u64);
    // [112] off=391 (len=3): adc    rcx,rdx
    lemma_decode_alu_rr64(code, 391, s_112.rip, 0x11u8, AluOp::Adc, REG_RCX, REG_RDX);
    let s_113 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 11) as int], s_112, 3usize, AluOp::Adc, Width::W64, true, REG_RCX, Operand::Reg(REG_RDX), spec_reg64(s_112, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_112, s_113, 11);
    let rp_112_11 = s_112.rip; let rn_112_11 = s_113.rip;
    assert(rn_112_11 == code_base.wrapping_add(394u64)) by (bit_vector) requires rp_112_11 == code_base.wrapping_add(391u64), rn_112_11 == rp_112_11.wrapping_add(3u64);
    assert(p64() == b64()) by (compute_only);
    s_113
}

proof fn lemma_p1305_body_c0_red(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 5 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(394u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 8),
        (spec_reg64(s0, REG_RCX) as nat) < b44(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(412u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        spec_reg64(s, REG_RCX) == 0u64,
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64) as nat
            == ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) % b44(),
        spec_reg64(s, REG_RBX) as nat
            == ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) / b44(),
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) + 0x20u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) + 0x28u64) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    lemma_shrd_44_42_math(spec_reg64(s0, REG_RBX), spec_reg64(s0, REG_RCX));
    let s_113 = s0;
    // [113] off=394 (len=3): mov    rax,rbx
    lemma_decode_mov_rr64(code, 394, s_113.rip, REG_RAX, REG_RBX);
    let s_114 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_113, 3usize, REG_RAX, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_113, s_114, 0);
    let rp_113_0 = s_113.rip; let rn_113_0 = s_114.rip;
    assert(rn_113_0 == code_base.wrapping_add(397u64)) by (bit_vector) requires rp_113_0 == code_base.wrapping_add(394u64), rn_113_0 == rp_113_0.wrapping_add(3u64);
    // [114] off=397 (len=3): and    rax,rbp
    lemma_decode_alu_rr64(code, 397, s_114.rip, 0x21u8, AluOp::And, REG_RAX, REG_RBP);
    let s_115 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s_114, 3usize, AluOp::And, Width::W64, true, REG_RAX, Operand::Reg(REG_RBP), spec_reg64(s_114, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_114, s_115, 1);
    let rp_114_1 = s_114.rip; let rn_114_1 = s_115.rip;
    assert(rn_114_1 == code_base.wrapping_add(400u64)) by (bit_vector) requires rp_114_1 == code_base.wrapping_add(397u64), rn_114_1 == rp_114_1.wrapping_add(3u64);
    // [115] off=400 (len=5): mov    QWORD PTR [rsp+0x20],rax
    lemma_mem_range_writable_subrange(s_115, (sb + 0x20u64) as u64, 8, (spec_reg64(s_115, REG_RSP) + 32u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 400, s_115.rip, 32i8, REG_RAX, true);
    let s_116 = lemma_step_mov_mr64(code, code_base, exts[(idx + 2) as int], s_115, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }, (spec_reg64(s_115, REG_RSP) + 32u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_115, s_116, 2);
    let rp_115_2 = s_115.rip; let rn_115_2 = s_116.rip;
    assert(rn_115_2 == code_base.wrapping_add(405u64)) by (bit_vector) requires rp_115_2 == code_base.wrapping_add(400u64), rn_115_2 == rp_115_2.wrapping_add(5u64);
    // [116] off=405 (len=5): shrd   rbx,rcx,0x2c
    lemma_decode_shrd_rri64(code, 405, s_116.rip, REG_RBX, REG_RCX, 44u8);
    let s_117 = lemma_step_shrd_rri64(code, code_base, exts[(idx + 3) as int], s_116, 5usize, REG_RBX, REG_RCX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_116, s_117, 3);
    let rp_116_3 = s_116.rip; let rn_116_3 = s_117.rip;
    assert(rn_116_3 == code_base.wrapping_add(410u64)) by (bit_vector) requires rp_116_3 == code_base.wrapping_add(405u64), rn_116_3 == rp_116_3.wrapping_add(5u64);
    // [117] off=410 (len=2): xor    ecx,ecx
    lemma_decode_xor_rr32(code, 410, s_117.rip, REG_RCX, REG_RCX);
    let s_118 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s_117, 2usize, AluOp::Xor, Width::W32, true, REG_RCX, Operand::Reg(REG_RCX), spec_read_reg_concrete(s_117.regs, REG_RCX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_117, s_118, 4);
    let rp_117_4 = s_117.rip; let rn_117_4 = s_118.rip;
    assert(rn_117_4 == code_base.wrapping_add(412u64)) by (bit_vector) requires rp_117_4 == code_base.wrapping_add(410u64), rn_117_4 == rp_117_4.wrapping_add(2u64);
    let lo_c0 = spec_reg64(s_115, REG_RAX);
    let q_c0 = spec_reg64(s_117, REG_RBX);
    let rbx_0 = spec_reg64(s0, REG_RBX);
    assert((lo_c0 as nat) < b44()) by (bit_vector) requires lo_c0 == (rbx_0 & 0x0fff_ffff_ffffu64);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) as int,
        b44() as int, q_c0 as int, lo_c0 as int,
    );
    lemma_read_write_mem64_same(s_115.mem, (sb + 0x20u64) as u64, spec_reg64(s_115, REG_RAX));
    lemma_mem_eq_outside_write_u64(s0.mem, (sb + 0x20u64) as u64, spec_reg64(s_115, REG_RAX), (sb + 0x20u64) as u64, 8);
    s_118
}

proof fn lemma_p1305_body_c1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 12 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(412u64),
        spec_reg64(s0, REG_RCX) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat)
            + (spec_reg64(s0, REG_R10) as nat) * (spec_reg64(s0, REG_R14) as nat)
            + (spec_reg64(s0, REG_R11) as nat) * (spec_reg64(s0, REG_R13) as nat)
            + (spec_reg64(s0, REG_R12) as nat) * (spec_reg64(s0, REG_RDI) as nat) < b64() * b64(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(448u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        (spec_reg64(s, REG_RBX) as nat) + (spec_reg64(s, REG_RCX) as nat) * p64()
            == (spec_reg64(s0, REG_RBX) as nat)
                + (spec_reg64(s0, REG_R10) as nat) * (spec_reg64(s0, REG_R14) as nat)
                + (spec_reg64(s0, REG_R11) as nat) * (spec_reg64(s0, REG_R13) as nat)
                + (spec_reg64(s0, REG_R12) as nat) * (spec_reg64(s0, REG_RDI) as nat),
{
    let s_118 = s0;
    // [118] off=412 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 412, s_118.rip, REG_RAX, REG_R10);
    let s_119 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_118, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_118, s_119, 0);
    let rp_118_0 = s_118.rip; let rn_118_0 = s_119.rip;
    assert(rn_118_0 == code_base.wrapping_add(415u64)) by (bit_vector) requires rp_118_0 == code_base.wrapping_add(412u64), rn_118_0 == rp_118_0.wrapping_add(3u64);
    // [119] off=415 (len=3): mul    r14
    lemma_decode_mul_r64(code, 415, s_119.rip, REG_R14);
    let s_120 = lemma_step_mul_r64(code, code_base, exts[(idx + 1) as int], s_119, 3usize, REG_R14);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_119, s_120, 1);
    let rp_119_1 = s_119.rip; let rn_119_1 = s_120.rip;
    assert(rn_119_1 == code_base.wrapping_add(418u64)) by (bit_vector) requires rp_119_1 == code_base.wrapping_add(415u64), rn_119_1 == rp_119_1.wrapping_add(3u64);
    // [120] off=418 (len=3): add    rbx,rax
    lemma_decode_alu_rr64(code, 418, s_120.rip, 0x01u8, AluOp::Add, REG_RBX, REG_RAX);
    let s_121 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_120, 3usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Reg(REG_RAX), spec_reg64(s_120, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_120, s_121, 2);
    let rp_120_2 = s_120.rip; let rn_120_2 = s_121.rip;
    assert(rn_120_2 == code_base.wrapping_add(421u64)) by (bit_vector) requires rp_120_2 == code_base.wrapping_add(418u64), rn_120_2 == rp_120_2.wrapping_add(3u64);
    // [121] off=421 (len=3): adc    rcx,rdx
    lemma_decode_alu_rr64(code, 421, s_121.rip, 0x11u8, AluOp::Adc, REG_RCX, REG_RDX);
    let s_122 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_121, 3usize, AluOp::Adc, Width::W64, true, REG_RCX, Operand::Reg(REG_RDX), spec_reg64(s_121, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_121, s_122, 3);
    let rp_121_3 = s_121.rip; let rn_121_3 = s_122.rip;
    assert(rn_121_3 == code_base.wrapping_add(424u64)) by (bit_vector) requires rp_121_3 == code_base.wrapping_add(421u64), rn_121_3 == rp_121_3.wrapping_add(3u64);
    // [122] off=424 (len=3): mov    rax,r11
    lemma_decode_mov_rr64(code, 424, s_122.rip, REG_RAX, REG_R11);
    let s_123 = lemma_step_mov_rr64(code, code_base, exts[(idx + 4) as int], s_122, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_122, s_123, 4);
    let rp_122_4 = s_122.rip; let rn_122_4 = s_123.rip;
    assert(rn_122_4 == code_base.wrapping_add(427u64)) by (bit_vector) requires rp_122_4 == code_base.wrapping_add(424u64), rn_122_4 == rp_122_4.wrapping_add(3u64);
    // [123] off=427 (len=3): mul    r13
    lemma_decode_mul_r64(code, 427, s_123.rip, REG_R13);
    let s_124 = lemma_step_mul_r64(code, code_base, exts[(idx + 5) as int], s_123, 3usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_123, s_124, 5);
    let rp_123_5 = s_123.rip; let rn_123_5 = s_124.rip;
    assert(rn_123_5 == code_base.wrapping_add(430u64)) by (bit_vector) requires rp_123_5 == code_base.wrapping_add(427u64), rn_123_5 == rp_123_5.wrapping_add(3u64);
    // [124] off=430 (len=3): add    rbx,rax
    lemma_decode_alu_rr64(code, 430, s_124.rip, 0x01u8, AluOp::Add, REG_RBX, REG_RAX);
    let s_125 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s_124, 3usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Reg(REG_RAX), spec_reg64(s_124, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_124, s_125, 6);
    let rp_124_6 = s_124.rip; let rn_124_6 = s_125.rip;
    assert(rn_124_6 == code_base.wrapping_add(433u64)) by (bit_vector) requires rp_124_6 == code_base.wrapping_add(430u64), rn_124_6 == rp_124_6.wrapping_add(3u64);
    // [125] off=433 (len=3): adc    rcx,rdx
    lemma_decode_alu_rr64(code, 433, s_125.rip, 0x11u8, AluOp::Adc, REG_RCX, REG_RDX);
    let s_126 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s_125, 3usize, AluOp::Adc, Width::W64, true, REG_RCX, Operand::Reg(REG_RDX), spec_reg64(s_125, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_125, s_126, 7);
    let rp_125_7 = s_125.rip; let rn_125_7 = s_126.rip;
    assert(rn_125_7 == code_base.wrapping_add(436u64)) by (bit_vector) requires rp_125_7 == code_base.wrapping_add(433u64), rn_125_7 == rp_125_7.wrapping_add(3u64);
    // [126] off=436 (len=3): mov    rax,r12
    lemma_decode_mov_rr64(code, 436, s_126.rip, REG_RAX, REG_R12);
    let s_127 = lemma_step_mov_rr64(code, code_base, exts[(idx + 8) as int], s_126, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_126, s_127, 8);
    let rp_126_8 = s_126.rip; let rn_126_8 = s_127.rip;
    assert(rn_126_8 == code_base.wrapping_add(439u64)) by (bit_vector) requires rp_126_8 == code_base.wrapping_add(436u64), rn_126_8 == rp_126_8.wrapping_add(3u64);
    // [127] off=439 (len=3): mul    rdi
    lemma_decode_mul_r64(code, 439, s_127.rip, REG_RDI);
    let s_128 = lemma_step_mul_r64(code, code_base, exts[(idx + 9) as int], s_127, 3usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_127, s_128, 9);
    let rp_127_9 = s_127.rip; let rn_127_9 = s_128.rip;
    assert(rn_127_9 == code_base.wrapping_add(442u64)) by (bit_vector) requires rp_127_9 == code_base.wrapping_add(439u64), rn_127_9 == rp_127_9.wrapping_add(3u64);
    // [128] off=442 (len=3): add    rbx,rax
    lemma_decode_alu_rr64(code, 442, s_128.rip, 0x01u8, AluOp::Add, REG_RBX, REG_RAX);
    let s_129 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 10) as int], s_128, 3usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Reg(REG_RAX), spec_reg64(s_128, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_128, s_129, 10);
    let rp_128_10 = s_128.rip; let rn_128_10 = s_129.rip;
    assert(rn_128_10 == code_base.wrapping_add(445u64)) by (bit_vector) requires rp_128_10 == code_base.wrapping_add(442u64), rn_128_10 == rp_128_10.wrapping_add(3u64);
    // [129] off=445 (len=3): adc    rcx,rdx
    lemma_decode_alu_rr64(code, 445, s_129.rip, 0x11u8, AluOp::Adc, REG_RCX, REG_RDX);
    let s_130 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 11) as int], s_129, 3usize, AluOp::Adc, Width::W64, true, REG_RCX, Operand::Reg(REG_RDX), spec_reg64(s_129, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_129, s_130, 11);
    let rp_129_11 = s_129.rip; let rn_129_11 = s_130.rip;
    assert(rn_129_11 == code_base.wrapping_add(448u64)) by (bit_vector) requires rp_129_11 == code_base.wrapping_add(445u64), rn_129_11 == rp_129_11.wrapping_add(3u64);
    assert(p64() == b64()) by (compute_only);
    s_130
}

proof fn lemma_p1305_body_c1_red(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 5 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(448u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0x28u64) as u64, 8),
        (spec_reg64(s0, REG_RCX) as nat) < b44(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(466u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        spec_reg64(s, REG_RCX) == 0u64,
        spec_read_u64_mem(s.mem, (spec_reg64(s0, REG_RSP) + 0x28u64) as u64) as nat
            == ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) % b44(),
        spec_reg64(s, REG_RBX) as nat
            == ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) / b44(),
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) + 0x28u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) + 0x30u64) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    lemma_shrd_44_42_math(spec_reg64(s0, REG_RBX), spec_reg64(s0, REG_RCX));
    let s_130 = s0;
    // [130] off=448 (len=3): mov    rax,rbx
    lemma_decode_mov_rr64(code, 448, s_130.rip, REG_RAX, REG_RBX);
    let s_131 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_130, 3usize, REG_RAX, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_130, s_131, 0);
    let rp_130_0 = s_130.rip; let rn_130_0 = s_131.rip;
    assert(rn_130_0 == code_base.wrapping_add(451u64)) by (bit_vector) requires rp_130_0 == code_base.wrapping_add(448u64), rn_130_0 == rp_130_0.wrapping_add(3u64);
    // [131] off=451 (len=3): and    rax,rbp
    lemma_decode_alu_rr64(code, 451, s_131.rip, 0x21u8, AluOp::And, REG_RAX, REG_RBP);
    let s_132 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s_131, 3usize, AluOp::And, Width::W64, true, REG_RAX, Operand::Reg(REG_RBP), spec_reg64(s_131, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_131, s_132, 1);
    let rp_131_1 = s_131.rip; let rn_131_1 = s_132.rip;
    assert(rn_131_1 == code_base.wrapping_add(454u64)) by (bit_vector) requires rp_131_1 == code_base.wrapping_add(451u64), rn_131_1 == rp_131_1.wrapping_add(3u64);
    // [132] off=454 (len=5): mov    QWORD PTR [rsp+0x28],rax
    lemma_mem_range_writable_subrange(s_132, (sb + 0x28u64) as u64, 8, (spec_reg64(s_132, REG_RSP) + 40u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 454, s_132.rip, 40i8, REG_RAX, true);
    let s_133 = lemma_step_mov_mr64(code, code_base, exts[(idx + 2) as int], s_132, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }, (spec_reg64(s_132, REG_RSP) + 40u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_132, s_133, 2);
    let rp_132_2 = s_132.rip; let rn_132_2 = s_133.rip;
    assert(rn_132_2 == code_base.wrapping_add(459u64)) by (bit_vector) requires rp_132_2 == code_base.wrapping_add(454u64), rn_132_2 == rp_132_2.wrapping_add(5u64);
    // [133] off=459 (len=5): shrd   rbx,rcx,0x2c
    lemma_decode_shrd_rri64(code, 459, s_133.rip, REG_RBX, REG_RCX, 44u8);
    let s_134 = lemma_step_shrd_rri64(code, code_base, exts[(idx + 3) as int], s_133, 5usize, REG_RBX, REG_RCX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_133, s_134, 3);
    let rp_133_3 = s_133.rip; let rn_133_3 = s_134.rip;
    assert(rn_133_3 == code_base.wrapping_add(464u64)) by (bit_vector) requires rp_133_3 == code_base.wrapping_add(459u64), rn_133_3 == rp_133_3.wrapping_add(5u64);
    // [134] off=464 (len=2): xor    ecx,ecx
    lemma_decode_xor_rr32(code, 464, s_134.rip, REG_RCX, REG_RCX);
    let s_135 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s_134, 2usize, AluOp::Xor, Width::W32, true, REG_RCX, Operand::Reg(REG_RCX), spec_read_reg_concrete(s_134.regs, REG_RCX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_134, s_135, 4);
    let rp_134_4 = s_134.rip; let rn_134_4 = s_135.rip;
    assert(rn_134_4 == code_base.wrapping_add(466u64)) by (bit_vector) requires rp_134_4 == code_base.wrapping_add(464u64), rn_134_4 == rp_134_4.wrapping_add(2u64);
    let lo_c1 = spec_reg64(s_132, REG_RAX);
    let q_c1 = spec_reg64(s_134, REG_RBX);
    let rbx_0 = spec_reg64(s0, REG_RBX);
    assert((lo_c1 as nat) < b44()) by (bit_vector) requires lo_c1 == (rbx_0 & 0x0fff_ffff_ffffu64);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) as int,
        b44() as int, q_c1 as int, lo_c1 as int,
    );
    lemma_read_write_mem64_same(s_132.mem, (sb + 0x28u64) as u64, spec_reg64(s_132, REG_RAX));
    lemma_mem_eq_outside_write_u64(s0.mem, (sb + 0x28u64) as u64, spec_reg64(s_132, REG_RAX), (sb + 0x28u64) as u64, 8);
    s_135
}

proof fn lemma_p1305_body_c2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 12 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(466u64),
        spec_reg64(s0, REG_RCX) == 0u64,
        (spec_reg64(s0, REG_RBX) as nat)
            + (spec_reg64(s0, REG_R10) as nat) * (spec_reg64(s0, REG_R15) as nat)
            + (spec_reg64(s0, REG_R11) as nat) * (spec_reg64(s0, REG_R14) as nat)
            + (spec_reg64(s0, REG_R12) as nat) * (spec_reg64(s0, REG_R13) as nat) < b64() * b64(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(502u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(s, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(s, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s0, REG_R15),
        (spec_reg64(s, REG_RBX) as nat) + (spec_reg64(s, REG_RCX) as nat) * p64()
            == (spec_reg64(s0, REG_RBX) as nat)
                + (spec_reg64(s0, REG_R10) as nat) * (spec_reg64(s0, REG_R15) as nat)
                + (spec_reg64(s0, REG_R11) as nat) * (spec_reg64(s0, REG_R14) as nat)
                + (spec_reg64(s0, REG_R12) as nat) * (spec_reg64(s0, REG_R13) as nat),
{
    let s_135 = s0;
    // [135] off=466 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 466, s_135.rip, REG_RAX, REG_R10);
    let s_136 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_135, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_135, s_136, 0);
    let rp_135_0 = s_135.rip; let rn_135_0 = s_136.rip;
    assert(rn_135_0 == code_base.wrapping_add(469u64)) by (bit_vector) requires rp_135_0 == code_base.wrapping_add(466u64), rn_135_0 == rp_135_0.wrapping_add(3u64);
    // [136] off=469 (len=3): mul    r15
    lemma_decode_mul_r64(code, 469, s_136.rip, REG_R15);
    let s_137 = lemma_step_mul_r64(code, code_base, exts[(idx + 1) as int], s_136, 3usize, REG_R15);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_136, s_137, 1);
    let rp_136_1 = s_136.rip; let rn_136_1 = s_137.rip;
    assert(rn_136_1 == code_base.wrapping_add(472u64)) by (bit_vector) requires rp_136_1 == code_base.wrapping_add(469u64), rn_136_1 == rp_136_1.wrapping_add(3u64);
    // [137] off=472 (len=3): add    rbx,rax
    lemma_decode_alu_rr64(code, 472, s_137.rip, 0x01u8, AluOp::Add, REG_RBX, REG_RAX);
    let s_138 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_137, 3usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Reg(REG_RAX), spec_reg64(s_137, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_137, s_138, 2);
    let rp_137_2 = s_137.rip; let rn_137_2 = s_138.rip;
    assert(rn_137_2 == code_base.wrapping_add(475u64)) by (bit_vector) requires rp_137_2 == code_base.wrapping_add(472u64), rn_137_2 == rp_137_2.wrapping_add(3u64);
    // [138] off=475 (len=3): adc    rcx,rdx
    lemma_decode_alu_rr64(code, 475, s_138.rip, 0x11u8, AluOp::Adc, REG_RCX, REG_RDX);
    let s_139 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_138, 3usize, AluOp::Adc, Width::W64, true, REG_RCX, Operand::Reg(REG_RDX), spec_reg64(s_138, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_138, s_139, 3);
    let rp_138_3 = s_138.rip; let rn_138_3 = s_139.rip;
    assert(rn_138_3 == code_base.wrapping_add(478u64)) by (bit_vector) requires rp_138_3 == code_base.wrapping_add(475u64), rn_138_3 == rp_138_3.wrapping_add(3u64);
    // [139] off=478 (len=3): mov    rax,r11
    lemma_decode_mov_rr64(code, 478, s_139.rip, REG_RAX, REG_R11);
    let s_140 = lemma_step_mov_rr64(code, code_base, exts[(idx + 4) as int], s_139, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_139, s_140, 4);
    let rp_139_4 = s_139.rip; let rn_139_4 = s_140.rip;
    assert(rn_139_4 == code_base.wrapping_add(481u64)) by (bit_vector) requires rp_139_4 == code_base.wrapping_add(478u64), rn_139_4 == rp_139_4.wrapping_add(3u64);
    // [140] off=481 (len=3): mul    r14
    lemma_decode_mul_r64(code, 481, s_140.rip, REG_R14);
    let s_141 = lemma_step_mul_r64(code, code_base, exts[(idx + 5) as int], s_140, 3usize, REG_R14);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_140, s_141, 5);
    let rp_140_5 = s_140.rip; let rn_140_5 = s_141.rip;
    assert(rn_140_5 == code_base.wrapping_add(484u64)) by (bit_vector) requires rp_140_5 == code_base.wrapping_add(481u64), rn_140_5 == rp_140_5.wrapping_add(3u64);
    // [141] off=484 (len=3): add    rbx,rax
    lemma_decode_alu_rr64(code, 484, s_141.rip, 0x01u8, AluOp::Add, REG_RBX, REG_RAX);
    let s_142 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 6) as int], s_141, 3usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Reg(REG_RAX), spec_reg64(s_141, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_141, s_142, 6);
    let rp_141_6 = s_141.rip; let rn_141_6 = s_142.rip;
    assert(rn_141_6 == code_base.wrapping_add(487u64)) by (bit_vector) requires rp_141_6 == code_base.wrapping_add(484u64), rn_141_6 == rp_141_6.wrapping_add(3u64);
    // [142] off=487 (len=3): adc    rcx,rdx
    lemma_decode_alu_rr64(code, 487, s_142.rip, 0x11u8, AluOp::Adc, REG_RCX, REG_RDX);
    let s_143 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s_142, 3usize, AluOp::Adc, Width::W64, true, REG_RCX, Operand::Reg(REG_RDX), spec_reg64(s_142, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_142, s_143, 7);
    let rp_142_7 = s_142.rip; let rn_142_7 = s_143.rip;
    assert(rn_142_7 == code_base.wrapping_add(490u64)) by (bit_vector) requires rp_142_7 == code_base.wrapping_add(487u64), rn_142_7 == rp_142_7.wrapping_add(3u64);
    // [143] off=490 (len=3): mov    rax,r12
    lemma_decode_mov_rr64(code, 490, s_143.rip, REG_RAX, REG_R12);
    let s_144 = lemma_step_mov_rr64(code, code_base, exts[(idx + 8) as int], s_143, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_143, s_144, 8);
    let rp_143_8 = s_143.rip; let rn_143_8 = s_144.rip;
    assert(rn_143_8 == code_base.wrapping_add(493u64)) by (bit_vector) requires rp_143_8 == code_base.wrapping_add(490u64), rn_143_8 == rp_143_8.wrapping_add(3u64);
    // [144] off=493 (len=3): mul    r13
    lemma_decode_mul_r64(code, 493, s_144.rip, REG_R13);
    let s_145 = lemma_step_mul_r64(code, code_base, exts[(idx + 9) as int], s_144, 3usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_144, s_145, 9);
    let rp_144_9 = s_144.rip; let rn_144_9 = s_145.rip;
    assert(rn_144_9 == code_base.wrapping_add(496u64)) by (bit_vector) requires rp_144_9 == code_base.wrapping_add(493u64), rn_144_9 == rp_144_9.wrapping_add(3u64);
    // [145] off=496 (len=3): add    rbx,rax
    lemma_decode_alu_rr64(code, 496, s_145.rip, 0x01u8, AluOp::Add, REG_RBX, REG_RAX);
    let s_146 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 10) as int], s_145, 3usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Reg(REG_RAX), spec_reg64(s_145, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_145, s_146, 10);
    let rp_145_10 = s_145.rip; let rn_145_10 = s_146.rip;
    assert(rn_145_10 == code_base.wrapping_add(499u64)) by (bit_vector) requires rp_145_10 == code_base.wrapping_add(496u64), rn_145_10 == rp_145_10.wrapping_add(3u64);
    // [146] off=499 (len=3): adc    rcx,rdx
    lemma_decode_alu_rr64(code, 499, s_146.rip, 0x11u8, AluOp::Adc, REG_RCX, REG_RDX);
    let s_147 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 11) as int], s_146, 3usize, AluOp::Adc, Width::W64, true, REG_RCX, Operand::Reg(REG_RDX), spec_reg64(s_146, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_146, s_147, 11);
    let rp_146_11 = s_146.rip; let rn_146_11 = s_147.rip;
    assert(rn_146_11 == code_base.wrapping_add(502u64)) by (bit_vector) requires rp_146_11 == code_base.wrapping_add(499u64), rn_146_11 == rp_146_11.wrapping_add(3u64);
    assert(p64() == b64()) by (compute_only);
    s_147
}

proof fn lemma_p1305_body_c2_red(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (res: (SpecConcreteState, nat, u64))
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 13 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(502u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 16),
        (spec_reg64(s0, REG_RCX) as nat) < b42(),
        ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) / b42() < 24nat * b44(),
        (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64) as nat) < b44(),
        (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x28u64) as u64) as nat) < b44(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 13) == Some(res.0),
        res.0.regs.len() == 128, res.0.ymm == s0.ymm, res.0.mem == s0.mem, spec_perms_eq(s0, res.0),
        res.0.rip == code_base.wrapping_add(550u64),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(res.0, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(res.0, REG_R9) == spec_reg64(s0, REG_R9),
        spec_reg64(res.0, REG_RSI) == spec_reg64(s0, REG_RSI),
        spec_reg64(res.0, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(res.0, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(res.0, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(res.0, REG_R15) == spec_reg64(s0, REG_R15),
        spec_reg64(res.0, REG_R12) as nat
            == ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) % b42(),
        res.1 == ((spec_reg64(s0, REG_RBX) as nat) + (spec_reg64(s0, REG_RCX) as nat) * b64()) / b42(),
        (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64) as nat) + 5nat * res.1
            == (spec_reg64(res.0, REG_R10) as nat) + (res.2 as nat) * b44(),
        (spec_reg64(res.0, REG_R10) as nat) < b44(),
        (spec_reg64(res.0, REG_R11) as nat)
            == (spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x28u64) as u64) as nat) + (res.2 as nat),
{
    let sb = spec_reg64(s0, REG_RSP);
    lemma_shrd_44_42_math(spec_reg64(s0, REG_RBX), spec_reg64(s0, REG_RCX));
    let s_147 = s0;
    // [147] off=502 (len=3): mov    r12,rbx
    lemma_decode_mov_rr64(code, 502, s_147.rip, REG_R12, REG_RBX);
    let s_148 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_147, 3usize, REG_R12, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_147, s_148, 0);
    let rp_147_0 = s_147.rip; let rn_147_0 = s_148.rip;
    assert(rn_147_0 == code_base.wrapping_add(505u64)) by (bit_vector) requires rp_147_0 == code_base.wrapping_add(502u64), rn_147_0 == rp_147_0.wrapping_add(3u64);
    // [148] off=505 (len=3): mov    rax,rbp
    lemma_decode_mov_rr64(code, 505, s_148.rip, REG_RAX, REG_RBP);
    let s_149 = lemma_step_mov_rr64(code, code_base, exts[(idx + 1) as int], s_148, 3usize, REG_RAX, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_148, s_149, 1);
    let rp_148_1 = s_148.rip; let rn_148_1 = s_149.rip;
    assert(rn_148_1 == code_base.wrapping_add(508u64)) by (bit_vector) requires rp_148_1 == code_base.wrapping_add(505u64), rn_148_1 == rp_148_1.wrapping_add(3u64);
    // [149] off=508 (len=4): shr    rax,0x2
    lemma_decode_shift_ri64(code, 508, s_149.rip, ShiftOp::Shr, 5u8, REG_RAX, 2u8, false);
    let s_150 = lemma_step_shift_imm64(code, code_base, exts[(idx + 2) as int], s_149, 4usize, ShiftOp::Shr, REG_RAX, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_149, s_150, 2);
    let rp_149_2 = s_149.rip; let rn_149_2 = s_150.rip;
    assert(rn_149_2 == code_base.wrapping_add(512u64)) by (bit_vector) requires rp_149_2 == code_base.wrapping_add(508u64), rn_149_2 == rp_149_2.wrapping_add(4u64);
    // [150] off=512 (len=3): and    r12,rax
    lemma_decode_alu_rr64(code, 512, s_150.rip, 0x21u8, AluOp::And, REG_R12, REG_RAX);
    let s_151 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_150, 3usize, AluOp::And, Width::W64, true, REG_R12, Operand::Reg(REG_RAX), spec_reg64(s_150, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_150, s_151, 3);
    let rp_150_3 = s_150.rip; let rn_150_3 = s_151.rip;
    assert(rn_150_3 == code_base.wrapping_add(515u64)) by (bit_vector) requires rp_150_3 == code_base.wrapping_add(512u64), rn_150_3 == rp_150_3.wrapping_add(3u64);
    // [151] off=515 (len=5): shrd   rbx,rcx,0x2a
    lemma_decode_shrd_rri64(code, 515, s_151.rip, REG_RBX, REG_RCX, 42u8);
    let s_152 = lemma_step_shrd_rri64(code, code_base, exts[(idx + 4) as int], s_151, 5usize, REG_RBX, REG_RCX, 42u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_151, s_152, 4);
    let rp_151_4 = s_151.rip; let rn_151_4 = s_152.rip;
    assert(rn_151_4 == code_base.wrapping_add(520u64)) by (bit_vector) requires rp_151_4 == code_base.wrapping_add(515u64), rn_151_4 == rp_151_4.wrapping_add(5u64);
    // [152] off=520 (len=4): lea    rax,[rbx+rbx*4]
    assert((REG_RBX & 7u8) != 5u8) by (bit_vector);
    lemma_decode_lea_r64_sib_x4(code, 520, s_152.rip, REG_RAX, REG_RBX, REG_RBX);
    let s_153 = lemma_step_lea64(code, code_base, exts[(idx + 5) as int], s_152, 4usize, REG_RAX, MemAddr { base: Some(REG_RBX), index: Some((REG_RBX, 4u8)), disp: 0i64, rip_rel: false }, spec_reg64(s_152, REG_RBX).wrapping_add(spec_reg64(s_152, REG_RBX).wrapping_mul(4u64)));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_152, s_153, 5);
    let rp_152_5 = s_152.rip; let rn_152_5 = s_153.rip;
    assert(rn_152_5 == code_base.wrapping_add(524u64)) by (bit_vector) requires rp_152_5 == code_base.wrapping_add(520u64), rn_152_5 == rp_152_5.wrapping_add(4u64);
    // [153] off=524 (len=5): mov    r10,QWORD PTR [rsp+0x20]
    lemma_mem_range_readable_subrange(s_153, (sb + 0x20u64) as u64, 16, ((sb + 0x20u64) as u64 + 0u64) as u64, 8);
    lemma_decode_mov_rm64_rsp_disp(code, 524, s_153.rip, REG_R10, 32i8, true);
    let s_154 = lemma_step_mov_rm64(code, code_base, exts[(idx + 6) as int], s_153, 5usize, REG_R10, MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }, (spec_reg64(s_153, REG_RSP) + 32u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_153, s_154, 6);
    let rp_153_6 = s_153.rip; let rn_153_6 = s_154.rip;
    assert(rn_153_6 == code_base.wrapping_add(529u64)) by (bit_vector) requires rp_153_6 == code_base.wrapping_add(524u64), rn_153_6 == rp_153_6.wrapping_add(5u64);
    // [154] off=529 (len=3): add    r10,rax
    lemma_decode_alu_rr64(code, 529, s_154.rip, 0x01u8, AluOp::Add, REG_R10, REG_RAX);
    let s_155 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s_154, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RAX), spec_reg64(s_154, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_154, s_155, 7);
    let rp_154_7 = s_154.rip; let rn_154_7 = s_155.rip;
    assert(rn_154_7 == code_base.wrapping_add(532u64)) by (bit_vector) requires rp_154_7 == code_base.wrapping_add(529u64), rn_154_7 == rp_154_7.wrapping_add(3u64);
    // [155] off=532 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 532, s_155.rip, REG_RAX, REG_R10);
    let s_156 = lemma_step_mov_rr64(code, code_base, exts[(idx + 8) as int], s_155, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_155, s_156, 8);
    let rp_155_8 = s_155.rip; let rn_155_8 = s_156.rip;
    assert(rn_155_8 == code_base.wrapping_add(535u64)) by (bit_vector) requires rp_155_8 == code_base.wrapping_add(532u64), rn_155_8 == rp_155_8.wrapping_add(3u64);
    // [156] off=535 (len=4): shr    rax,0x2c
    lemma_decode_shift_ri64(code, 535, s_156.rip, ShiftOp::Shr, 5u8, REG_RAX, 44u8, false);
    let s_157 = lemma_step_shift_imm64(code, code_base, exts[(idx + 9) as int], s_156, 4usize, ShiftOp::Shr, REG_RAX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_156, s_157, 9);
    let rp_156_9 = s_156.rip; let rn_156_9 = s_157.rip;
    assert(rn_156_9 == code_base.wrapping_add(539u64)) by (bit_vector) requires rp_156_9 == code_base.wrapping_add(535u64), rn_156_9 == rp_156_9.wrapping_add(4u64);
    // [157] off=539 (len=3): and    r10,rbp
    lemma_decode_alu_rr64(code, 539, s_157.rip, 0x21u8, AluOp::And, REG_R10, REG_RBP);
    let s_158 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 10) as int], s_157, 3usize, AluOp::And, Width::W64, true, REG_R10, Operand::Reg(REG_RBP), spec_reg64(s_157, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_157, s_158, 10);
    let rp_157_10 = s_157.rip; let rn_157_10 = s_158.rip;
    assert(rn_157_10 == code_base.wrapping_add(542u64)) by (bit_vector) requires rp_157_10 == code_base.wrapping_add(539u64), rn_157_10 == rp_157_10.wrapping_add(3u64);
    // [158] off=542 (len=5): mov    r11,QWORD PTR [rsp+0x28]
    lemma_mem_range_readable_subrange(s_158, (sb + 0x20u64) as u64, 16, ((sb + 0x20u64) as u64 + 8u64) as u64, 8);
    lemma_decode_mov_rm64_rsp_disp(code, 542, s_158.rip, REG_R11, 40i8, true);
    let s_159 = lemma_step_mov_rm64(code, code_base, exts[(idx + 11) as int], s_158, 5usize, REG_R11, MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }, (spec_reg64(s_158, REG_RSP) + 40u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_158, s_159, 11);
    let rp_158_11 = s_158.rip; let rn_158_11 = s_159.rip;
    assert(rn_158_11 == code_base.wrapping_add(547u64)) by (bit_vector) requires rp_158_11 == code_base.wrapping_add(542u64), rn_158_11 == rp_158_11.wrapping_add(5u64);
    // [159] off=547 (len=3): add    r11,rax
    lemma_decode_alu_rr64(code, 547, s_159.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_160 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 12) as int], s_159, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_159, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_159, s_160, 12);
    let rp_159_12 = s_159.rip; let rn_159_12 = s_160.rip;
    assert(rn_159_12 == code_base.wrapping_add(550u64)) by (bit_vector) requires rp_159_12 == code_base.wrapping_add(547u64), rn_159_12 == rp_159_12.wrapping_add(3u64);
    let lo_c2 = spec_reg64(s_151, REG_R12);
    let c2_u = spec_reg64(s_152, REG_RBX);
    let rbx_0 = spec_reg64(s0, REG_RBX);
    let rcx_0 = spec_reg64(s0, REG_RCX);
    assert(lo_c2 == (rbx_0 & (0x0fff_ffff_ffffu64 >> 2u64)));
    assert(c2_u == ((rbx_0 >> 42u64) | (rcx_0 << 22u64))) by (bit_vector)
        requires c2_u == ((rbx_0 >> 42u64) | (rcx_0 << 22u64));
    assert((lo_c2 as nat) < b42()) by (bit_vector)
        requires lo_c2 == (rbx_0 & (0x0fff_ffff_ffffu64 >> 2u64));
    assert(((rbx_0 as nat) + (rcx_0 as nat) * b64()) as int == (c2_u as int) * (b42() as int) + (lo_c2 as int)) by {
        assert((lo_c2 as nat) == (rbx_0 & 0x03ff_ffff_ffffu64) as nat) by (bit_vector)
            requires lo_c2 == (rbx_0 & (0x0fff_ffff_ffffu64 >> 2u64));
    };
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        ((rbx_0 as nat) + (rcx_0 as nat) * b64()) as int,
        b42() as int, c2_u as int, lo_c2 as int,
    );
    let r10_sum = spec_reg64(s_155, REG_R10);
    let c_last = spec_reg64(s_157, REG_RAX);
    assert((c2_u.wrapping_add(c2_u.wrapping_mul(4u64)) as nat) == 5nat * (c2_u as nat)) by (bit_vector)
        requires (c2_u as nat) < 24nat * 0x1000_0000_0000nat;
    assert((r10_sum as nat) == (spec_read_u64_mem(s0.mem, (sb + 0x20u64) as u64) as nat) + 5nat * (c2_u as nat));
    assert(r10_sum == (r10_sum & 0x0fff_ffff_ffffu64) + (r10_sum >> 44u64) * 0x1000_0000_0000u64
        && (r10_sum & 0x0fff_ffff_ffffu64) < 0x1000_0000_0000u64
        && (r10_sum >> 44u64) < 128u64) by (bit_vector)
        requires (r10_sum as nat) < 121nat * 0x1000_0000_0000nat;
    (s_160, c2_u as nat, c_last)
}

proof fn lemma_p1305_body(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    hibi: u64, r_arr: [u64; 5],
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 68 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(326u64),
        hibi <= 0x0100_0000u64,
        spec_p1305_r_ready(s0, r_arr),
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 0x18u64) as u64, 8),
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 16),
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 16),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x18u64) as u64) == (hibi << 16u64),
        (spec_reg64(s0, REG_R10) as nat) < b44(),
        (spec_reg64(s0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s0, REG_R12) as nat) < b42(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 68) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(550u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == spec_reg64(s0, REG_R9),
        spec_p1305_r_ready(s, r_arr),
        (spec_reg64(s, REG_R10) as nat) < b44(),
        (spec_reg64(s, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s, REG_R12) as nat) < b42(),
        ({
            let m0 = spec_reg64(s0, REG_RAX);
            let m1 = spec_reg64(s0, REG_RDX);
            let block_val = ((m0 & 0xffff_ffffu64) as int)
                + ((m0 >> 32u64) as int) * 0x1_0000_0000int
                + ((m1 & 0xffff_ffffu64) as int) * 0x1_0000_0000_0000_0000int
                + ((m1 >> 32u64) as int) * 0x1_0000_0000_0000_0000_0000_0000int
                + (hibi as int) * spec_poly1305_b4();
            let r_val = eval5_u(r_arr[0] & 0x03ff_ffffu64, r_arr[1] & 0x03ff_ffffu64, r_arr[2] & 0x03ff_ffffu64, r_arr[3] & 0x03ff_ffffu64, r_arr[4] & 0x03ff_ffffu64);
            eval3_u(spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12)) % (spec_poly1305_p() as int)
                == ((eval3_u(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12)) + block_val) * r_val) % (spec_poly1305_p() as int)
        }),
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) + 0x20u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) + 0x30u64) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    let s1 = lemma_p1305_body_add(code, code_base, exts, idx, s0, hibi);
    let a0 = spec_reg64(s1, REG_R10);
    let a1 = spec_reg64(s1, REG_R11);
    let a2 = spec_reg64(s1, REG_R12);
    let r0 = spec_reg64(s1, REG_R13);
    let r1 = spec_reg64(s1, REG_R14);
    let r2 = spec_reg64(s1, REG_R15);
    let s0_n = (a0 as nat) * (r0 as nat) + (a1 as nat) * (20nat * (r2 as nat)) + (a2 as nat) * (20nat * (r1 as nat));
    let c0_n = s0_n / b44();
    let t0_u = (s0_n % b44()) as u64;
    let s1_n = c0_n + (a0 as nat) * (r1 as nat) + (a1 as nat) * (r0 as nat) + (a2 as nat) * (20nat * (r2 as nat));
    let c1_n = s1_n / b44();
    let t1_u = (s1_n % b44()) as u64;
    let s2_n = c1_n + (a0 as nat) * (r2 as nat) + (a1 as nat) * (r1 as nat) + (a2 as nat) * (r0 as nat);
    let c2_n = s2_n / b42();
    let nl2_u = (s2_n % b42()) as u64;
    let b0_n = (t0_u as nat) + 5nat * c2_n;
    let nl0_u = (b0_n % b44()) as u64;
    let c_last_n = b0_n / b44();
    let nb44 = b44();
    let nb42 = b42();
    let nb88 = b88();
    assert(b44() * b44() == b88() && b44() == 4nat * b42() && b44() > 0nat && b42() > 0nat) by (compute_only);
    assert(s0_n < 44nat * nb88) by {
        assert((a0 as nat) * (r0 as nat) < 2nat * nb88) by (nonlinear_arith)
            requires (a0 as nat) < 2nat * nb44, (r0 as nat) < nb44, nb44 * nb44 == nb88;
        assert((a1 as nat) * (20nat * (r2 as nat)) < 20nat * nb88) by (nonlinear_arith)
            requires (a1 as nat) < 2nat * nb44 + 128nat, (r2 as nat) < nb42,
                nb44 == 4nat * nb42, nb44 * nb44 == nb88, nb44 > 1000nat;
        assert((a2 as nat) * (20nat * (r1 as nat)) < 20nat * nb88) by (nonlinear_arith)
            requires (a2 as nat) < 2nat * nb42, (r1 as nat) < nb44,
                nb44 == 4nat * nb42, nb44 * nb44 == nb88;
    };
    assert(c0_n < 44nat * nb44) by (nonlinear_arith)
        requires c0_n == s0_n / nb44, s0_n < 44nat * nb88, nb44 * nb44 == nb88, nb44 > 0;
    assert(s1_n < 12nat * nb88) by {
        assert(44nat * b44() < b88()) by (compute_only);
        assert((a0 as nat) * (r1 as nat) < 2nat * nb88) by (nonlinear_arith)
            requires (a0 as nat) < 2nat * nb44, (r1 as nat) < nb44, nb44 * nb44 == nb88;
        assert((a1 as nat) * (r0 as nat) < 3nat * nb88) by (nonlinear_arith)
            requires (a1 as nat) < 2nat * nb44 + 128nat, (r0 as nat) < nb44,
                nb44 * nb44 == nb88, nb44 > 1000nat;
        assert((a2 as nat) * (20nat * (r2 as nat)) < 4nat * nb88) by (nonlinear_arith)
            requires (a2 as nat) < 2nat * nb42, (r2 as nat) < nb42,
                nb44 == 4nat * nb42, nb44 * nb44 == nb88;
    };
    assert(c1_n < 12nat * nb44) by (nonlinear_arith)
        requires c1_n == s1_n / nb44, s1_n < 12nat * nb88, nb44 * nb44 == nb88, nb44 > 0;
    assert(s2_n < 6nat * nb88) by {
        assert(12nat * b44() < b88()) by (compute_only);
        assert((a0 as nat) * (r2 as nat) < nb88) by (nonlinear_arith)
            requires (a0 as nat) < 2nat * nb44, (r2 as nat) < nb42,
                nb44 == 4nat * nb42, nb44 * nb44 == nb88;
        assert((a1 as nat) * (r1 as nat) < 3nat * nb88) by (nonlinear_arith)
            requires (a1 as nat) < 2nat * nb44 + 128nat, (r1 as nat) < nb44,
                nb44 * nb44 == nb88, nb44 > 1000nat;
        assert((a2 as nat) * (r0 as nat) < nb88) by (nonlinear_arith)
            requires (a2 as nat) < 2nat * nb42, (r0 as nat) < nb44,
                nb44 == 4nat * nb42, nb44 * nb44 == nb88;
    };
    assert(c2_n < 24nat * nb44) by (nonlinear_arith)
        requires c2_n == s2_n / nb42, s2_n < 6nat * nb88, nb44 * nb44 == nb88, nb44 == 4nat * nb42, nb42 > 0;
    assert(b0_n < 121nat * nb44 && c_last_n < 128nat) by {
        assert((t0_u as nat) < nb44);
        assert(c_last_n < 121nat) by (nonlinear_arith)
            requires c_last_n == b0_n / nb44, b0_n < 121nat * nb44, nb44 > 0;
    };
    assert(b44() + 128nat < b64()) by (compute_only);
    let c_last_u = c_last_n as u64;
    let nl1_u = ((t1_u as nat) + (c_last_u as nat)) as u64;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(b0_n as int, b44() as int);
    assert(s0_n % b44() < b44() && s1_n % b44() < b44() && s2_n % b42() < b42() && b0_n % b44() < b44());
    lemma_poly1305_mul3_mod_math(a0, a1, a2, r0, r1, r2, s0_n, s1_n, s2_n, t0_u, t1_u, nl2_u, c0_n, c1_n, c2_n, nl0_u, nl1_u, c_last_u);

    let s2 = lemma_p1305_body_c0(code, code_base, exts, idx + 9, s1);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 9, 12);
    assert(44nat * b88() < b44() * b64() && 12nat * b88() < b44() * b64() && 6nat * b88() < b42() * b64()) by (compute_only);
    assert((spec_reg64(s2, REG_RCX) as nat) < b44()) by (nonlinear_arith)
        requires (spec_reg64(s2, REG_RBX) as nat) + (spec_reg64(s2, REG_RCX) as nat) * p64() == s0_n,
            s0_n < 44nat * b88(), 44nat * b88() < b44() * b64(), p64() == b64();
    lemma_mem_range_writable_subrange(s2, (sb + 0x20u64) as u64, 16, (sb + 0x20u64) as u64, 8);
    let s3 = lemma_p1305_body_c0_red(code, code_base, exts, idx + 21, s2);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 21, 5);
    let s4 = lemma_p1305_body_c1(code, code_base, exts, idx + 26, s3);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s4, 26, 12);
    assert((spec_reg64(s4, REG_RCX) as nat) < b44()) by (nonlinear_arith)
        requires (spec_reg64(s4, REG_RBX) as nat) + (spec_reg64(s4, REG_RCX) as nat) * p64() == s1_n,
            s1_n < 12nat * b88(), 12nat * b88() < b44() * b64(), p64() == b64();
    lemma_mem_range_writable_subrange(s4, (sb + 0x20u64) as u64, 16, (sb + 0x28u64) as u64, 8);
    let s5 = lemma_p1305_body_c1_red(code, code_base, exts, idx + 38, s4);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s5, 38, 5);
    lemma_mem_read_u64_frame(s3.mem, s5.mem, (sb + 0x28u64) as u64, 8, (sb + 0x20u64) as u64);
    let s6 = lemma_p1305_body_c2(code, code_base, exts, idx + 43, s5);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s6, 43, 12);
    assert(s6.mem == s5.mem);
    assert((spec_read_u64_mem(s6.mem, (sb + 0x20u64) as u64) as nat) < b44());
    assert((spec_read_u64_mem(s6.mem, (sb + 0x28u64) as u64) as nat) < b44());
    lemma_mem_range_readable_subrange(s6, (sb + 0x18u64) as u64, 8, (sb + 0x18u64) as u64, 8);
    assert((spec_reg64(s6, REG_RCX) as nat) < b42()) by (nonlinear_arith)
        requires (spec_reg64(s6, REG_RBX) as nat) + (spec_reg64(s6, REG_RCX) as nat) * p64() == s2_n,
            s2_n < 6nat * b88(), 6nat * b88() < b42() * b64(), p64() == b64();
    assert(((spec_reg64(s6, REG_RBX) as nat) + (spec_reg64(s6, REG_RCX) as nat) * b64()) / b42() < 24nat * b44()) by {
        assert((spec_reg64(s6, REG_RBX) as nat) + (spec_reg64(s6, REG_RCX) as nat) * b64() == s2_n);
    };
    let (s7, _c2, _cl) = lemma_p1305_body_c2_red(code, code_base, exts, idx + 55, s6);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s7, 55, 13);
    lemma_mem_eq_outside_mono(s2.mem, s3.mem, (sb + 0x20u64) as u64, 8, (sb + 0x20u64) as u64, 16);
    lemma_mem_eq_outside_mono(s4.mem, s5.mem, (sb + 0x28u64) as u64, 8, (sb + 0x20u64) as u64, 16);
    lemma_mem_eq_outside_trans(s2.mem, s3.mem, s5.mem, (sb + 0x20u64) as u64, 16);
    s7
}

proof fn lemma_p1305_tail_zero(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 5 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(567u64),
        1u64 <= spec_reg64(s0, REG_R9) && spec_reg64(s0, REG_R9) < 16u64,
        (spec_reg64(s0, REG_RSP) as nat) + 16 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RSP), 16),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(583u64),
        spec_reg64(s, REG_RAX) == 0u64,
        forall|r: u8| r < 16u8 && r != REG_RAX ==> spec_reg64(s, r) == spec_reg64(s0, r),
        forall|k: int| 0 <= k < 16 ==> #[trigger] s.mem[(spec_reg64(s0, REG_RSP) + k) as u64] == 0u8,
        forall|addr: u64|
            !((spec_reg64(s0, REG_RSP) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat) + 16)
                ==> s.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_165 = s0;
    // [165] off=567 (len=3): test   r9,r9
    lemma_decode_test_rr64(code, 567, s_165.rip, REG_R9, REG_R9);
    let s_166 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 0) as int], s_165, 3usize, AluOp::Test, Width::W64, true, REG_R9, Operand::Reg(REG_R9), spec_reg64(s_165, REG_R9));
    lemma_test_r64_zf(spec_reg64(s_165, REG_R9), s_165.flags.cf, s_165.flags.df);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_165, s_166, 0);
    let rp_165_0 = s_165.rip; let rn_165_0 = s_166.rip;
    assert(rn_165_0 == code_base.wrapping_add(570u64)) by (bit_vector) requires rp_165_0 == code_base.wrapping_add(567u64), rn_165_0 == rp_165_0.wrapping_add(3u64);
    // [166] off=570 (len=2): je     0x140005603
    lemma_decode_jcc_rel8(code, 570, s_166.rip, 0x74u8, 0x37u8);
    assert((0x74u8 & 0xfu8) == 4u8) by (bit_vector);
    assert(spec_sext_u8_to_u64(0x37u8) == 0x37u64) by (bit_vector);
    let rip_j = s_166.rip;
    assert(rip_j.wrapping_add(2u64).wrapping_add(0x37u64) == code_base.wrapping_add(627u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(570u64);
    lemma_eval_cond_cc(s_166.flags, 4u8);
    let s_167 = lemma_step_jcc(code, code_base, exts[(idx + 1) as int], s_166, 2usize, 4u8, code_base.wrapping_add(627u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_166, s_167, 1);
    // [167] off=572 (len=2): xor    eax,eax
    lemma_decode_xor_rr32(code, 572, s_167.rip, REG_RAX, REG_RAX);
    let s_168 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_167, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_167.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_167, s_168, 2);
    let rp_167_2 = s_167.rip; let rn_167_2 = s_168.rip;
    assert(rn_167_2 == code_base.wrapping_add(574u64)) by (bit_vector) requires rp_167_2 == code_base.wrapping_add(572u64), rn_167_2 == rp_167_2.wrapping_add(2u64);
    // [168] off=574 (len=4): mov    QWORD PTR [rsp],rax
    lemma_mem_range_writable_subrange(s_168, sb, 16, (sb + 0u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 574, s_168.rip, 0i8, REG_RAX, false);
    let s_169 = lemma_step_mov_mr64(code, code_base, exts[(idx + 3) as int], s_168, 4usize, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, (spec_reg64(s_168, REG_RSP) + 0u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_168, s_169, 3);
    let rp_168_3 = s_168.rip; let rn_168_3 = s_169.rip;
    assert(rn_168_3 == code_base.wrapping_add(578u64)) by (bit_vector) requires rp_168_3 == code_base.wrapping_add(574u64), rn_168_3 == rp_168_3.wrapping_add(4u64);
    lemma_mem_eq_outside_write_u64(s_168.mem, (spec_reg64(s_168, REG_RSP) + 0u64) as u64, spec_reg64(s_168, REG_RAX), sb, 16);
    lemma_mem_eq_outside_trans(s0.mem, s_168.mem, s_169.mem, sb, 16);
    // [169] off=578 (len=5): mov    QWORD PTR [rsp+0x8],rax
    lemma_mem_range_writable_subrange(s_169, sb, 16, (sb + 8u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 578, s_169.rip, 8i8, REG_RAX, true);
    let s_170 = lemma_step_mov_mr64(code, code_base, exts[(idx + 4) as int], s_169, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, (spec_reg64(s_169, REG_RSP) + 8u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_169, s_170, 4);
    let rp_169_4 = s_169.rip; let rn_169_4 = s_170.rip;
    assert(rn_169_4 == code_base.wrapping_add(583u64)) by (bit_vector) requires rp_169_4 == code_base.wrapping_add(578u64), rn_169_4 == rp_169_4.wrapping_add(5u64);
    lemma_mem_eq_outside_write_u64(s_169.mem, (spec_reg64(s_169, REG_RSP) + 8u64) as u64, spec_reg64(s_169, REG_RAX), sb, 16);
    lemma_mem_eq_outside_trans(s0.mem, s_169.mem, s_170.mem, sb, 16);
    lemma_write_u64_zero_bytes(s_168.mem, sb);
    lemma_write_u64_zero_bytes(s_169.mem, (sb + 8u64) as u64);
    lemma_read_write_mem64_disjoint(s_169.mem, (sb + 8u64) as u64, sb, 0u64);
    assert(forall|k: int| 0 <= k < 16 ==> #[trigger] s_170.mem[(sb + k) as u64] == 0u8) by {
        assert forall|k: int| 0 <= k < 16 implies #[trigger] s_170.mem[(sb + k) as u64] == 0u8 by {
            if k < 8 {
                assert(s_170.mem[(sb + k) as u64] == s_169.mem[(sb + k) as u64]);
            } else {
                assert((sb + k) as u64 == ((sb + 8u64) + (k - 8)) as u64);
            }
        };
    };
    assert(spec_reg64(s_168, REG_RAX) == 0u64);
    assert(s_170.regs == s_168.regs);
    assert(s_167.regs == s0.regs);
    assert(spec_reg64(s_170, REG_RAX) == 0u64);
    assert forall|r: u8| r < 16u8 && r != REG_RAX implies spec_reg64(s_170, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s_168, r) == spec_reg64(s_167, r));
    };
    s_170
}

proof fn lemma_p1305_tail_copy_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    data_ptr: u64, data: Seq<u8>, pos: nat, rem: nat,
) -> (res: (SpecConcreteState, nat))
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 5 * (rem - (spec_reg64(s0, REG_RAX) as nat)) <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(583u64),
        1 <= rem && rem < 16,
        pos + rem == data.len(),
        (data_ptr as nat) + data.len() <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_R8) == (data_ptr + pos) as u64,
        spec_reg64(s0, REG_R9) == rem as u64,
        (spec_reg64(s0, REG_RAX) as nat) < rem,
        (spec_reg64(s0, REG_RSP) as nat) + 16 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (data_ptr + pos) as u64, rem),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RSP), 16),
        spec_ranges_disjoint(spec_reg64(s0, REG_RSP), 16, (data_ptr + pos) as u64, rem),
        forall|k: int| 0 <= k < (spec_reg64(s0, REG_RAX) as int) ==> #[trigger] s0.mem[(spec_reg64(s0, REG_RSP) + k) as u64] == data[pos as int + k],
        forall|k: int| (spec_reg64(s0, REG_RAX) as int) <= k < 16 ==> #[trigger] s0.mem[(spec_reg64(s0, REG_RSP) + k) as u64] == 0u8,
        forall|k: int| 0 <= k < rem as int ==> #[trigger] s0.mem[((data_ptr + pos) + k) as u64] == data[pos as int + k],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, res.1) == Some(res.0),
        res.1 == 5 * (rem - (spec_reg64(s0, REG_RAX) as nat)),
        res.0.regs.len() == 128, res.0.ymm == s0.ymm, spec_perms_eq(s0, res.0),
        res.0.rip == code_base.wrapping_add(599u64),
        forall|r: u8| r < 16u8 && r != REG_RAX && r != REG_RCX ==> spec_reg64(res.0, r) == spec_reg64(s0, r),
        forall|k: int| 0 <= k < 16 ==>
            #[trigger] res.0.mem[(spec_reg64(s0, REG_RSP) + k) as u64] == (if k < rem as int { data[pos as int + k] } else { 0u8 }),
        forall|addr: u64|
            !((spec_reg64(s0, REG_RSP) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat) + 16)
                ==> res.0.mem[addr] == s0.mem[addr],
    decreases rem - (spec_reg64(s0, REG_RAX) as nat),
{
    let sb = spec_reg64(s0, REG_RSP);
    let i = spec_reg64(s0, REG_RAX);
    lemma_mem_range_readable_subrange(s0, (data_ptr + pos) as u64, rem, ((data_ptr + pos) + i) as u64, 1);
    lemma_mem_range_writable_subrange(s0, sb, 16, (sb + i) as u64, 1);
    let r8_0: u64 = spec_reg64(s0, REG_R8);
    assert(i.wrapping_mul(1u64) == i);
    assert(r8_0.wrapping_add(i).wrapping_add(0u64) == (r8_0 + i) as u64);
    assert(sb.wrapping_add(i).wrapping_add(0u64) == (sb + i) as u64);
    let s_170 = s0;
    // [170] off=583 (len=5): movzx  ecx,BYTE PTR [r8+rax*1]
    assert((REG_R8 & 7u8) != 5u8) by (bit_vector);
    lemma_decode_movzx_r32_m8_sib(code, 583, s_170.rip, REG_RCX, REG_R8, REG_RAX);
    let s_171 = lemma_step_movzx_m8_w32(code, code_base, exts[(idx + 0) as int], s_170, 5usize, REG_RCX, MemAddr { base: Some(REG_R8), index: Some((REG_RAX, 1u8)), disp: 0i64, rip_rel: false }, (spec_reg64(s_170, REG_R8) + spec_reg64(s_170, REG_RAX)) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_170, s_171, 0);
    let rp_170_0 = s_170.rip; let rn_170_0 = s_171.rip;
    assert(rn_170_0 == code_base.wrapping_add(588u64)) by (bit_vector) requires rp_170_0 == code_base.wrapping_add(583u64), rn_170_0 == rp_170_0.wrapping_add(5u64);
    // [171] off=588 (len=3): mov    BYTE PTR [rsp+rax*1],cl
    lemma_decode_mov_m8_sib_r8_norex(code, 588, s_171.rip, REG_RCX, REG_RSP, REG_RAX);
    let s_172 = lemma_step_mov_m8_r8_norex(code, code_base, exts[(idx + 1) as int], s_171, 3usize, MemAddr { base: Some(REG_RSP), index: Some((REG_RAX, 1u8)), disp: 0i64, rip_rel: false }, REG_RCX, (spec_reg64(s_171, REG_RSP) + spec_reg64(s_171, REG_RAX)) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_171, s_172, 1);
    let rp_171_1 = s_171.rip; let rn_171_1 = s_172.rip;
    assert(rn_171_1 == code_base.wrapping_add(591u64)) by (bit_vector) requires rp_171_1 == code_base.wrapping_add(588u64), rn_171_1 == rp_171_1.wrapping_add(3u64);
    // [172] off=591 (len=3): inc    rax
    lemma_decode_inc_r64(code, 591, s_172.rip, REG_RAX);
    let s_173 = lemma_step_inc_r64(code, code_base, exts[(idx + 2) as int], s_172, 3usize, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_172, s_173, 2);
    let rp_172_2 = s_172.rip; let rn_172_2 = s_173.rip;
    assert(rn_172_2 == code_base.wrapping_add(594u64)) by (bit_vector) requires rp_172_2 == code_base.wrapping_add(591u64), rn_172_2 == rp_172_2.wrapping_add(3u64);
    // [173] off=594 (len=3): cmp    rax,r9
    lemma_decode_alu_rr64(code, 594, s_173.rip, 0x39u8, AluOp::Cmp, REG_RAX, REG_R9);
    let s_174 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 3) as int], s_173, 3usize, AluOp::Cmp, Width::W64, true, REG_RAX, Operand::Reg(REG_R9), spec_reg64(s_173, REG_R9));
    lemma_cmp_r64_cf(spec_reg64(s_173, REG_RAX), spec_reg64(s_173, REG_R9), s_173.flags.cf, s_173.flags.df);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_173, s_174, 3);
    let rp_173_3 = s_173.rip; let rn_173_3 = s_174.rip;
    assert(rn_173_3 == code_base.wrapping_add(597u64)) by (bit_vector) requires rp_173_3 == code_base.wrapping_add(594u64), rn_173_3 == rp_173_3.wrapping_add(3u64);
    // [174] off=597 (len=2): jb     0x1400055d7
    lemma_decode_jcc_rel8(code, 597, s_174.rip, 0x72u8, 0xf0u8);
    assert((0x72u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_sext_u8_to_u64(0xf0u8) == 0xfffffffffffffff0u64) by (bit_vector);
    let rip_j = s_174.rip;
    assert(rip_j.wrapping_add(2u64).wrapping_add(0xfffffffffffffff0u64) == code_base.wrapping_add(583u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(597u64);
    lemma_eval_cond_cc(s_174.flags, 2u8);
    let s_175 = lemma_step_jcc(code, code_base, exts[(idx + 4) as int], s_174, 2usize, 2u8, code_base.wrapping_add(583u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_174, s_175, 4);
    let next_i = i.wrapping_add(1u64);
    assert(next_i == (i + 1u64) as u64);
    let db = data[pos as int + i as int];
    let rcx_2 = spec_reg64(s_172, REG_RCX);
    assert((rcx_2 & 0xffu64) as u8 == db) by (bit_vector)
        requires rcx_2 == (db as u64);
    assert forall|r: u8| r < 16u8 && r != REG_RAX && r != REG_RCX
        implies spec_reg64(s_175, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s_171, r) == spec_reg64(s_170, r));
        assert(spec_reg64(s_173, r) == spec_reg64(s_172, r));
    };
    if (next_i as nat) < rem {
        assert(s_175.rip == code_base.wrapping_add(583u64));
        assert(s_175.mem == s_172.mem);
        assert(spec_reg64(s_175, REG_RAX) == next_i);
        assert(spec_reg64(s_171, REG_RSP) == sb && spec_reg64(s_173, REG_RSP) == sb);
        assert(spec_reg64(s_175, REG_RSP) == sb);
        assert(spec_reg64(s_171, REG_R8) == (data_ptr + pos) as u64 && spec_reg64(s_173, REG_R8) == (data_ptr + pos) as u64);
        assert(spec_reg64(s_175, REG_R8) == (data_ptr + pos) as u64);
        assert(spec_reg64(s_171, REG_R9) == rem as u64 && spec_reg64(s_173, REG_R9) == rem as u64);
        assert(spec_reg64(s_175, REG_R9) == rem as u64);
        assert forall|k: int| 0 <= k < (next_i as int) implies #[trigger] s_175.mem[(sb + k) as u64] == data[pos as int + k] by {
            if k == i as int {
                assert((sb + k) as u64 == (sb + i) as u64);
            } else {
                assert((sb + k) as u64 != (sb + i) as u64);
                assert(s_172.mem[(sb + k) as u64] == s0.mem[(sb + k) as u64]);
            }
        };
        assert forall|k: int| (next_i as int) <= k < 16 implies #[trigger] s_175.mem[(sb + k) as u64] == 0u8 by {
            assert((sb + k) as u64 != (sb + i) as u64);
            assert(s_172.mem[(sb + k) as u64] == s0.mem[(sb + k) as u64]);
        };
        assert forall|k: int| 0 <= k < rem as int implies #[trigger] s_175.mem[((data_ptr + pos) + k) as u64] == data[pos as int + k] by {
            assert(((data_ptr + pos) + k) as u64 != (sb + i) as u64);
            assert(s_172.mem[((data_ptr + pos) + k) as u64] == s0.mem[((data_ptr + pos) + k) as u64]);
        };
        let (s_fin, n_rest) = lemma_p1305_tail_copy_loop(code, code_base, exts, idx + 5, s_175, data_ptr, data, pos, rem);
        lemma_exec_seq(code, code_base, exts, idx, s0, s_175, s_fin, 5, n_rest);
        (s_fin, 5 + n_rest)
    } else {
        assert(s_175.rip == code_base.wrapping_add(599u64));
        (s_175, 5)
    }
}

proof fn lemma_p1305_tail_load_jmp(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 7 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(599u64),
        (spec_reg64(s0, REG_RSP) as nat) + 16 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RSP), 16),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 16),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 7) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(326u64),
        spec_reg64(s, REG_RAX) == spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 8u64) as u64),
        spec_reg64(s, REG_R9) == 0u64,
        forall|r: u8| r < 16u8 && r != REG_RAX && r != REG_RCX && r != REG_RDX && r != REG_R9 ==> spec_reg64(s, r) == spec_reg64(s0, r),
        forall|k: int| 0 <= k < 16 ==> #[trigger] s.mem[(spec_reg64(s0, REG_RSP) + k) as u64] == 0u8,
        forall|addr: u64|
            !((spec_reg64(s0, REG_RSP) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat) + 16)
                ==> s.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_175 = s0;
    // [175] off=599 (len=4): mov    rax,QWORD PTR [rsp]
    lemma_mem_range_readable_subrange(s_175, sb, 16, (sb + 0u64) as u64, 8);
    lemma_decode_mov_rm64_rsp_disp(code, 599, s_175.rip, REG_RAX, 0i8, false);
    let s_176 = lemma_step_mov_rm64(code, code_base, exts[(idx + 0) as int], s_175, 4usize, REG_RAX, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, (spec_reg64(s_175, REG_RSP) + 0u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_175, s_176, 0);
    let rp_175_0 = s_175.rip; let rn_175_0 = s_176.rip;
    assert(rn_175_0 == code_base.wrapping_add(603u64)) by (bit_vector) requires rp_175_0 == code_base.wrapping_add(599u64), rn_175_0 == rp_175_0.wrapping_add(4u64);
    // [176] off=603 (len=5): mov    rdx,QWORD PTR [rsp+0x8]
    lemma_mem_range_readable_subrange(s_176, sb, 16, (sb + 8u64) as u64, 8);
    lemma_decode_mov_rm64_rsp_disp(code, 603, s_176.rip, REG_RDX, 8i8, true);
    let s_177 = lemma_step_mov_rm64(code, code_base, exts[(idx + 1) as int], s_176, 5usize, REG_RDX, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, (spec_reg64(s_176, REG_RSP) + 8u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_176, s_177, 1);
    let rp_176_1 = s_176.rip; let rn_176_1 = s_177.rip;
    assert(rn_176_1 == code_base.wrapping_add(608u64)) by (bit_vector) requires rp_176_1 == code_base.wrapping_add(603u64), rn_176_1 == rp_176_1.wrapping_add(5u64);
    // [177] off=608 (len=2): xor    ecx,ecx
    lemma_decode_xor_rr32(code, 608, s_177.rip, REG_RCX, REG_RCX);
    let s_178 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_177, 2usize, AluOp::Xor, Width::W32, true, REG_RCX, Operand::Reg(REG_RCX), spec_read_reg_concrete(s_177.regs, REG_RCX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_177, s_178, 2);
    let rp_177_2 = s_177.rip; let rn_177_2 = s_178.rip;
    assert(rn_177_2 == code_base.wrapping_add(610u64)) by (bit_vector) requires rp_177_2 == code_base.wrapping_add(608u64), rn_177_2 == rp_177_2.wrapping_add(2u64);
    // [178] off=610 (len=4): mov    QWORD PTR [rsp],rcx
    lemma_mem_range_writable_subrange(s_178, sb, 16, (sb + 0u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 610, s_178.rip, 0i8, REG_RCX, false);
    let s_179 = lemma_step_mov_mr64(code, code_base, exts[(idx + 3) as int], s_178, 4usize, MemAddr { base: Some(REG_RSP), index: None, disp: 0i64, rip_rel: false }, (spec_reg64(s_178, REG_RSP) + 0u64) as u64, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_178, s_179, 3);
    let rp_178_3 = s_178.rip; let rn_178_3 = s_179.rip;
    assert(rn_178_3 == code_base.wrapping_add(614u64)) by (bit_vector) requires rp_178_3 == code_base.wrapping_add(610u64), rn_178_3 == rp_178_3.wrapping_add(4u64);
    lemma_mem_eq_outside_write_u64(s_178.mem, (spec_reg64(s_178, REG_RSP) + 0u64) as u64, spec_reg64(s_178, REG_RCX), sb, 16);
    lemma_mem_eq_outside_trans(s0.mem, s_178.mem, s_179.mem, sb, 16);
    // [179] off=614 (len=5): mov    QWORD PTR [rsp+0x8],rcx
    lemma_mem_range_writable_subrange(s_179, sb, 16, (sb + 8u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 614, s_179.rip, 8i8, REG_RCX, true);
    let s_180 = lemma_step_mov_mr64(code, code_base, exts[(idx + 4) as int], s_179, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 8i64, rip_rel: false }, (spec_reg64(s_179, REG_RSP) + 8u64) as u64, REG_RCX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_179, s_180, 4);
    let rp_179_4 = s_179.rip; let rn_179_4 = s_180.rip;
    assert(rn_179_4 == code_base.wrapping_add(619u64)) by (bit_vector) requires rp_179_4 == code_base.wrapping_add(614u64), rn_179_4 == rp_179_4.wrapping_add(5u64);
    lemma_mem_eq_outside_write_u64(s_179.mem, (spec_reg64(s_179, REG_RSP) + 8u64) as u64, spec_reg64(s_179, REG_RCX), sb, 16);
    lemma_mem_eq_outside_trans(s0.mem, s_179.mem, s_180.mem, sb, 16);
    // [180] off=619 (len=3): xor    r9d,r9d
    lemma_decode_xor_rr32(code, 619, s_180.rip, REG_R9, REG_R9);
    let s_181 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s_180, 3usize, AluOp::Xor, Width::W32, true, REG_R9, Operand::Reg(REG_R9), spec_read_reg_concrete(s_180.regs, REG_R9, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_180, s_181, 5);
    let rp_180_5 = s_180.rip; let rn_180_5 = s_181.rip;
    assert(rn_180_5 == code_base.wrapping_add(622u64)) by (bit_vector) requires rp_180_5 == code_base.wrapping_add(619u64), rn_180_5 == rp_180_5.wrapping_add(3u64);
    // [181] off=622 (len=5): jmp    0x1400054d6
    assert((0xfffffed3u32 & 0xffu32) as u8 == 0xd3u8 && ((0xfffffed3u32 >> 8u32) & 0xffu32) as u8 == 0xfeu8 && ((0xfffffed3u32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0xfffffed3u32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    lemma_decode_jmp_rel32(code, 622, s_181.rip, 0xfffffed3u32);
    assert(spec_sext_u32_to_u64(0xfffffed3u32) == 0xfffffffffffffed3u64) by (bit_vector);
    let rip_j = s_181.rip;
    assert(rip_j.wrapping_add(5u64).wrapping_add(0xfffffffffffffed3u64) == code_base.wrapping_add(326u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(622u64);
    let s_182 = lemma_step_jmp(code, code_base, exts[(idx + 6) as int], s_181, 5usize, code_base.wrapping_add(326u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_181, s_182, 6);
    lemma_write_u64_zero_bytes(s_178.mem, sb);
    lemma_write_u64_zero_bytes(s_179.mem, (sb + 8u64) as u64);
    assert(spec_reg64(s_178, REG_RCX) == 0u64);
    assert(spec_reg64(s_178, REG_RAX) == spec_reg64(s_177, REG_RAX));
    assert(spec_reg64(s_181, REG_RAX) == spec_reg64(s_180, REG_RAX));
    assert(spec_reg64(s_182, REG_RAX) == spec_reg64(s_176, REG_RAX));
    assert(spec_reg64(s_178, REG_RDX) == spec_reg64(s_177, REG_RDX));
    assert(spec_reg64(s_181, REG_RDX) == spec_reg64(s_180, REG_RDX));
    assert(spec_reg64(s_182, REG_RDX) == spec_reg64(s_177, REG_RDX));
    assert(spec_reg64(s_176, REG_RAX) == spec_read_u64_mem(s0.mem, sb));
    assert(spec_reg64(s_177, REG_RDX) == spec_read_u64_mem(s0.mem, (sb + 8u64) as u64));
    assert(spec_reg64(s_181, REG_R9) == 0u64);
    assert forall|r: u8| r < 16u8 && r != REG_RAX && r != REG_RCX && r != REG_RDX && r != REG_R9
        implies spec_reg64(s_182, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s_176, r) == spec_reg64(s_175, r));
        assert(spec_reg64(s_177, r) == spec_reg64(s_176, r));
        assert(spec_reg64(s_178, r) == spec_reg64(s_177, r));
        assert(spec_reg64(s_180, r) == spec_reg64(s_178, r));
        assert(spec_reg64(s_181, r) == spec_reg64(s_180, r));
    };
    assert(forall|k: int| 0 <= k < 16 ==> #[trigger] s_182.mem[(sb + k) as u64] == 0u8) by {
        assert forall|k: int| 0 <= k < 16 implies #[trigger] s_182.mem[(sb + k) as u64] == 0u8 by {
            if k < 8 {
                assert(s_180.mem[(sb + k) as u64] == s_179.mem[(sb + k) as u64]);
            } else {
                assert((sb + k) as u64 == ((sb + 8u64) + (k - 8)) as u64);
            }
        };
    };
    s_182
}

proof fn lemma_p1305_after_body_done(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 3 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(550u64),
        spec_reg64(s0, REG_R9) == 0u64,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 3) == Some(s),
        s.regs == s0.regs, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(627u64),
{
    let s_160 = s0;
    // [160] off=550 (len=3): test   r9,r9
    lemma_decode_test_rr64(code, 550, s_160.rip, REG_R9, REG_R9);
    let s_161 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 0) as int], s_160, 3usize, AluOp::Test, Width::W64, true, REG_R9, Operand::Reg(REG_R9), spec_reg64(s_160, REG_R9));
    lemma_test_r64_zf(spec_reg64(s_160, REG_R9), s_160.flags.cf, s_160.flags.df);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_160, s_161, 0);
    let rp_160_0 = s_160.rip; let rn_160_0 = s_161.rip;
    assert(rn_160_0 == code_base.wrapping_add(553u64)) by (bit_vector) requires rp_160_0 == code_base.wrapping_add(550u64), rn_160_0 == rp_160_0.wrapping_add(3u64);
    // [161] off=553 (len=2): jne    0x1400055bd
    lemma_decode_jcc_rel8(code, 553, s_161.rip, 0x75u8, 0x2u8);
    assert((0x75u8 & 0xfu8) == 5u8) by (bit_vector);
    assert(spec_sext_u8_to_u64(0x2u8) == 0x2u64) by (bit_vector);
    let rip_j = s_161.rip;
    assert(rip_j.wrapping_add(2u64).wrapping_add(0x2u64) == code_base.wrapping_add(557u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(553u64);
    lemma_eval_cond_cc(s_161.flags, 5u8);
    let s_162 = lemma_step_jcc(code, code_base, exts[(idx + 1) as int], s_161, 2usize, 5u8, code_base.wrapping_add(557u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_161, s_162, 1);
    // [162] off=555 (len=2): jmp    0x140005603
    lemma_decode_jmp_rel8(code, 555, s_162.rip, 0x46u8);
    assert(spec_sext_u8_to_u64(0x46u8) == 0x46u64) by (bit_vector);
    let rip_j = s_162.rip;
    assert(rip_j.wrapping_add(2u64).wrapping_add(0x46u64) == code_base.wrapping_add(627u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(555u64);
    let s_163 = lemma_step_jmp(code, code_base, exts[(idx + 2) as int], s_162, 2usize, code_base.wrapping_add(627u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_162, s_163, 2);
    s_163
}

proof fn lemma_p1305_after_body_cont(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 4 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(550u64),
        spec_reg64(s0, REG_R9) > 0u64,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s),
        s.regs == s0.regs, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(if spec_reg64(s0, REG_R9) >= 16u64 { 301u64 } else { 567u64 }),
{
    let s_160 = s0;
    // [160] off=550 (len=3): test   r9,r9
    lemma_decode_test_rr64(code, 550, s_160.rip, REG_R9, REG_R9);
    let s_161 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 0) as int], s_160, 3usize, AluOp::Test, Width::W64, true, REG_R9, Operand::Reg(REG_R9), spec_reg64(s_160, REG_R9));
    lemma_test_r64_zf(spec_reg64(s_160, REG_R9), s_160.flags.cf, s_160.flags.df);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_160, s_161, 0);
    let rp_160_0 = s_160.rip; let rn_160_0 = s_161.rip;
    assert(rn_160_0 == code_base.wrapping_add(553u64)) by (bit_vector) requires rp_160_0 == code_base.wrapping_add(550u64), rn_160_0 == rp_160_0.wrapping_add(3u64);
    // [161] off=553 (len=2): jne    0x1400055bd
    lemma_decode_jcc_rel8(code, 553, s_161.rip, 0x75u8, 0x2u8);
    assert((0x75u8 & 0xfu8) == 5u8) by (bit_vector);
    assert(spec_sext_u8_to_u64(0x2u8) == 0x2u64) by (bit_vector);
    let rip_j = s_161.rip;
    assert(rip_j.wrapping_add(2u64).wrapping_add(0x2u64) == code_base.wrapping_add(557u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(553u64);
    lemma_eval_cond_cc(s_161.flags, 5u8);
    let s_162 = lemma_step_jcc(code, code_base, exts[(idx + 1) as int], s_161, 2usize, 5u8, code_base.wrapping_add(557u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_161, s_162, 1);
    assert(s_162.rip == code_base.wrapping_add(557u64));
    assert((0x10u64 & 0xffff_ffff_ffff_ffffu64) == 0x10u64) by (bit_vector);
    // [163] off=557 (len=4): cmp    r9,0x10
    lemma_decode_cmp_r64_imm8(code, 557, s_162.rip, REG_R9, 0x10u8);
    let s_163 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 2) as int], s_162, 4usize, AluOp::Cmp, Width::W64, true, REG_R9, Operand::Imm(0x10u64), 0x10u64);
    lemma_cmp_r64_cf(spec_reg64(s_162, REG_R9), 0x10u64, s_162.flags.cf, s_162.flags.df);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_162, s_163, 2);
    let rp_163_2 = s_162.rip; let rn_163_2 = s_163.rip;
    assert(rn_163_2 == code_base.wrapping_add(561u64)) by (bit_vector) requires rp_163_2 == code_base.wrapping_add(557u64), rn_163_2 == rp_163_2.wrapping_add(4u64);
    // [164] off=561 (len=6): jae    0x1400054bd
    assert((0xfffffef6u32 & 0xffu32) as u8 == 0xf6u8 && ((0xfffffef6u32 >> 8u32) & 0xffu32) as u8 == 0xfeu8 && ((0xfffffef6u32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0xfffffef6u32 >> 24u32) & 0xffu32) as u8 == 0xffu8) by (bit_vector);
    lemma_decode_jcc_rel32(code, 561, s_163.rip, 0x83u8, 0xfffffef6u32);
    assert((0x83u8 & 0xfu8) == 3u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0xfffffef6u32) == 0xfffffffffffffef6u64) by (bit_vector);
    let rip_j = s_163.rip;
    assert(rip_j.wrapping_add(6u64).wrapping_add(0xfffffffffffffef6u64) == code_base.wrapping_add(301u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(561u64);
    lemma_eval_cond_cc(s_163.flags, 3u8);
    let s_164 = lemma_step_jcc(code, code_base, exts[(idx + 3) as int], s_163, 6usize, 3u8, code_base.wrapping_add(301u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_163, s_164, 3);
    s_164
}

proof fn lemma_p1305_load_block_full(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 4 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(311u64),
        (spec_reg64(s0, REG_R8) as nat) + 16 <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_R9) >= 16u64,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R8), 16),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(326u64),
        spec_reg64(s, REG_RAX) == spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_R8)),
        spec_reg64(s, REG_RDX) == spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_R8) + 8u64) as u64),
        spec_reg64(s, REG_R8) == (spec_reg64(s0, REG_R8) + 16u64) as u64,
        spec_reg64(s, REG_R9) == (spec_reg64(s0, REG_R9) - 16u64) as u64,
        forall|r: u8| r < 16u8 && r != REG_RAX && r != REG_RDX && r != REG_R8 && r != REG_R9 ==> spec_reg64(s, r) == spec_reg64(s0, r),
{
    let r8 = spec_reg64(s0, REG_R8);
    let r9 = spec_reg64(s0, REG_R9);
    let s_88 = s0;
    // [88] off=311 (len=3): mov    rax,QWORD PTR [r8]
    lemma_mem_range_readable_subrange(s_88, r8, 16, (r8 + 0u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 311, s_88.rip, REG_RAX, REG_R8, 0i8, false);
    let s_89 = lemma_step_mov_rm64(code, code_base, exts[(idx + 0) as int], s_88, 3usize, REG_RAX, MemAddr { base: Some(REG_R8), index: None, disp: 0i64, rip_rel: false }, (spec_reg64(s_88, REG_R8) + 0u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_88, s_89, 0);
    let rp_88_0 = s_88.rip; let rn_88_0 = s_89.rip;
    assert(rn_88_0 == code_base.wrapping_add(314u64)) by (bit_vector) requires rp_88_0 == code_base.wrapping_add(311u64), rn_88_0 == rp_88_0.wrapping_add(3u64);
    // [89] off=314 (len=4): mov    rdx,QWORD PTR [r8+0x8]
    lemma_mem_range_readable_subrange(s_89, r8, 16, (r8 + 8u64) as u64, 8);
    lemma_decode_mov_rm64_base_disp(code, 314, s_89.rip, REG_RDX, REG_R8, 8i8, true);
    let s_90 = lemma_step_mov_rm64(code, code_base, exts[(idx + 1) as int], s_89, 4usize, REG_RDX, MemAddr { base: Some(REG_R8), index: None, disp: 8i64, rip_rel: false }, (spec_reg64(s_89, REG_R8) + 8u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_89, s_90, 1);
    let rp_89_1 = s_89.rip; let rn_89_1 = s_90.rip;
    assert(rn_89_1 == code_base.wrapping_add(318u64)) by (bit_vector) requires rp_89_1 == code_base.wrapping_add(314u64), rn_89_1 == rp_89_1.wrapping_add(4u64);
    // [90] off=318 (len=4): add    r8,0x10
    lemma_decode_addsub_r64_imm8(code, 318, s_90.rip, 0u8, AluOp::Add, REG_R8, 0x10u8);
    let s_91 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_90, 4usize, AluOp::Add, Width::W64, true, REG_R8, Operand::Imm(0x10u64), 0x10u64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_90, s_91, 2);
    let rp_90_2 = s_90.rip; let rn_90_2 = s_91.rip;
    assert(rn_90_2 == code_base.wrapping_add(322u64)) by (bit_vector) requires rp_90_2 == code_base.wrapping_add(318u64), rn_90_2 == rp_90_2.wrapping_add(4u64);
    // [91] off=322 (len=4): sub    r9,0x10
    lemma_decode_addsub_r64_imm8(code, 322, s_91.rip, 5u8, AluOp::Sub, REG_R9, 0x10u8);
    let s_92 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_91, 4usize, AluOp::Sub, Width::W64, true, REG_R9, Operand::Imm(0x10u64), 0x10u64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_91, s_92, 3);
    let rp_91_3 = s_91.rip; let rn_91_3 = s_92.rip;
    assert(rn_91_3 == code_base.wrapping_add(326u64)) by (bit_vector) requires rp_91_3 == code_base.wrapping_add(322u64), rn_91_3 == rp_91_3.wrapping_add(4u64);
    assert(r8.wrapping_add(16u64) == (r8 + 16u64) as u64 && r9.wrapping_sub(16u64) == (r9 - 16u64) as u64) by (bit_vector)
        requires r9 >= 16u64;
    s_92
}

proof fn lemma_p1305_final_red_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 9 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(627u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(s0, REG_R10) as nat) < b44(),
        (spec_reg64(s0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s0, REG_R12) as nat) < b42(),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 9) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(657u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s, REG_R10) == spec_reg64(s0, REG_R10),
        ({
            let c1 = spec_reg64(s0, REG_R11) >> 44u64;
            let a2 = spec_reg64(s0, REG_R12).wrapping_add(c1);
            spec_reg64(s, REG_R11) == (spec_reg64(s0, REG_R11) & 0x0fff_ffff_ffffu64)
                && spec_reg64(s, REG_R12) == (a2 & (0x0fff_ffff_ffffu64 >> 2u64))
                && spec_reg64(s, REG_RAX) == (a2 >> 42u64)
        }),
{
    let s_182 = s0;
    // [182] off=627 (len=3): mov    rax,r11
    lemma_decode_mov_rr64(code, 627, s_182.rip, REG_RAX, REG_R11);
    let s_183 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_182, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_182, s_183, 0);
    let rp_182_0 = s_182.rip; let rn_182_0 = s_183.rip;
    assert(rn_182_0 == code_base.wrapping_add(630u64)) by (bit_vector) requires rp_182_0 == code_base.wrapping_add(627u64), rn_182_0 == rp_182_0.wrapping_add(3u64);
    // [183] off=630 (len=4): shr    rax,0x2c
    lemma_decode_shift_ri64(code, 630, s_183.rip, ShiftOp::Shr, 5u8, REG_RAX, 44u8, false);
    let s_184 = lemma_step_shift_imm64(code, code_base, exts[(idx + 1) as int], s_183, 4usize, ShiftOp::Shr, REG_RAX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_183, s_184, 1);
    let rp_183_1 = s_183.rip; let rn_183_1 = s_184.rip;
    assert(rn_183_1 == code_base.wrapping_add(634u64)) by (bit_vector) requires rp_183_1 == code_base.wrapping_add(630u64), rn_183_1 == rp_183_1.wrapping_add(4u64);
    // [184] off=634 (len=3): and    r11,rbp
    lemma_decode_alu_rr64(code, 634, s_184.rip, 0x21u8, AluOp::And, REG_R11, REG_RBP);
    let s_185 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_184, 3usize, AluOp::And, Width::W64, true, REG_R11, Operand::Reg(REG_RBP), spec_reg64(s_184, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_184, s_185, 2);
    let rp_184_2 = s_184.rip; let rn_184_2 = s_185.rip;
    assert(rn_184_2 == code_base.wrapping_add(637u64)) by (bit_vector) requires rp_184_2 == code_base.wrapping_add(634u64), rn_184_2 == rp_184_2.wrapping_add(3u64);
    // [185] off=637 (len=3): add    r12,rax
    lemma_decode_alu_rr64(code, 637, s_185.rip, 0x01u8, AluOp::Add, REG_R12, REG_RAX);
    let s_186 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_185, 3usize, AluOp::Add, Width::W64, true, REG_R12, Operand::Reg(REG_RAX), spec_reg64(s_185, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_185, s_186, 3);
    let rp_185_3 = s_185.rip; let rn_185_3 = s_186.rip;
    assert(rn_185_3 == code_base.wrapping_add(640u64)) by (bit_vector) requires rp_185_3 == code_base.wrapping_add(637u64), rn_185_3 == rp_185_3.wrapping_add(3u64);
    // [186] off=640 (len=3): mov    rcx,rbp
    lemma_decode_mov_rr64(code, 640, s_186.rip, REG_RCX, REG_RBP);
    let s_187 = lemma_step_mov_rr64(code, code_base, exts[(idx + 4) as int], s_186, 3usize, REG_RCX, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_186, s_187, 4);
    let rp_186_4 = s_186.rip; let rn_186_4 = s_187.rip;
    assert(rn_186_4 == code_base.wrapping_add(643u64)) by (bit_vector) requires rp_186_4 == code_base.wrapping_add(640u64), rn_186_4 == rp_186_4.wrapping_add(3u64);
    // [187] off=643 (len=4): shr    rcx,0x2
    lemma_decode_shift_ri64(code, 643, s_187.rip, ShiftOp::Shr, 5u8, REG_RCX, 2u8, false);
    let s_188 = lemma_step_shift_imm64(code, code_base, exts[(idx + 5) as int], s_187, 4usize, ShiftOp::Shr, REG_RCX, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_187, s_188, 5);
    let rp_187_5 = s_187.rip; let rn_187_5 = s_188.rip;
    assert(rn_187_5 == code_base.wrapping_add(647u64)) by (bit_vector) requires rp_187_5 == code_base.wrapping_add(643u64), rn_187_5 == rp_187_5.wrapping_add(4u64);
    // [188] off=647 (len=3): mov    rax,r12
    lemma_decode_mov_rr64(code, 647, s_188.rip, REG_RAX, REG_R12);
    let s_189 = lemma_step_mov_rr64(code, code_base, exts[(idx + 6) as int], s_188, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_188, s_189, 6);
    let rp_188_6 = s_188.rip; let rn_188_6 = s_189.rip;
    assert(rn_188_6 == code_base.wrapping_add(650u64)) by (bit_vector) requires rp_188_6 == code_base.wrapping_add(647u64), rn_188_6 == rp_188_6.wrapping_add(3u64);
    // [189] off=650 (len=4): shr    rax,0x2a
    lemma_decode_shift_ri64(code, 650, s_189.rip, ShiftOp::Shr, 5u8, REG_RAX, 42u8, false);
    let s_190 = lemma_step_shift_imm64(code, code_base, exts[(idx + 7) as int], s_189, 4usize, ShiftOp::Shr, REG_RAX, 42u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_189, s_190, 7);
    let rp_189_7 = s_189.rip; let rn_189_7 = s_190.rip;
    assert(rn_189_7 == code_base.wrapping_add(654u64)) by (bit_vector) requires rp_189_7 == code_base.wrapping_add(650u64), rn_189_7 == rp_189_7.wrapping_add(4u64);
    // [190] off=654 (len=3): and    r12,rcx
    lemma_decode_alu_rr64(code, 654, s_190.rip, 0x21u8, AluOp::And, REG_R12, REG_RCX);
    let s_191 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 8) as int], s_190, 3usize, AluOp::And, Width::W64, true, REG_R12, Operand::Reg(REG_RCX), spec_reg64(s_190, REG_RCX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_190, s_191, 8);
    let rp_190_8 = s_190.rip; let rn_190_8 = s_191.rip;
    assert(rn_190_8 == code_base.wrapping_add(657u64)) by (bit_vector) requires rp_190_8 == code_base.wrapping_add(654u64), rn_190_8 == rp_190_8.wrapping_add(3u64);
    s_191
}

proof fn lemma_p1305_final_red_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 6 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(657u64),
        spec_reg64(s0, REG_RBP) == 0x0fff_ffff_ffffu64,
        spec_reg64(s0, REG_RAX) <= 1u64,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 6) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(677u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        ({
            let c2 = spec_reg64(s0, REG_RAX);
            let a0 = spec_reg64(s0, REG_R10).wrapping_add(c2.wrapping_add(c2 << 2u64));
            spec_reg64(s, REG_R10) == (a0 & 0x0fff_ffff_ffffu64)
                && spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11).wrapping_add(a0 >> 44u64)
        }),
{
    let s_191 = s0;
    // [191] off=657 (len=4): lea    rax,[rax+rax*4]
    assert((REG_RAX & 7u8) != 5u8) by (bit_vector);
    lemma_decode_lea_r64_sib_x4(code, 657, s_191.rip, REG_RAX, REG_RAX, REG_RAX);
    let s_192 = lemma_step_lea64(code, code_base, exts[(idx + 0) as int], s_191, 4usize, REG_RAX, MemAddr { base: Some(REG_RAX), index: Some((REG_RAX, 4u8)), disp: 0i64, rip_rel: false }, spec_reg64(s_191, REG_RAX).wrapping_add(spec_reg64(s_191, REG_RAX).wrapping_mul(4u64)));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_191, s_192, 0);
    let rp_191_0 = s_191.rip; let rn_191_0 = s_192.rip;
    assert(rn_191_0 == code_base.wrapping_add(661u64)) by (bit_vector) requires rp_191_0 == code_base.wrapping_add(657u64), rn_191_0 == rp_191_0.wrapping_add(4u64);
    // [192] off=661 (len=3): add    r10,rax
    lemma_decode_alu_rr64(code, 661, s_192.rip, 0x01u8, AluOp::Add, REG_R10, REG_RAX);
    let s_193 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s_192, 3usize, AluOp::Add, Width::W64, true, REG_R10, Operand::Reg(REG_RAX), spec_reg64(s_192, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_192, s_193, 1);
    let rp_192_1 = s_192.rip; let rn_192_1 = s_193.rip;
    assert(rn_192_1 == code_base.wrapping_add(664u64)) by (bit_vector) requires rp_192_1 == code_base.wrapping_add(661u64), rn_192_1 == rp_192_1.wrapping_add(3u64);
    // [193] off=664 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 664, s_193.rip, REG_RAX, REG_R10);
    let s_194 = lemma_step_mov_rr64(code, code_base, exts[(idx + 2) as int], s_193, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_193, s_194, 2);
    let rp_193_2 = s_193.rip; let rn_193_2 = s_194.rip;
    assert(rn_193_2 == code_base.wrapping_add(667u64)) by (bit_vector) requires rp_193_2 == code_base.wrapping_add(664u64), rn_193_2 == rp_193_2.wrapping_add(3u64);
    // [194] off=667 (len=4): shr    rax,0x2c
    lemma_decode_shift_ri64(code, 667, s_194.rip, ShiftOp::Shr, 5u8, REG_RAX, 44u8, false);
    let s_195 = lemma_step_shift_imm64(code, code_base, exts[(idx + 3) as int], s_194, 4usize, ShiftOp::Shr, REG_RAX, 44u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_194, s_195, 3);
    let rp_194_3 = s_194.rip; let rn_194_3 = s_195.rip;
    assert(rn_194_3 == code_base.wrapping_add(671u64)) by (bit_vector) requires rp_194_3 == code_base.wrapping_add(667u64), rn_194_3 == rp_194_3.wrapping_add(4u64);
    // [195] off=671 (len=3): and    r10,rbp
    lemma_decode_alu_rr64(code, 671, s_195.rip, 0x21u8, AluOp::And, REG_R10, REG_RBP);
    let s_196 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 4) as int], s_195, 3usize, AluOp::And, Width::W64, true, REG_R10, Operand::Reg(REG_RBP), spec_reg64(s_195, REG_RBP), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_195, s_196, 4);
    let rp_195_4 = s_195.rip; let rn_195_4 = s_196.rip;
    assert(rn_195_4 == code_base.wrapping_add(674u64)) by (bit_vector) requires rp_195_4 == code_base.wrapping_add(671u64), rn_195_4 == rp_195_4.wrapping_add(3u64);
    // [196] off=674 (len=3): add    r11,rax
    lemma_decode_alu_rr64(code, 674, s_196.rip, 0x01u8, AluOp::Add, REG_R11, REG_RAX);
    let s_197 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 5) as int], s_196, 3usize, AluOp::Add, Width::W64, true, REG_R11, Operand::Reg(REG_RAX), spec_reg64(s_196, REG_RAX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_196, s_197, 5);
    let rp_196_5 = s_196.rip; let rn_196_5 = s_197.rip;
    assert(rn_196_5 == code_base.wrapping_add(677u64)) by (bit_vector) requires rp_196_5 == code_base.wrapping_add(674u64), rn_196_5 == rp_196_5.wrapping_add(3u64);
    assert(spec_reg64(s_192, REG_RAX) == spec_reg64(s0, REG_RAX).wrapping_add(spec_reg64(s0, REG_RAX) << 2u64)) by {
        let c = spec_reg64(s0, REG_RAX);
        assert(c.wrapping_add(c.wrapping_mul(4u64)) == c.wrapping_add(c << 2u64)) by (bit_vector) requires c <= 1u64;
    };
    s_197
}

proof fn lemma_p1305_store_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    h_ptr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 12 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(677u64),
        (spec_reg64(s0, REG_RSP) as nat) + 24 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 0x10u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x10u64) as u64) == h_ptr,
        (h_ptr as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, h_ptr, 40),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(725u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(s, REG_RCX) == h_ptr,
        spec_reg64(s, REG_RBX) == 0x03ff_ffffu64,
        spec_reg64(s, REG_R11) == spec_reg64(s0, REG_R11),
        spec_reg64(s, REG_R12) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s.mem, h_ptr) == (spec_reg64(s0, REG_R10) & 0x03ff_ffffu64),
        spec_read_u64_mem(s.mem, (h_ptr + 8u64) as u64) == ((spec_reg64(s0, REG_R10) >> 26u64) | ((spec_reg64(s0, REG_R11) & 0xffu64) << 18u64)),
        forall|addr: u64|
            !((h_ptr as nat) <= (addr as nat) && (addr as nat) < (h_ptr as nat) + 16)
                ==> s.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_197 = s0;
    // [197] off=677 (len=5): mov    rcx,QWORD PTR [rsp+0x10]
    lemma_decode_mov_rm64_rsp_disp(code, 677, s_197.rip, REG_RCX, 16i8, true);
    let s_198 = lemma_step_mov_rm64(code, code_base, exts[(idx + 0) as int], s_197, 5usize, REG_RCX, MemAddr { base: Some(REG_RSP), index: None, disp: 16i64, rip_rel: false }, (spec_reg64(s_197, REG_RSP) + 16u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_197, s_198, 0);
    let rp_197_0 = s_197.rip; let rn_197_0 = s_198.rip;
    assert(rn_197_0 == code_base.wrapping_add(682u64)) by (bit_vector) requires rp_197_0 == code_base.wrapping_add(677u64), rn_197_0 == rp_197_0.wrapping_add(5u64);
    // [198] off=682 (len=7): mov    rbx,0x3ffffff
    assert((0x3ffffffu32 & 0xffu32) as u8 == 0xffu8 && ((0x3ffffffu32 >> 8u32) & 0xffu32) as u8 == 0xffu8 && ((0x3ffffffu32 >> 16u32) & 0xffu32) as u8 == 0xffu8 && ((0x3ffffffu32 >> 24u32) & 0xffu32) as u8 == 0x3u8) by (bit_vector);
    lemma_decode_mov_r64_imm32_c7(code, 682, s_198.rip, REG_RBX, 0x3ffffffu32);
    let s_199 = lemma_step_mov_ri(code, code_base, exts[(idx + 1) as int], s_198, 7usize, Width::W64, true, REG_RBX, 0x3ffffffu64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_198, s_199, 1);
    let rp_198_1 = s_198.rip; let rn_198_1 = s_199.rip;
    assert(rn_198_1 == code_base.wrapping_add(689u64)) by (bit_vector) requires rp_198_1 == code_base.wrapping_add(682u64), rn_198_1 == rp_198_1.wrapping_add(7u64);
    // [199] off=689 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 689, s_199.rip, REG_RAX, REG_R10);
    let s_200 = lemma_step_mov_rr64(code, code_base, exts[(idx + 2) as int], s_199, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_199, s_200, 2);
    let rp_199_2 = s_199.rip; let rn_199_2 = s_200.rip;
    assert(rn_199_2 == code_base.wrapping_add(692u64)) by (bit_vector) requires rp_199_2 == code_base.wrapping_add(689u64), rn_199_2 == rp_199_2.wrapping_add(3u64);
    // [200] off=692 (len=3): and    rax,rbx
    lemma_decode_alu_rr64(code, 692, s_200.rip, 0x21u8, AluOp::And, REG_RAX, REG_RBX);
    let s_201 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_200, 3usize, AluOp::And, Width::W64, true, REG_RAX, Operand::Reg(REG_RBX), spec_reg64(s_200, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_200, s_201, 3);
    let rp_200_3 = s_200.rip; let rn_200_3 = s_201.rip;
    assert(rn_200_3 == code_base.wrapping_add(695u64)) by (bit_vector) requires rp_200_3 == code_base.wrapping_add(692u64), rn_200_3 == rp_200_3.wrapping_add(3u64);
    // [201] off=695 (len=3): mov    QWORD PTR [rcx],rax
    lemma_mem_range_writable_subrange(s_201, h_ptr, 40, (h_ptr + 0u64) as u64, 8);
    lemma_decode_mov_mr64_base_disp(code, 695, s_201.rip, REG_RCX, 0i8, REG_RAX, false);
    let s_202 = lemma_step_mov_mr64(code, code_base, exts[(idx + 4) as int], s_201, 3usize, MemAddr { base: Some(REG_RCX), index: None, disp: 0i64, rip_rel: false }, (spec_reg64(s_201, REG_RCX) + 0u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_201, s_202, 4);
    let rp_201_4 = s_201.rip; let rn_201_4 = s_202.rip;
    assert(rn_201_4 == code_base.wrapping_add(698u64)) by (bit_vector) requires rp_201_4 == code_base.wrapping_add(695u64), rn_201_4 == rp_201_4.wrapping_add(3u64);
    // [202] off=698 (len=3): mov    rax,r10
    lemma_decode_mov_rr64(code, 698, s_202.rip, REG_RAX, REG_R10);
    let s_203 = lemma_step_mov_rr64(code, code_base, exts[(idx + 5) as int], s_202, 3usize, REG_RAX, REG_R10);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_202, s_203, 5);
    let rp_202_5 = s_202.rip; let rn_202_5 = s_203.rip;
    assert(rn_202_5 == code_base.wrapping_add(701u64)) by (bit_vector) requires rp_202_5 == code_base.wrapping_add(698u64), rn_202_5 == rp_202_5.wrapping_add(3u64);
    // [203] off=701 (len=4): shr    rax,0x1a
    lemma_decode_shift_ri64(code, 701, s_203.rip, ShiftOp::Shr, 5u8, REG_RAX, 26u8, false);
    let s_204 = lemma_step_shift_imm64(code, code_base, exts[(idx + 6) as int], s_203, 4usize, ShiftOp::Shr, REG_RAX, 26u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_203, s_204, 6);
    let rp_203_6 = s_203.rip; let rn_203_6 = s_204.rip;
    assert(rn_203_6 == code_base.wrapping_add(705u64)) by (bit_vector) requires rp_203_6 == code_base.wrapping_add(701u64), rn_203_6 == rp_203_6.wrapping_add(4u64);
    // [204] off=705 (len=3): mov    rdx,r11
    lemma_decode_mov_rr64(code, 705, s_204.rip, REG_RDX, REG_R11);
    let s_205 = lemma_step_mov_rr64(code, code_base, exts[(idx + 7) as int], s_204, 3usize, REG_RDX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_204, s_205, 7);
    let rp_204_7 = s_204.rip; let rn_204_7 = s_205.rip;
    assert(rn_204_7 == code_base.wrapping_add(708u64)) by (bit_vector) requires rp_204_7 == code_base.wrapping_add(705u64), rn_204_7 == rp_204_7.wrapping_add(3u64);
    // [205] off=708 (len=6): and    edx,0xff
    assert((0xffu32 & 0xffu32) as u8 == 0xffu8 && ((0xffu32 >> 8u32) & 0xffu32) as u8 == 0x0u8 && ((0xffu32 >> 16u32) & 0xffu32) as u8 == 0x0u8 && ((0xffu32 >> 24u32) & 0xffu32) as u8 == 0x0u8) by (bit_vector);
    assert((0xffu64 & 0xffff_ffffu64) == 0xffu64) by (bit_vector);
    lemma_decode_and_r32_imm32_norex(code, 708, s_205.rip, REG_RDX, 0xffu32);
    let s_206 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 8) as int], s_205, 6usize, AluOp::And, Width::W32, true, REG_RDX, Operand::Imm(0xffu32 as u64), 0xffu64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_205, s_206, 8);
    let rp_205_8 = s_205.rip; let rn_205_8 = s_206.rip;
    assert(rn_205_8 == code_base.wrapping_add(714u64)) by (bit_vector) requires rp_205_8 == code_base.wrapping_add(708u64), rn_205_8 == rp_205_8.wrapping_add(6u64);
    // [206] off=714 (len=4): shl    rdx,0x12
    lemma_decode_shift_ri64(code, 714, s_206.rip, ShiftOp::Shl, 4u8, REG_RDX, 18u8, false);
    let s_207 = lemma_step_shift_imm64(code, code_base, exts[(idx + 9) as int], s_206, 4usize, ShiftOp::Shl, REG_RDX, 18u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_206, s_207, 9);
    let rp_206_9 = s_206.rip; let rn_206_9 = s_207.rip;
    assert(rn_206_9 == code_base.wrapping_add(718u64)) by (bit_vector) requires rp_206_9 == code_base.wrapping_add(714u64), rn_206_9 == rp_206_9.wrapping_add(4u64);
    // [207] off=718 (len=3): or     rax,rdx
    lemma_decode_alu_rr64(code, 718, s_207.rip, 0x09u8, AluOp::Or, REG_RAX, REG_RDX);
    let s_208 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 10) as int], s_207, 3usize, AluOp::Or, Width::W64, true, REG_RAX, Operand::Reg(REG_RDX), spec_reg64(s_207, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_207, s_208, 10);
    let rp_207_10 = s_207.rip; let rn_207_10 = s_208.rip;
    assert(rn_207_10 == code_base.wrapping_add(721u64)) by (bit_vector) requires rp_207_10 == code_base.wrapping_add(718u64), rn_207_10 == rp_207_10.wrapping_add(3u64);
    // [208] off=721 (len=4): mov    QWORD PTR [rcx+0x8],rax
    lemma_mem_range_writable_subrange(s_208, h_ptr, 40, (h_ptr + 8u64) as u64, 8);
    lemma_decode_mov_mr64_base_disp(code, 721, s_208.rip, REG_RCX, 8i8, REG_RAX, true);
    let s_209 = lemma_step_mov_mr64(code, code_base, exts[(idx + 11) as int], s_208, 4usize, MemAddr { base: Some(REG_RCX), index: None, disp: 8i64, rip_rel: false }, (spec_reg64(s_208, REG_RCX) + 8u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_208, s_209, 11);
    let rp_208_11 = s_208.rip; let rn_208_11 = s_209.rip;
    assert(rn_208_11 == code_base.wrapping_add(725u64)) by (bit_vector) requires rp_208_11 == code_base.wrapping_add(721u64), rn_208_11 == rp_208_11.wrapping_add(4u64);
    assert(spec_reg64(s_206, REG_RDX) == (spec_reg64(s0, REG_R11) & 0xffu64)) by {
        let r11 = spec_reg64(s0, REG_R11);
        let va = spec_read_reg_concrete(s_205.regs, REG_RDX, Width::W32, true);
        assert(spec_reg64(s_205, REG_RDX) == r11);
        lemma_read_reg32_eq_lo32(s_205.regs, REG_RDX);
        assert(va == (r11 & 0xffff_ffffu64));
        lemma_and_w32_imm(va, 0xffu64, s_205.flags.cf, s_205.flags.df);
        assert((((r11 & 0xffff_ffffu64) & 0xffff_ffffu64) & 0xffu64) == (r11 & 0xffu64)) by (bit_vector);
    };
    assert(spec_reg64(s_209, REG_R11) == spec_reg64(s0, REG_R11)) by {
        assert(spec_reg64(s_198, REG_R11) == spec_reg64(s0, REG_R11));
        assert(spec_reg64(s_199, REG_R11) == spec_reg64(s_198, REG_R11));
        assert(spec_reg64(s_200, REG_R11) == spec_reg64(s_199, REG_R11));
        assert(spec_reg64(s_201, REG_R11) == spec_reg64(s_200, REG_R11));
        assert(spec_reg64(s_203, REG_R11) == spec_reg64(s_201, REG_R11));
        assert(spec_reg64(s_204, REG_R11) == spec_reg64(s_203, REG_R11));
        assert(spec_reg64(s_205, REG_R11) == spec_reg64(s_204, REG_R11));
        assert(spec_reg64(s_206, REG_R11) == spec_reg64(s_205, REG_R11));
        assert(spec_reg64(s_207, REG_R11) == spec_reg64(s_206, REG_R11));
        assert(spec_reg64(s_208, REG_R11) == spec_reg64(s_207, REG_R11));
    };
    assert(spec_reg64(s_209, REG_R12) == spec_reg64(s0, REG_R12)) by {
        assert(spec_reg64(s_198, REG_R12) == spec_reg64(s0, REG_R12));
        assert(spec_reg64(s_199, REG_R12) == spec_reg64(s_198, REG_R12));
        assert(spec_reg64(s_200, REG_R12) == spec_reg64(s_199, REG_R12));
        assert(spec_reg64(s_201, REG_R12) == spec_reg64(s_200, REG_R12));
        assert(spec_reg64(s_203, REG_R12) == spec_reg64(s_201, REG_R12));
        assert(spec_reg64(s_204, REG_R12) == spec_reg64(s_203, REG_R12));
        assert(spec_reg64(s_205, REG_R12) == spec_reg64(s_204, REG_R12));
        assert(spec_reg64(s_206, REG_R12) == spec_reg64(s_205, REG_R12));
        assert(spec_reg64(s_207, REG_R12) == spec_reg64(s_206, REG_R12));
        assert(spec_reg64(s_208, REG_R12) == spec_reg64(s_207, REG_R12));
    };
    assert(spec_reg64(s_209, REG_RCX) == h_ptr) by {
        assert(spec_reg64(s_198, REG_RCX) == h_ptr);
        assert(spec_reg64(s_199, REG_RCX) == h_ptr);
        assert(spec_reg64(s_200, REG_RCX) == h_ptr);
        assert(spec_reg64(s_201, REG_RCX) == h_ptr);
        assert(spec_reg64(s_203, REG_RCX) == h_ptr);
        assert(spec_reg64(s_204, REG_RCX) == h_ptr);
        assert(spec_reg64(s_205, REG_RCX) == h_ptr);
        assert(spec_reg64(s_206, REG_RCX) == h_ptr);
        assert(spec_reg64(s_207, REG_RCX) == h_ptr);
        assert(spec_reg64(s_208, REG_RCX) == h_ptr);
    };
    assert(spec_reg64(s_209, REG_RSP) == spec_reg64(s0, REG_RSP)) by {
        assert(spec_reg64(s_198, REG_RSP) == spec_reg64(s0, REG_RSP));
        assert(spec_reg64(s_199, REG_RSP) == spec_reg64(s_198, REG_RSP));
        assert(spec_reg64(s_200, REG_RSP) == spec_reg64(s_199, REG_RSP));
        assert(spec_reg64(s_201, REG_RSP) == spec_reg64(s_200, REG_RSP));
        assert(spec_reg64(s_203, REG_RSP) == spec_reg64(s_201, REG_RSP));
        assert(spec_reg64(s_204, REG_RSP) == spec_reg64(s_203, REG_RSP));
        assert(spec_reg64(s_205, REG_RSP) == spec_reg64(s_204, REG_RSP));
        assert(spec_reg64(s_206, REG_RSP) == spec_reg64(s_205, REG_RSP));
        assert(spec_reg64(s_207, REG_RSP) == spec_reg64(s_206, REG_RSP));
        assert(spec_reg64(s_208, REG_RSP) == spec_reg64(s_207, REG_RSP));
    };
    assert(spec_reg64(s_209, REG_RBX) == 0x03ff_ffffu64) by {
        assert(spec_reg64(s_199, REG_RBX) == 0x03ff_ffffu64);
        assert(spec_reg64(s_200, REG_RBX) == spec_reg64(s_199, REG_RBX));
        assert(spec_reg64(s_201, REG_RBX) == spec_reg64(s_200, REG_RBX));
        assert(spec_reg64(s_203, REG_RBX) == spec_reg64(s_201, REG_RBX));
        assert(spec_reg64(s_204, REG_RBX) == spec_reg64(s_203, REG_RBX));
        assert(spec_reg64(s_205, REG_RBX) == spec_reg64(s_204, REG_RBX));
        assert(spec_reg64(s_206, REG_RBX) == spec_reg64(s_205, REG_RBX));
        assert(spec_reg64(s_207, REG_RBX) == spec_reg64(s_206, REG_RBX));
        assert(spec_reg64(s_208, REG_RBX) == spec_reg64(s_207, REG_RBX));
    };
    lemma_mem_eq_outside_write_u64(s_201.mem, h_ptr, spec_reg64(s_201, REG_RAX), h_ptr, 16);
    lemma_mem_eq_outside_write_u64(s_208.mem, (h_ptr + 8u64) as u64, spec_reg64(s_208, REG_RAX), h_ptr, 16);
    lemma_mem_eq_outside_trans(s_201.mem, s_202.mem, s_209.mem, h_ptr, 16);
    lemma_read_write_mem64_same(s_201.mem, h_ptr, spec_reg64(s_201, REG_RAX));
    lemma_read_write_mem64_same(s_208.mem, (h_ptr + 8u64) as u64, spec_reg64(s_208, REG_RAX));
    lemma_read_write_mem64_disjoint(s_208.mem, (h_ptr + 8u64) as u64, h_ptr, spec_reg64(s_208, REG_RAX));
    s_209
}

proof fn lemma_p1305_store_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    h_ptr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 14 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(725u64),
        spec_reg64(s0, REG_RCX) == h_ptr,
        spec_reg64(s0, REG_RBX) == 0x03ff_ffffu64,
        (h_ptr as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, h_ptr, 40),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 14) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(777u64),
        spec_reg64(s, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_read_u64_mem(s.mem, (h_ptr + 16u64) as u64) == ((spec_reg64(s0, REG_R11) >> 8u64) & 0x03ff_ffffu64),
        spec_read_u64_mem(s.mem, (h_ptr + 24u64) as u64) == ((spec_reg64(s0, REG_R11) >> 34u64).wrapping_add((spec_reg64(s0, REG_R12) & 0xffffu64) << 10u64)),
        spec_read_u64_mem(s.mem, (h_ptr + 32u64) as u64) == (spec_reg64(s0, REG_R12) >> 16u64),
        forall|addr: u64|
            !(((h_ptr + 16u64) as nat) <= (addr as nat) && (addr as nat) < (h_ptr as nat) + 40)
                ==> s.mem[addr] == s0.mem[addr],
{
    let s_209 = s0;
    // [209] off=725 (len=3): mov    rax,r11
    lemma_decode_mov_rr64(code, 725, s_209.rip, REG_RAX, REG_R11);
    let s_210 = lemma_step_mov_rr64(code, code_base, exts[(idx + 0) as int], s_209, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_209, s_210, 0);
    let rp_209_0 = s_209.rip; let rn_209_0 = s_210.rip;
    assert(rn_209_0 == code_base.wrapping_add(728u64)) by (bit_vector) requires rp_209_0 == code_base.wrapping_add(725u64), rn_209_0 == rp_209_0.wrapping_add(3u64);
    // [210] off=728 (len=4): shr    rax,0x8
    lemma_decode_shift_ri64(code, 728, s_210.rip, ShiftOp::Shr, 5u8, REG_RAX, 8u8, false);
    let s_211 = lemma_step_shift_imm64(code, code_base, exts[(idx + 1) as int], s_210, 4usize, ShiftOp::Shr, REG_RAX, 8u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_210, s_211, 1);
    let rp_210_1 = s_210.rip; let rn_210_1 = s_211.rip;
    assert(rn_210_1 == code_base.wrapping_add(732u64)) by (bit_vector) requires rp_210_1 == code_base.wrapping_add(728u64), rn_210_1 == rp_210_1.wrapping_add(4u64);
    // [211] off=732 (len=3): and    rax,rbx
    lemma_decode_alu_rr64(code, 732, s_211.rip, 0x21u8, AluOp::And, REG_RAX, REG_RBX);
    let s_212 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 2) as int], s_211, 3usize, AluOp::And, Width::W64, true, REG_RAX, Operand::Reg(REG_RBX), spec_reg64(s_211, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_211, s_212, 2);
    let rp_211_2 = s_211.rip; let rn_211_2 = s_212.rip;
    assert(rn_211_2 == code_base.wrapping_add(735u64)) by (bit_vector) requires rp_211_2 == code_base.wrapping_add(732u64), rn_211_2 == rp_211_2.wrapping_add(3u64);
    // [212] off=735 (len=4): mov    QWORD PTR [rcx+0x10],rax
    lemma_mem_range_writable_subrange(s_212, h_ptr, 40, (h_ptr + 16u64) as u64, 8);
    lemma_decode_mov_mr64_base_disp(code, 735, s_212.rip, REG_RCX, 16i8, REG_RAX, true);
    let s_213 = lemma_step_mov_mr64(code, code_base, exts[(idx + 3) as int], s_212, 4usize, MemAddr { base: Some(REG_RCX), index: None, disp: 16i64, rip_rel: false }, (spec_reg64(s_212, REG_RCX) + 16u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_212, s_213, 3);
    let rp_212_3 = s_212.rip; let rn_212_3 = s_213.rip;
    assert(rn_212_3 == code_base.wrapping_add(739u64)) by (bit_vector) requires rp_212_3 == code_base.wrapping_add(735u64), rn_212_3 == rp_212_3.wrapping_add(4u64);
    // [213] off=739 (len=3): mov    rax,r11
    lemma_decode_mov_rr64(code, 739, s_213.rip, REG_RAX, REG_R11);
    let s_214 = lemma_step_mov_rr64(code, code_base, exts[(idx + 4) as int], s_213, 3usize, REG_RAX, REG_R11);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_213, s_214, 4);
    let rp_213_4 = s_213.rip; let rn_213_4 = s_214.rip;
    assert(rn_213_4 == code_base.wrapping_add(742u64)) by (bit_vector) requires rp_213_4 == code_base.wrapping_add(739u64), rn_213_4 == rp_213_4.wrapping_add(3u64);
    // [214] off=742 (len=4): shr    rax,0x22
    lemma_decode_shift_ri64(code, 742, s_214.rip, ShiftOp::Shr, 5u8, REG_RAX, 34u8, false);
    let s_215 = lemma_step_shift_imm64(code, code_base, exts[(idx + 5) as int], s_214, 4usize, ShiftOp::Shr, REG_RAX, 34u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_214, s_215, 5);
    let rp_214_5 = s_214.rip; let rn_214_5 = s_215.rip;
    assert(rn_214_5 == code_base.wrapping_add(746u64)) by (bit_vector) requires rp_214_5 == code_base.wrapping_add(742u64), rn_214_5 == rp_214_5.wrapping_add(4u64);
    // [215] off=746 (len=3): mov    rdx,r12
    lemma_decode_mov_rr64(code, 746, s_215.rip, REG_RDX, REG_R12);
    let s_216 = lemma_step_mov_rr64(code, code_base, exts[(idx + 6) as int], s_215, 3usize, REG_RDX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_215, s_216, 6);
    let rp_215_6 = s_215.rip; let rn_215_6 = s_216.rip;
    assert(rn_215_6 == code_base.wrapping_add(749u64)) by (bit_vector) requires rp_215_6 == code_base.wrapping_add(746u64), rn_215_6 == rp_215_6.wrapping_add(3u64);
    // [216] off=749 (len=6): and    edx,0xffff
    assert((0xffffu32 & 0xffu32) as u8 == 0xffu8 && ((0xffffu32 >> 8u32) & 0xffu32) as u8 == 0xffu8 && ((0xffffu32 >> 16u32) & 0xffu32) as u8 == 0x0u8 && ((0xffffu32 >> 24u32) & 0xffu32) as u8 == 0x0u8) by (bit_vector);
    assert((0xffffu64 & 0xffff_ffffu64) == 0xffffu64) by (bit_vector);
    lemma_decode_and_r32_imm32_norex(code, 749, s_216.rip, REG_RDX, 0xffffu32);
    let s_217 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 7) as int], s_216, 6usize, AluOp::And, Width::W32, true, REG_RDX, Operand::Imm(0xffffu32 as u64), 0xffffu64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_216, s_217, 7);
    let rp_216_7 = s_216.rip; let rn_216_7 = s_217.rip;
    assert(rn_216_7 == code_base.wrapping_add(755u64)) by (bit_vector) requires rp_216_7 == code_base.wrapping_add(749u64), rn_216_7 == rp_216_7.wrapping_add(6u64);
    // [217] off=755 (len=4): shl    rdx,0xa
    lemma_decode_shift_ri64(code, 755, s_217.rip, ShiftOp::Shl, 4u8, REG_RDX, 10u8, false);
    let s_218 = lemma_step_shift_imm64(code, code_base, exts[(idx + 8) as int], s_217, 4usize, ShiftOp::Shl, REG_RDX, 10u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_217, s_218, 8);
    let rp_217_8 = s_217.rip; let rn_217_8 = s_218.rip;
    assert(rn_217_8 == code_base.wrapping_add(759u64)) by (bit_vector) requires rp_217_8 == code_base.wrapping_add(755u64), rn_217_8 == rp_217_8.wrapping_add(4u64);
    // [218] off=759 (len=3): add    rax,rdx
    lemma_decode_alu_rr64(code, 759, s_218.rip, 0x01u8, AluOp::Add, REG_RAX, REG_RDX);
    let s_219 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 9) as int], s_218, 3usize, AluOp::Add, Width::W64, true, REG_RAX, Operand::Reg(REG_RDX), spec_reg64(s_218, REG_RDX), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_218, s_219, 9);
    let rp_218_9 = s_218.rip; let rn_218_9 = s_219.rip;
    assert(rn_218_9 == code_base.wrapping_add(762u64)) by (bit_vector) requires rp_218_9 == code_base.wrapping_add(759u64), rn_218_9 == rp_218_9.wrapping_add(3u64);
    // [219] off=762 (len=4): mov    QWORD PTR [rcx+0x18],rax
    lemma_mem_range_writable_subrange(s_219, h_ptr, 40, (h_ptr + 24u64) as u64, 8);
    lemma_decode_mov_mr64_base_disp(code, 762, s_219.rip, REG_RCX, 24i8, REG_RAX, true);
    let s_220 = lemma_step_mov_mr64(code, code_base, exts[(idx + 10) as int], s_219, 4usize, MemAddr { base: Some(REG_RCX), index: None, disp: 24i64, rip_rel: false }, (spec_reg64(s_219, REG_RCX) + 24u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_219, s_220, 10);
    let rp_219_10 = s_219.rip; let rn_219_10 = s_220.rip;
    assert(rn_219_10 == code_base.wrapping_add(766u64)) by (bit_vector) requires rp_219_10 == code_base.wrapping_add(762u64), rn_219_10 == rp_219_10.wrapping_add(4u64);
    // [220] off=766 (len=3): mov    rax,r12
    lemma_decode_mov_rr64(code, 766, s_220.rip, REG_RAX, REG_R12);
    let s_221 = lemma_step_mov_rr64(code, code_base, exts[(idx + 11) as int], s_220, 3usize, REG_RAX, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_220, s_221, 11);
    let rp_220_11 = s_220.rip; let rn_220_11 = s_221.rip;
    assert(rn_220_11 == code_base.wrapping_add(769u64)) by (bit_vector) requires rp_220_11 == code_base.wrapping_add(766u64), rn_220_11 == rp_220_11.wrapping_add(3u64);
    // [221] off=769 (len=4): shr    rax,0x10
    lemma_decode_shift_ri64(code, 769, s_221.rip, ShiftOp::Shr, 5u8, REG_RAX, 16u8, false);
    let s_222 = lemma_step_shift_imm64(code, code_base, exts[(idx + 12) as int], s_221, 4usize, ShiftOp::Shr, REG_RAX, 16u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_221, s_222, 12);
    let rp_221_12 = s_221.rip; let rn_221_12 = s_222.rip;
    assert(rn_221_12 == code_base.wrapping_add(773u64)) by (bit_vector) requires rp_221_12 == code_base.wrapping_add(769u64), rn_221_12 == rp_221_12.wrapping_add(4u64);
    // [222] off=773 (len=4): mov    QWORD PTR [rcx+0x20],rax
    lemma_mem_range_writable_subrange(s_222, h_ptr, 40, (h_ptr + 32u64) as u64, 8);
    lemma_decode_mov_mr64_base_disp(code, 773, s_222.rip, REG_RCX, 32i8, REG_RAX, true);
    let s_223 = lemma_step_mov_mr64(code, code_base, exts[(idx + 13) as int], s_222, 4usize, MemAddr { base: Some(REG_RCX), index: None, disp: 32i64, rip_rel: false }, (spec_reg64(s_222, REG_RCX) + 32u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_222, s_223, 13);
    let rp_222_13 = s_222.rip; let rn_222_13 = s_223.rip;
    assert(rn_222_13 == code_base.wrapping_add(777u64)) by (bit_vector) requires rp_222_13 == code_base.wrapping_add(773u64), rn_222_13 == rp_222_13.wrapping_add(4u64);
    assert(spec_reg64(s_217, REG_RDX) == (spec_reg64(s0, REG_R12) & 0xffffu64)) by {
        let r12 = spec_reg64(s0, REG_R12);
        let va = spec_read_reg_concrete(s_216.regs, REG_RDX, Width::W32, true);
        assert(spec_reg64(s_216, REG_RDX) == r12);
        lemma_read_reg32_eq_lo32(s_216.regs, REG_RDX);
        assert(va == (r12 & 0xffff_ffffu64));
        lemma_and_w32_imm(va, 0xffffu64, s_216.flags.cf, s_216.flags.df);
        assert((((r12 & 0xffff_ffffu64) & 0xffff_ffffu64) & 0xffffu64) == (r12 & 0xffffu64)) by (bit_vector);
    };
    assert(spec_reg64(s_223, REG_RSP) == spec_reg64(s0, REG_RSP)) by {
        assert(spec_reg64(s_210, REG_RSP) == spec_reg64(s0, REG_RSP));
        assert(spec_reg64(s_211, REG_RSP) == spec_reg64(s_210, REG_RSP));
        assert(spec_reg64(s_212, REG_RSP) == spec_reg64(s_211, REG_RSP));
        assert(spec_reg64(s_214, REG_RSP) == spec_reg64(s_212, REG_RSP));
        assert(spec_reg64(s_215, REG_RSP) == spec_reg64(s_214, REG_RSP));
        assert(spec_reg64(s_216, REG_RSP) == spec_reg64(s_215, REG_RSP));
        assert(spec_reg64(s_217, REG_RSP) == spec_reg64(s_216, REG_RSP));
        assert(spec_reg64(s_218, REG_RSP) == spec_reg64(s_217, REG_RSP));
        assert(spec_reg64(s_219, REG_RSP) == spec_reg64(s_218, REG_RSP));
        assert(spec_reg64(s_221, REG_RSP) == spec_reg64(s_219, REG_RSP));
        assert(spec_reg64(s_222, REG_RSP) == spec_reg64(s_221, REG_RSP));
    };
    lemma_mem_eq_outside_write_u64(s_212.mem, (h_ptr + 16u64) as u64, spec_reg64(s_212, REG_RAX), (h_ptr + 16u64) as u64, 24);
    lemma_mem_eq_outside_write_u64(s_219.mem, (h_ptr + 24u64) as u64, spec_reg64(s_219, REG_RAX), (h_ptr + 16u64) as u64, 24);
    lemma_mem_eq_outside_write_u64(s_222.mem, (h_ptr + 32u64) as u64, spec_reg64(s_222, REG_RAX), (h_ptr + 16u64) as u64, 24);
    lemma_mem_eq_outside_trans(s_212.mem, s_213.mem, s_220.mem, (h_ptr + 16u64) as u64, 24);
    lemma_mem_eq_outside_trans(s_212.mem, s_220.mem, s_223.mem, (h_ptr + 16u64) as u64, 24);
    lemma_read_write_mem64_same(s_212.mem, (h_ptr + 16u64) as u64, spec_reg64(s_212, REG_RAX));
    lemma_read_write_mem64_same(s_219.mem, (h_ptr + 24u64) as u64, spec_reg64(s_219, REG_RAX));
    lemma_read_write_mem64_same(s_222.mem, (h_ptr + 32u64) as u64, spec_reg64(s_222, REG_RAX));
    lemma_read_write_mem64_disjoint(s_219.mem, (h_ptr + 24u64) as u64, (h_ptr + 16u64) as u64, spec_reg64(s_219, REG_RAX));
    lemma_read_write_mem64_disjoint(s_222.mem, (h_ptr + 32u64) as u64, (h_ptr + 16u64) as u64, spec_reg64(s_222, REG_RAX));
    lemma_read_write_mem64_disjoint(s_222.mem, (h_ptr + 32u64) as u64, (h_ptr + 24u64) as u64, spec_reg64(s_222, REG_RAX));
    s_223
}

proof fn lemma_p1305_epilogue_a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    rsp0: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 4 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(777u64),
        rsp0 >= 120u64,
        spec_reg64(s0, REG_RSP) == (rsp0 - 120u64) as u64,
        (spec_reg64(s0, REG_RSP) as nat) + 128 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 16),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(793u64),
        spec_reg64(s, REG_RSP) == (rsp0 - 64u64) as u64,
        forall|k: int| 0 <= k < 16 ==> #[trigger] s.mem[((spec_reg64(s0, REG_RSP) + 0x20u64) + k) as u64] == 0u8,
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) + 0x20u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) + 0x30u64) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    let s_223 = s0;
    // [223] off=777 (len=2): xor    eax,eax
    lemma_decode_xor_rr32(code, 777, s_223.rip, REG_RAX, REG_RAX);
    let s_224 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 0) as int], s_223, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_223.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_223, s_224, 0);
    let rp_223_0 = s_223.rip; let rn_223_0 = s_224.rip;
    assert(rn_223_0 == code_base.wrapping_add(779u64)) by (bit_vector) requires rp_223_0 == code_base.wrapping_add(777u64), rn_223_0 == rp_223_0.wrapping_add(2u64);
    // [224] off=779 (len=5): mov    QWORD PTR [rsp+0x20],rax
    lemma_mem_range_writable_subrange(s_224, (sb + 0x20u64) as u64, 16, (spec_reg64(s_224, REG_RSP) + 32u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 779, s_224.rip, 32i8, REG_RAX, true);
    let s_225 = lemma_step_mov_mr64(code, code_base, exts[(idx + 1) as int], s_224, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 32i64, rip_rel: false }, (spec_reg64(s_224, REG_RSP) + 32u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_224, s_225, 1);
    let rp_224_1 = s_224.rip; let rn_224_1 = s_225.rip;
    assert(rn_224_1 == code_base.wrapping_add(784u64)) by (bit_vector) requires rp_224_1 == code_base.wrapping_add(779u64), rn_224_1 == rp_224_1.wrapping_add(5u64);
    lemma_mem_eq_outside_write_u64(s_224.mem, (spec_reg64(s_224, REG_RSP) + 32u64) as u64, spec_reg64(s_224, REG_RAX), (sb + 0x20u64) as u64, 16);
    lemma_mem_eq_outside_trans(s0.mem, s_224.mem, s_225.mem, (sb + 0x20u64) as u64, 16);
    // [225] off=784 (len=5): mov    QWORD PTR [rsp+0x28],rax
    lemma_mem_range_writable_subrange(s_225, (sb + 0x20u64) as u64, 16, (spec_reg64(s_225, REG_RSP) + 40u64) as u64, 8);
    lemma_decode_mov_mr64_rsp_disp(code, 784, s_225.rip, 40i8, REG_RAX, true);
    let s_226 = lemma_step_mov_mr64(code, code_base, exts[(idx + 2) as int], s_225, 5usize, MemAddr { base: Some(REG_RSP), index: None, disp: 40i64, rip_rel: false }, (spec_reg64(s_225, REG_RSP) + 40u64) as u64, REG_RAX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_225, s_226, 2);
    let rp_225_2 = s_225.rip; let rn_225_2 = s_226.rip;
    assert(rn_225_2 == code_base.wrapping_add(789u64)) by (bit_vector) requires rp_225_2 == code_base.wrapping_add(784u64), rn_225_2 == rp_225_2.wrapping_add(5u64);
    lemma_mem_eq_outside_write_u64(s_225.mem, (spec_reg64(s_225, REG_RSP) + 40u64) as u64, spec_reg64(s_225, REG_RAX), (sb + 0x20u64) as u64, 16);
    lemma_mem_eq_outside_trans(s0.mem, s_225.mem, s_226.mem, (sb + 0x20u64) as u64, 16);
    // [226] off=789 (len=4): add    rsp,0x38
    lemma_decode_addsub_r64_imm8(code, 789, s_226.rip, 0u8, AluOp::Add, REG_RSP, 0x38u8);
    let s_227 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 3) as int], s_226, 4usize, AluOp::Add, Width::W64, true, REG_RSP, Operand::Imm(0x38u64), 0x38u64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_226, s_227, 3);
    let rp_226_3 = s_226.rip; let rn_226_3 = s_227.rip;
    assert(rn_226_3 == code_base.wrapping_add(793u64)) by (bit_vector) requires rp_226_3 == code_base.wrapping_add(789u64), rn_226_3 == rp_226_3.wrapping_add(4u64);
    lemma_write_u64_zero_bytes(s_224.mem, (sb + 0x20u64) as u64);
    lemma_write_u64_zero_bytes(s_225.mem, (sb + 0x28u64) as u64);
    assert(forall|k: int| 0 <= k < 16 ==> #[trigger] s_227.mem[((sb + 0x20u64) + k) as u64] == 0u8) by {
        assert forall|k: int| 0 <= k < 16 implies #[trigger] s_227.mem[((sb + 0x20u64) + k) as u64] == 0u8 by {
            if k < 8 {
                assert(s_226.mem[((sb + 0x20u64) + k) as u64] == s_225.mem[((sb + 0x20u64) + k) as u64]);
            } else {
                assert(((sb + 0x20u64) + k) as u64 == ((sb + 0x28u64) + (k - 8)) as u64);
            }
        };
    };
    s_227
}

proof fn lemma_p1305_epilogue_b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    s_entry: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 4 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(793u64),
        spec_reg64(s_entry, REG_RSP) >= 64u64,
        (spec_reg64(s_entry, REG_RSP) as nat) + 8 <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_RSP) == (spec_reg64(s_entry, REG_RSP) - 64u64) as u64,
        spec_mem_range_readable(s0, (spec_reg64(s_entry, REG_RSP) - 64u64) as u64, 32),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 40u64) as u64) == spec_reg64(s_entry, REG_R12),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 48u64) as u64) == spec_reg64(s_entry, REG_R13),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 56u64) as u64) == spec_reg64(s_entry, REG_R14),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 64u64) as u64) == spec_reg64(s_entry, REG_R15),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 4) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(801u64),
        spec_reg64(s, REG_RSP) == (spec_reg64(s_entry, REG_RSP) - 32u64) as u64,
        spec_reg64(s, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s, REG_R13) == spec_reg64(s_entry, REG_R13),
        spec_reg64(s, REG_R14) == spec_reg64(s_entry, REG_R14),
        spec_reg64(s, REG_R15) == spec_reg64(s_entry, REG_R15),
{
    let rsp0 = spec_reg64(s_entry, REG_RSP);
    let sb = (rsp0 - 64u64) as u64;
    let s_227 = s0;
    lemma_mem_range_readable_subrange(s_227, sb, 32, (rsp0 - 64u64) as u64, 8);
    // [227] off=793 (len=2): pop    r15
    lemma_decode_pop_r64(code, 793, s_227.rip, REG_R15);
    let s_228 = lemma_step_pop_reg(code, code_base, exts[(idx + 0) as int], s_227, 2usize, REG_R15);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_227, s_228, 0);
    let rp_227_0 = s_227.rip; let rn_227_0 = s_228.rip;
    assert(rn_227_0 == code_base.wrapping_add(795u64)) by (bit_vector) requires rp_227_0 == code_base.wrapping_add(793u64), rn_227_0 == rp_227_0.wrapping_add(2u64);
    lemma_mem_range_readable_subrange(s_228, sb, 32, (rsp0 - 56u64) as u64, 8);
    // [228] off=795 (len=2): pop    r14
    lemma_decode_pop_r64(code, 795, s_228.rip, REG_R14);
    let s_229 = lemma_step_pop_reg(code, code_base, exts[(idx + 1) as int], s_228, 2usize, REG_R14);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_228, s_229, 1);
    let rp_228_1 = s_228.rip; let rn_228_1 = s_229.rip;
    assert(rn_228_1 == code_base.wrapping_add(797u64)) by (bit_vector) requires rp_228_1 == code_base.wrapping_add(795u64), rn_228_1 == rp_228_1.wrapping_add(2u64);
    lemma_mem_range_readable_subrange(s_229, sb, 32, (rsp0 - 48u64) as u64, 8);
    // [229] off=797 (len=2): pop    r13
    lemma_decode_pop_r64(code, 797, s_229.rip, REG_R13);
    let s_230 = lemma_step_pop_reg(code, code_base, exts[(idx + 2) as int], s_229, 2usize, REG_R13);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_229, s_230, 2);
    let rp_229_2 = s_229.rip; let rn_229_2 = s_230.rip;
    assert(rn_229_2 == code_base.wrapping_add(799u64)) by (bit_vector) requires rp_229_2 == code_base.wrapping_add(797u64), rn_229_2 == rp_229_2.wrapping_add(2u64);
    lemma_mem_range_readable_subrange(s_230, sb, 32, (rsp0 - 40u64) as u64, 8);
    // [230] off=799 (len=2): pop    r12
    lemma_decode_pop_r64(code, 799, s_230.rip, REG_R12);
    let s_231 = lemma_step_pop_reg(code, code_base, exts[(idx + 3) as int], s_230, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_230, s_231, 3);
    let rp_230_3 = s_230.rip; let rn_230_3 = s_231.rip;
    assert(rn_230_3 == code_base.wrapping_add(801u64)) by (bit_vector) requires rp_230_3 == code_base.wrapping_add(799u64), rn_230_3 == rp_230_3.wrapping_add(2u64);
    s_231
}

proof fn lemma_p1305_epilogue_c(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    s_entry: SpecConcreteState, ret_addr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 5 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(801u64),
        spec_reg64(s_entry, REG_RSP) >= 32u64,
        (spec_reg64(s_entry, REG_RSP) as nat) + 8 <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_RSP) == (spec_reg64(s_entry, REG_RSP) - 32u64) as u64,
        spec_reg64(s0, REG_R12) == spec_reg64(s_entry, REG_R12),
        spec_reg64(s0, REG_R13) == spec_reg64(s_entry, REG_R13),
        spec_reg64(s0, REG_R14) == spec_reg64(s_entry, REG_R14),
        spec_reg64(s0, REG_R15) == spec_reg64(s_entry, REG_R15),
        spec_mem_range_readable(s0, (spec_reg64(s_entry, REG_RSP) - 32u64) as u64, 40),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 8u64) as u64) == spec_reg64(s_entry, REG_RBX),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 16u64) as u64) == spec_reg64(s_entry, REG_RBP),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 24u64) as u64) == spec_reg64(s_entry, REG_RSI),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 32u64) as u64) == spec_reg64(s_entry, REG_RDI),
        spec_read_u64_mem(s0.mem, spec_reg64(s_entry, REG_RSP)) == ret_addr,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s),
        s.rip == ret_addr,
        s.ymm == s0.ymm,
        s.mem == s0.mem,
        spec_perms_eq(s0, s),
        win64_callee_saved_gprs_eq(s_entry, s),
{
    let rsp0 = spec_reg64(s_entry, REG_RSP);
    let sb = (rsp0 - 32u64) as u64;
    let s_231 = s0;
    lemma_mem_range_readable_subrange(s_231, sb, 40, (rsp0 - 32u64) as u64, 8);
    // [231] off=801 (len=1): pop    rdi
    lemma_decode_pop_r64(code, 801, s_231.rip, REG_RDI);
    let s_232 = lemma_step_pop_reg(code, code_base, exts[(idx + 0) as int], s_231, 1usize, REG_RDI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_231, s_232, 0);
    let rp_231_0 = s_231.rip; let rn_231_0 = s_232.rip;
    assert(rn_231_0 == code_base.wrapping_add(802u64)) by (bit_vector) requires rp_231_0 == code_base.wrapping_add(801u64), rn_231_0 == rp_231_0.wrapping_add(1u64);
    lemma_mem_range_readable_subrange(s_232, sb, 40, (rsp0 - 24u64) as u64, 8);
    // [232] off=802 (len=1): pop    rsi
    lemma_decode_pop_r64(code, 802, s_232.rip, REG_RSI);
    let s_233 = lemma_step_pop_reg(code, code_base, exts[(idx + 1) as int], s_232, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_232, s_233, 1);
    let rp_232_1 = s_232.rip; let rn_232_1 = s_233.rip;
    assert(rn_232_1 == code_base.wrapping_add(803u64)) by (bit_vector) requires rp_232_1 == code_base.wrapping_add(802u64), rn_232_1 == rp_232_1.wrapping_add(1u64);
    lemma_mem_range_readable_subrange(s_233, sb, 40, (rsp0 - 16u64) as u64, 8);
    // [233] off=803 (len=1): pop    rbp
    lemma_decode_pop_r64(code, 803, s_233.rip, REG_RBP);
    let s_234 = lemma_step_pop_reg(code, code_base, exts[(idx + 2) as int], s_233, 1usize, REG_RBP);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_233, s_234, 2);
    let rp_233_2 = s_233.rip; let rn_233_2 = s_234.rip;
    assert(rn_233_2 == code_base.wrapping_add(804u64)) by (bit_vector) requires rp_233_2 == code_base.wrapping_add(803u64), rn_233_2 == rp_233_2.wrapping_add(1u64);
    lemma_mem_range_readable_subrange(s_234, sb, 40, (rsp0 - 8u64) as u64, 8);
    // [234] off=804 (len=1): pop    rbx
    lemma_decode_pop_r64(code, 804, s_234.rip, REG_RBX);
    let s_235 = lemma_step_pop_reg(code, code_base, exts[(idx + 3) as int], s_234, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_234, s_235, 3);
    let rp_234_3 = s_234.rip; let rn_234_3 = s_235.rip;
    assert(rn_234_3 == code_base.wrapping_add(805u64)) by (bit_vector) requires rp_234_3 == code_base.wrapping_add(804u64), rn_234_3 == rp_234_3.wrapping_add(1u64);
    lemma_mem_range_readable_subrange(s_235, sb, 40, rsp0, 8);
    // [235] off=805 (len=1): ret
    lemma_decode_ret(code, 805, s_235.rip);
    let s_236 = lemma_step_ret(code, code_base, exts[(idx + 4) as int], s_235, 1usize);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s_235, s_236, 4);
    s_236
}

proof fn lemma_p1305_epilogue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    s_entry: SpecConcreteState, ret_addr: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 13 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(777u64),
        s0.ymm == s_entry.ymm,
        spec_perms_eq(s_entry, s0),
        spec_reg64(s_entry, REG_RSP) >= 120u64,
        spec_reg64(s0, REG_RSP) == (spec_reg64(s_entry, REG_RSP) - 120u64) as u64,
        (spec_reg64(s0, REG_RSP) as nat) + 128 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 16),
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 56u64) as u64, 72),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 8u64) as u64) == spec_reg64(s_entry, REG_RBX),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 16u64) as u64) == spec_reg64(s_entry, REG_RBP),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 24u64) as u64) == spec_reg64(s_entry, REG_RSI),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 32u64) as u64) == spec_reg64(s_entry, REG_RDI),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 40u64) as u64) == spec_reg64(s_entry, REG_R12),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 48u64) as u64) == spec_reg64(s_entry, REG_R13),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 56u64) as u64) == spec_reg64(s_entry, REG_R14),
        spec_read_u64_mem(s0.mem, (spec_reg64(s_entry, REG_RSP) - 64u64) as u64) == spec_reg64(s_entry, REG_R15),
        spec_read_u64_mem(s0.mem, spec_reg64(s_entry, REG_RSP)) == ret_addr,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 13) == Some(s),
        s.rip == ret_addr,
        win64_callee_saved_gprs_eq(s_entry, s),
        s.ymm == s_entry.ymm,
        spec_perms_eq(s_entry, s),
        forall|k: int| 0 <= k < 16 ==> #[trigger] s.mem[((spec_reg64(s0, REG_RSP) + 0x20u64) + k) as u64] == 0u8,
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) + 0x20u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) + 0x30u64) as nat))
                ==> s.mem[addr] == s0.mem[addr],
{
    let rsp0 = spec_reg64(s_entry, REG_RSP);
    let sb = spec_reg64(s0, REG_RSP);
    let s1 = lemma_p1305_epilogue_a(code, code_base, exts, idx, s0, rsp0);
    lemma_mem_range_readable_subrange(s1, (sb + 56u64) as u64, 72, (rsp0 - 64u64) as u64, 32);
    let s2 = lemma_p1305_epilogue_b(code, code_base, exts, idx + 4, s1, s_entry);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 4, 4);
    lemma_mem_range_readable_subrange(s2, (sb + 56u64) as u64, 72, (rsp0 - 32u64) as u64, 40);
    let s3 = lemma_p1305_epilogue_c(code, code_base, exts, idx + 8, s2, s_entry, ret_addr);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 8, 5);
    s3
}

proof fn lemma_p1305_tail_path(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    data_ptr: u64, data: Seq<u8>, pos: nat, rem: nat,
    hibi: u64, r_arr: [u64; 5], h_spec: (u64, u64, u64, u64, u64),
) -> (res: (SpecConcreteState, nat))
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + (12 + 5 * rem + 71) <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(567u64),
        1 <= rem && rem < 16,
        pos + rem == data.len(),
        hibi <= 0x0100_0000u64,
        h_spec.0 < 0x1000_0000u64 && h_spec.1 < 0x1000_0000u64 && h_spec.2 < 0x1000_0000u64
            && h_spec.3 < 0x1000_0000u64 && h_spec.4 < 0x1000_0000u64,
        spec_p1305_r_ready(s0, r_arr),
        (data_ptr as nat) + data.len() <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_R8) == (data_ptr + pos) as u64,
        spec_reg64(s0, REG_R9) == rem as u64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (data_ptr + pos) as u64, rem),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 48),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RSP), 16),
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 16),
        spec_ranges_disjoint(spec_reg64(s0, REG_RSP), 48, (data_ptr + pos) as u64, rem),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x18u64) as u64) == (hibi << 16u64),
        forall|k: int| 0 <= k < rem as int ==> #[trigger] s0.mem[((data_ptr + pos) + k) as u64] == data[pos as int + k],
        (spec_reg64(s0, REG_R10) as nat) < b44(),
        (spec_reg64(s0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s0, REG_R12) as nat) < b42(),
        eval3_u(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12)) % (spec_poly1305_p() as int)
            == eval5_u(h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4) % (spec_poly1305_p() as int),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, res.1) == Some(res.0),
        res.1 == 12 + 5 * rem + 71,
        res.0.regs.len() == 128, res.0.ymm == s0.ymm, spec_perms_eq(s0, res.0),
        res.0.rip == code_base.wrapping_add(627u64),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(res.0, REG_R10) as nat) < b44(),
        (spec_reg64(res.0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(res.0, REG_R12) as nat) < b42(),
        ({
            let r0 = r_arr[0] & 0x03ff_ffffu64;
            let r1 = r_arr[1] & 0x03ff_ffffu64;
            let r2 = r_arr[2] & 0x03ff_ffffu64;
            let r3 = r_arr[3] & 0x03ff_ffffu64;
            let r4 = r_arr[4] & 0x03ff_ffffu64;
            let fin = spec_poly1305_blocks_from(h_spec, r0, r1, r2, r3, r4, data, hibi, pos);
            eval3_u(spec_reg64(res.0, REG_R10), spec_reg64(res.0, REG_R11), spec_reg64(res.0, REG_R12)) % (spec_poly1305_p() as int)
                == eval5_u(fin.0, fin.1, fin.2, fin.3, fin.4) % (spec_poly1305_p() as int)
        }),
        forall|addr: u64|
            !((spec_reg64(s0, REG_RSP) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat) + 16)
            && !(((spec_reg64(s0, REG_RSP) + 0x20u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) + 0x30u64) as nat))
                ==> res.0.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    let rx0 = r_arr[0]; let rx1 = r_arr[1]; let rx2 = r_arr[2]; let rx3 = r_arr[3]; let rx4 = r_arr[4];
    let r0 = rx0 & 0x03ff_ffffu64;
    let r1 = rx1 & 0x03ff_ffffu64;
    let r2 = rx2 & 0x03ff_ffffu64;
    let r3 = rx3 & 0x03ff_ffffu64;
    let r4 = rx4 & 0x03ff_ffffu64;
    assert(r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64
        && r3 < 0x0400_0000u64 && r4 < 0x0400_0000u64) by (bit_vector)
        requires r0 == (rx0 & 0x03ff_ffffu64), r1 == (rx1 & 0x03ff_ffffu64),
            r2 == (rx2 & 0x03ff_ffffu64), r3 == (rx3 & 0x03ff_ffffu64),
            r4 == (rx4 & 0x03ff_ffffu64);
    let s1 = lemma_p1305_tail_zero(code, code_base, exts, idx, s0);
    let (s2, n_cp) = lemma_p1305_tail_copy_loop(code, code_base, exts, idx + 5, s1, data_ptr, data, pos, rem);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 5, n_cp);
    let s3 = lemma_p1305_tail_load_jmp(code, code_base, exts, idx + 5 + n_cp, s2);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 5 + n_cp, 7);
    lemma_mem_eq_outside_trans(s0.mem, s1.mem, s2.mem, sb, 16);
    lemma_mem_eq_outside_trans(s0.mem, s2.mem, s3.mem, sb, 16);
    lemma_mem_read_u64_frame(s0.mem, s3.mem, sb, 16, (sb + 0x18u64) as u64);
    lemma_mem_range_readable_subrange(s3, sb, 48, (sb + 0x18u64) as u64, 8);
    lemma_mem_range_readable_subrange(s3, sb, 48, (sb + 0x20u64) as u64, 16);
    let s4 = lemma_p1305_body(code, code_base, exts, idx + 12 + n_cp, s3, hibi, r_arr);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s4, 12 + n_cp, 68);
    let s5 = lemma_p1305_after_body_done(code, code_base, exts, idx + 80 + n_cp, s4);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s5, 80 + n_cp, 3);

    let pad = Seq::new(16, |k: int| if k < rem as int { data[pos as int + k] } else { 0u8 });
    let t0 = spec_read_u32_le(pad, 0) as u64;
    let t1 = spec_read_u32_le(pad, 4) as u64;
    let t2 = spec_read_u32_le(pad, 8) as u64;
    let t3 = spec_read_u32_le(pad, 12) as u64;
    lemma_u64_split_u32_le(s2.mem, sb);
    lemma_u64_split_u32_le(s2.mem, (sb + 8u64) as u64);
    assert(Seq::new(8, |i: int| s2.mem[(sb + i) as u64]) =~= pad.subrange(0, 8));
    assert(Seq::new(8, |i: int| s2.mem[((sb + 8u64) + i) as u64]) =~= pad.subrange(8, 16)) by {
        assert forall|i: int| 0 <= i < 8 implies
            #[trigger] s2.mem[((sb + 8u64) + i) as u64] == pad[8 + i] by {
            assert(((sb + 8u64) + i) as u64 == (sb + (8 + i)) as u64);
        };
    };
    let block_val = (t0 as int)
        + (t1 as int) * 0x1_0000_0000int
        + (t2 as int) * 0x1_0000_0000_0000_0000int
        + (t3 as int) * 0x1_0000_0000_0000_0000_0000_0000int
        + (hibi as int) * spec_poly1305_b4();
    let r_val = eval5_u(r0, r1, r2, r3, r4);
    lemma_poly1305_step_congr(
        eval3_u(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12)),
        eval5_u(h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4),
        block_val, r_val,
    );
    lemma_poly1305_block_step_mod(h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, hibi);
    (s5, 12 + n_cp + 71)
}

proof fn lemma_p1305_reenter_check(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 2 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(301u64),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s),
        s.regs == s0.regs, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(if spec_reg64(s0, REG_R9) < 16u64 { 567u64 } else { 311u64 }),
{
    assert((0x10u64 & 0xffff_ffff_ffff_ffffu64) == 0x10u64) by (bit_vector);
    lemma_decode_cmp_r64_imm8(code, 301, s0.rip, REG_R9, 0x10u8);
    let s1 = lemma_step_cmp_test_reg(code, code_base, exts[idx as int], s0, 4usize, AluOp::Cmp, Width::W64, true, REG_R9, Operand::Imm(0x10u64), 0x10u64);
    lemma_cmp_r64_cf(spec_reg64(s0, REG_R9), 0x10u64, s0.flags.cf, s0.flags.df);
    let rp1 = s0.rip; let rn1 = s1.rip;
    assert(rn1 == code_base.wrapping_add(305u64)) by (bit_vector) requires rp1 == code_base.wrapping_add(301u64), rn1 == rp1.wrapping_add(4u64);
    assert((0x100u32 & 0xffu32) as u8 == 0x0u8 && ((0x100u32 >> 8u32) & 0xffu32) as u8 == 0x1u8 && ((0x100u32 >> 16u32) & 0xffu32) as u8 == 0x0u8 && ((0x100u32 >> 24u32) & 0xffu32) as u8 == 0x0u8) by (bit_vector);
    lemma_decode_jcc_rel32(code, 305, s1.rip, 0x82u8, 0x100u32);
    assert((0x82u8 & 0xfu8) == 2u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x100u32) == 0x100u64) by (bit_vector);
    let rip_j = s1.rip;
    assert(rip_j.wrapping_add(6u64).wrapping_add(0x100u64) == code_base.wrapping_add(567u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(305u64);
    lemma_eval_cond_cc(s1.flags, 2u8);
    let s2 = lemma_step_jcc(code, code_base, exts[(idx + 1) as int], s1, 6usize, 2u8, code_base.wrapping_add(567u64));
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    s2
}

proof fn lemma_p1305_empty_path(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 2 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(567u64),
        spec_reg64(s0, REG_R9) == 0u64,
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s),
        s.regs == s0.regs, s.ymm == s0.ymm, s.mem == s0.mem, spec_perms_eq(s0, s),
        s.rip == code_base.wrapping_add(627u64),
{
    lemma_decode_test_rr64(code, 567, s0.rip, REG_R9, REG_R9);
    let s1 = lemma_step_cmp_test_reg(code, code_base, exts[idx as int], s0, 3usize, AluOp::Test, Width::W64, true, REG_R9, Operand::Reg(REG_R9), 0u64);
    lemma_test_r64_zf(0u64, s0.flags.cf, s0.flags.df);
    let rp1 = s0.rip; let rn1 = s1.rip;
    assert(rn1 == code_base.wrapping_add(570u64)) by (bit_vector) requires rp1 == code_base.wrapping_add(567u64), rn1 == rp1.wrapping_add(3u64);
    lemma_decode_jcc_rel8(code, 570, s1.rip, 0x74u8, 0x37u8);
    assert((0x74u8 & 0xfu8) == 4u8) by (bit_vector);
    assert(spec_sext_u8_to_u64(0x37u8) == 0x37u64) by (bit_vector);
    let rip_j = s1.rip;
    assert(rip_j.wrapping_add(2u64).wrapping_add(0x37u64) == code_base.wrapping_add(627u64)) by (bit_vector) requires rip_j == code_base.wrapping_add(570u64);
    lemma_eval_cond_cc(s1.flags, 4u8);
    let s2 = lemma_step_jcc(code, code_base, exts[(idx + 1) as int], s1, 2usize, 4u8, code_base.wrapping_add(627u64));
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    s2
}

proof fn lemma_p1305_main_step(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    data_ptr: u64, data: Seq<u8>, pos: nat, rem: nat,
    hibi: u64, r_arr: [u64; 5], h_spec: (u64, u64, u64, u64, u64),
) -> (res: (SpecConcreteState, (u64, u64, u64, u64, u64)))
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 72 <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(311u64),
        rem >= 16,
        pos + rem == data.len(),
        hibi <= 0x0100_0000u64,
        h_spec.0 < 0x1000_0000u64 && h_spec.1 < 0x1000_0000u64 && h_spec.2 < 0x1000_0000u64
            && h_spec.3 < 0x1000_0000u64 && h_spec.4 < 0x1000_0000u64,
        spec_p1305_r_ready(s0, r_arr),
        (data_ptr as nat) + data.len() <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_R8) == (data_ptr + pos) as u64,
        spec_reg64(s0, REG_R9) == rem as u64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (data_ptr + pos) as u64, rem),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 48),
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 16),
        spec_ranges_disjoint(spec_reg64(s0, REG_RSP), 48, (data_ptr + pos) as u64, rem),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x18u64) as u64) == (hibi << 16u64),
        forall|k: int| 0 <= k < rem as int ==> #[trigger] s0.mem[((data_ptr + pos) + k) as u64] == data[pos as int + k],
        (spec_reg64(s0, REG_R10) as nat) < b44(),
        (spec_reg64(s0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s0, REG_R12) as nat) < b42(),
        eval3_u(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12)) % (spec_poly1305_p() as int)
            == eval5_u(h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4) % (spec_poly1305_p() as int),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 72) == Some(res.0),
        res.0.regs.len() == 128, res.0.ymm == s0.ymm, spec_perms_eq(s0, res.0),
        res.0.rip == code_base.wrapping_add(550u64),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_R8) == (data_ptr + pos + 16) as u64,
        spec_reg64(res.0, REG_R9) == (rem - 16) as u64,
        spec_p1305_r_ready(res.0, r_arr),
        (spec_reg64(res.0, REG_R10) as nat) < b44(),
        (spec_reg64(res.0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(res.0, REG_R12) as nat) < b42(),
        res.1.0 < 0x1000_0000u64 && res.1.1 < 0x1000_0000u64 && res.1.2 < 0x1000_0000u64
            && res.1.3 < 0x1000_0000u64 && res.1.4 < 0x1000_0000u64,
        ({
            let r0 = r_arr[0] & 0x03ff_ffffu64;
            let r1 = r_arr[1] & 0x03ff_ffffu64;
            let r2 = r_arr[2] & 0x03ff_ffffu64;
            let r3 = r_arr[3] & 0x03ff_ffffu64;
            let r4 = r_arr[4] & 0x03ff_ffffu64;
            res.1 == spec_poly1305_block_step(
                h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4,
                r0, r1, r2, r3, r4,
                spec_read_u32_le(data, pos as int) as u64,
                spec_read_u32_le(data, pos as int + 4) as u64,
                spec_read_u32_le(data, pos as int + 8) as u64,
                spec_read_u32_le(data, pos as int + 12) as u64,
                hibi,
            )
            && eval3_u(spec_reg64(res.0, REG_R10), spec_reg64(res.0, REG_R11), spec_reg64(res.0, REG_R12)) % (spec_poly1305_p() as int)
                == eval5_u(res.1.0, res.1.1, res.1.2, res.1.3, res.1.4) % (spec_poly1305_p() as int)
        }),
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) + 0x20u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) + 0x30u64) as nat))
                ==> res.0.mem[addr] == s0.mem[addr],
{
    let sb = spec_reg64(s0, REG_RSP);
    let rx0 = r_arr[0]; let rx1 = r_arr[1]; let rx2 = r_arr[2]; let rx3 = r_arr[3]; let rx4 = r_arr[4];
    let r0 = rx0 & 0x03ff_ffffu64;
    let r1 = rx1 & 0x03ff_ffffu64;
    let r2 = rx2 & 0x03ff_ffffu64;
    let r3 = rx3 & 0x03ff_ffffu64;
    let r4 = rx4 & 0x03ff_ffffu64;
    assert(r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64
        && r3 < 0x0400_0000u64 && r4 < 0x0400_0000u64) by (bit_vector)
        requires r0 == (rx0 & 0x03ff_ffffu64), r1 == (rx1 & 0x03ff_ffffu64),
            r2 == (rx2 & 0x03ff_ffffu64), r3 == (rx3 & 0x03ff_ffffu64),
            r4 == (rx4 & 0x03ff_ffffu64);
    lemma_mem_range_readable_subrange(s0, (data_ptr + pos) as u64, rem, (data_ptr + pos) as u64, 16);
    let s1 = lemma_p1305_load_block_full(code, code_base, exts, idx, s0);
    lemma_mem_range_readable_subrange(s1, sb, 48, (sb + 0x18u64) as u64, 8);
    lemma_mem_range_readable_subrange(s1, sb, 48, (sb + 0x20u64) as u64, 16);
    let s2 = lemma_p1305_body(code, code_base, exts, idx + 4, s1, hibi, r_arr);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 4, 68);
    let p = pos as int;
    let t0 = spec_read_u32_le(data, p) as u64;
    let t1 = spec_read_u32_le(data, p + 4) as u64;
    let t2 = spec_read_u32_le(data, p + 8) as u64;
    let t3 = spec_read_u32_le(data, p + 12) as u64;
    lemma_u64_split_u32_le(s0.mem, (data_ptr + pos) as u64);
    lemma_u64_split_u32_le(s0.mem, ((data_ptr + pos) + 8u64) as u64);
    assert(Seq::new(8, |i: int| s0.mem[((data_ptr + pos) + i) as u64]) =~= data.subrange(p, p + 8));
    assert(Seq::new(8, |i: int| s0.mem[(((data_ptr + pos) + 8u64) + i) as u64]) =~= data.subrange(p + 8, p + 16)) by {
        assert forall|i: int| 0 <= i < 8 implies
            #[trigger] s0.mem[(((data_ptr + pos) + 8u64) + i) as u64] == data[p + 8 + i] by {
            assert((((data_ptr + pos) + 8u64) + i) as u64 == ((data_ptr + pos) + (8 + i)) as u64);
        };
    };
    let block_val = (t0 as int)
        + (t1 as int) * 0x1_0000_0000int
        + (t2 as int) * 0x1_0000_0000_0000_0000int
        + (t3 as int) * 0x1_0000_0000_0000_0000_0000_0000int
        + (hibi as int) * spec_poly1305_b4();
    let nh = spec_poly1305_block_step(h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, hibi);
    lemma_poly1305_step_congr(
        eval3_u(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12)),
        eval5_u(h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4),
        block_val, eval5_u(r0, r1, r2, r3, r4),
    );
    lemma_poly1305_block_step_mod(h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4, r0, r1, r2, r3, r4, t0, t1, t2, t3, hibi);
    (s2, nh)
}

proof fn lemma_p1305_main_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s0: SpecConcreteState,
    data_ptr: u64, data: Seq<u8>, pos: nat, rem: nat,
    hibi: u64, r_arr: [u64; 5], h_spec: (u64, u64, u64, u64, u64),
) -> (res: (SpecConcreteState, nat))
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 100 * (rem + 16) <= exts.len(),
        s0.regs.len() == 128,
        s0.rip == code_base.wrapping_add(311u64),
        rem >= 16,
        pos + rem == data.len(),
        hibi <= 0x0100_0000u64,
        h_spec.0 < 0x1000_0000u64 && h_spec.1 < 0x1000_0000u64 && h_spec.2 < 0x1000_0000u64
            && h_spec.3 < 0x1000_0000u64 && h_spec.4 < 0x1000_0000u64,
        spec_p1305_r_ready(s0, r_arr),
        (data_ptr as nat) + data.len() <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_R8) == (data_ptr + pos) as u64,
        spec_reg64(s0, REG_R9) == rem as u64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, (data_ptr + pos) as u64, rem),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 48),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RSP), 16),
        spec_mem_range_writable(s0, (spec_reg64(s0, REG_RSP) + 0x20u64) as u64, 16),
        spec_ranges_disjoint(spec_reg64(s0, REG_RSP), 48, (data_ptr + pos) as u64, rem),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 0x18u64) as u64) == (hibi << 16u64),
        forall|k: int| 0 <= k < rem as int ==> #[trigger] s0.mem[((data_ptr + pos) + k) as u64] == data[pos as int + k],
        (spec_reg64(s0, REG_R10) as nat) < b44(),
        (spec_reg64(s0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s0, REG_R12) as nat) < b42(),
        eval3_u(spec_reg64(s0, REG_R10), spec_reg64(s0, REG_R11), spec_reg64(s0, REG_R12)) % (spec_poly1305_p() as int)
            == eval5_u(h_spec.0, h_spec.1, h_spec.2, h_spec.3, h_spec.4) % (spec_poly1305_p() as int),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, res.1) == Some(res.0),
        res.1 <= 100 * (rem + 16),
        res.0.regs.len() == 128, res.0.ymm == s0.ymm, spec_perms_eq(s0, res.0),
        res.0.rip == code_base.wrapping_add(627u64),
        spec_reg64(res.0, REG_RSP) == spec_reg64(s0, REG_RSP),
        spec_reg64(res.0, REG_RBP) == 0x0fff_ffff_ffffu64,
        (spec_reg64(res.0, REG_R10) as nat) < b44(),
        (spec_reg64(res.0, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(res.0, REG_R12) as nat) < b42(),
        ({
            let r0 = r_arr[0] & 0x03ff_ffffu64;
            let r1 = r_arr[1] & 0x03ff_ffffu64;
            let r2 = r_arr[2] & 0x03ff_ffffu64;
            let r3 = r_arr[3] & 0x03ff_ffffu64;
            let r4 = r_arr[4] & 0x03ff_ffffu64;
            let fin = spec_poly1305_blocks_from(h_spec, r0, r1, r2, r3, r4, data, hibi, pos);
            eval3_u(spec_reg64(res.0, REG_R10), spec_reg64(res.0, REG_R11), spec_reg64(res.0, REG_R12)) % (spec_poly1305_p() as int)
                == eval5_u(fin.0, fin.1, fin.2, fin.3, fin.4) % (spec_poly1305_p() as int)
        }),
        forall|addr: u64|
            !((spec_reg64(s0, REG_RSP) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat) + 16)
            && !(((spec_reg64(s0, REG_RSP) + 0x20u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) + 0x30u64) as nat))
                ==> res.0.mem[addr] == s0.mem[addr],
    decreases rem,
{
    let sb = spec_reg64(s0, REG_RSP);
    let (s2, nh) = lemma_p1305_main_step(code, code_base, exts, idx, s0, data_ptr, data, pos, rem, hibi, r_arr, h_spec);
    lemma_mem_read_u64_frame(s0.mem, s2.mem, (sb + 0x20u64) as u64, 16, (sb + 0x18u64) as u64);
    let rem_next = (rem - 16) as nat;
    if rem_next == 0 {
        let s3 = lemma_p1305_after_body_done(code, code_base, exts, idx + 72, s2);
        lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 72, 3);
        (s3, 75)
    } else {
        let s3 = lemma_p1305_after_body_cont(code, code_base, exts, idx + 72, s2);
        lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 72, 4);
        lemma_mem_range_readable_subrange(s3, (data_ptr + pos) as u64, rem, (data_ptr + pos + 16) as u64, rem_next);
        assert forall|k: int| 0 <= k < rem_next as int implies #[trigger] s3.mem[((data_ptr + pos + 16) + k) as u64] == data[(pos + 16) as int + k] by {
            assert(((data_ptr + pos + 16) + k) as u64 == ((data_ptr + pos) + (16 + k)) as u64);
            assert(s2.mem[((data_ptr + pos) + (16 + k)) as u64] == s0.mem[((data_ptr + pos) + (16 + k)) as u64]);
        };
        if rem_next >= 16 {
            let s3b = lemma_p1305_reenter_check(code, code_base, exts, idx + 76, s3);
            lemma_exec_seq(code, code_base, exts, idx, s0, s3, s3b, 76, 2);
            let (s_fin, n_rest) = lemma_p1305_main_loop(code, code_base, exts, idx + 78, s3b, data_ptr, data, pos + 16, rem_next, hibi, r_arr, nh);
            lemma_exec_seq(code, code_base, exts, idx, s0, s3b, s_fin, 78, n_rest);
            (s_fin, 78 + n_rest)
        } else {
            let (s_fin, n_tail) = lemma_p1305_tail_path(code, code_base, exts, idx + 76, s3, data_ptr, data, pos + 16, rem_next, hibi, r_arr, nh);
            lemma_exec_seq(code, code_base, exts, idx, s0, s3, s_fin, 76, n_tail);
            (s_fin, 76 + n_tail)
        }
    }
}

proof fn lemma_p1305_setup(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
    ret_addr: u64, data_len: nat, hibi: u64,
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        spec_win64_entry(s0, code_base, ret_addr, 120),
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        exts.len() >= 88,
        hibi <= 0x0100_0000u64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_RSP) >= 120u64,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64) == hibi,
        spec_reg64(s0, REG_R9) == data_len as u64,
        (spec_reg64(s0, REG_RCX) as nat) + 40 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDX) as nat) + 40 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_R8) as nat) + data_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 40),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R8), data_len),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 40, (spec_reg64(s0, REG_RSP) - 120u64) as u64, 168),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 40, (spec_reg64(s0, REG_RSP) - 120u64) as u64, 120),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), data_len, (spec_reg64(s0, REG_RSP) - 120u64) as u64, 120),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 88) == Some(s),
        s.regs.len() == 128, s.ymm == s0.ymm, spec_perms_eq(s0, s),
        spec_p1305_frame_ok(s, s0, spec_reg64(s0, REG_RCX), hibi),
        spec_reg64(s, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s, REG_R9) == data_len as u64,
        spec_p1305_r_ready(s, spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX))),
        (spec_reg64(s, REG_R10) as nat) < b44(),
        (spec_reg64(s, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s, REG_R12) as nat) < b42(),
        s.rip == code_base.wrapping_add(if data_len < 16 { 567u64 } else { 311u64 }),
        ({
            let h0 = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
            eval3_u(spec_reg64(s, REG_R10), spec_reg64(s, REG_R11), spec_reg64(s, REG_R12)) % (spec_poly1305_p() as int)
                == eval5_u(h0[0] & 0x07ff_ffffu64, h0[1] & 0x07ff_ffffu64, h0[2] & 0x07ff_ffffu64, h0[3] & 0x07ff_ffffu64, h0[4] & 0x07ff_ffffu64) % (spec_poly1305_p() as int)
        }),
        forall|k: int| 0 <= k < data_len as int ==> #[trigger] s.mem[(spec_reg64(s0, REG_R8) + k) as u64] == s0.mem[(spec_reg64(s0, REG_R8) + k) as u64],
{
    let sb = (spec_reg64(s0, REG_RSP) - 120u64) as u64;
    let s1 = lemma_p1305_prologue(code, code_base, exts, 0, s0, ret_addr, hibi);
    lemma_mem_read_u64_frame(s0.mem, s1.mem, sb, 120, spec_reg64(s0, REG_RDX));
    lemma_mem_read_u64_frame(s0.mem, s1.mem, sb, 120, (spec_reg64(s0, REG_RDX) + 8u64) as u64);
    lemma_mem_read_u64_frame(s0.mem, s1.mem, sb, 120, (spec_reg64(s0, REG_RDX) + 16u64) as u64);
    lemma_mem_read_u64_frame(s0.mem, s1.mem, sb, 120, (spec_reg64(s0, REG_RDX) + 24u64) as u64);
    lemma_mem_read_u64_frame(s0.mem, s1.mem, sb, 120, (spec_reg64(s0, REG_RDX) + 32u64) as u64);
    let s2 = lemma_p1305_pack_r(code, code_base, exts, 13, s1);
    lemma_exec_seq(code, code_base, exts, 0, s0, s1, s2, 13, 37);
    lemma_mem_read_u64_frame(s0.mem, s2.mem, sb, 120, spec_reg64(s0, REG_RCX));
    lemma_mem_read_u64_frame(s0.mem, s2.mem, sb, 120, (spec_reg64(s0, REG_RCX) + 8u64) as u64);
    lemma_mem_read_u64_frame(s0.mem, s2.mem, sb, 120, (spec_reg64(s0, REG_RCX) + 16u64) as u64);
    lemma_mem_read_u64_frame(s0.mem, s2.mem, sb, 120, (spec_reg64(s0, REG_RCX) + 24u64) as u64);
    lemma_mem_read_u64_frame(s0.mem, s2.mem, sb, 120, (spec_reg64(s0, REG_RCX) + 32u64) as u64);
    let s3 = lemma_p1305_pack_h(code, code_base, exts, 50, s2);
    lemma_exec_seq(code, code_base, exts, 0, s0, s2, s3, 50, 36);
    let s4 = lemma_p1305_reenter_check(code, code_base, exts, 86, s3);
    lemma_exec_seq(code, code_base, exts, 0, s0, s3, s4, 86, 2);
    s4
}

proof fn lemma_p1305_finish(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat, s_red: SpecConcreteState,
    s0: SpecConcreteState, ret_addr: u64, h_ptr: u64,
    fin: (u64, u64, u64, u64, u64),
) -> (s: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_FAST_X86_BYTES@,
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        idx + 54 <= exts.len(),
        s_red.regs.len() == 128, s_red.ymm == s0.ymm, spec_perms_eq(s0, s_red),
        s_red.rip == code_base.wrapping_add(627u64),
        spec_reg64(s0, REG_RSP) >= 120u64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_reg64(s_red, REG_RSP) == (spec_reg64(s0, REG_RSP) - 120u64) as u64,
        spec_reg64(s_red, REG_RBP) == 0x0fff_ffff_ffffu64,
        (h_ptr as nat) + 40 <= u64::MAX as nat + 1,
        spec_mem_range_writable(s_red, h_ptr, 40),
        spec_mem_range_readable(s_red, (spec_reg64(s_red, REG_RSP) + 0x10u64) as u64, 8),
        spec_mem_range_writable(s_red, (spec_reg64(s_red, REG_RSP) + 0x20u64) as u64, 16),
        spec_mem_range_readable(s_red, (spec_reg64(s_red, REG_RSP) + 56u64) as u64, 72),
        spec_ranges_disjoint(h_ptr, 40, (spec_reg64(s0, REG_RSP) - 120u64) as u64, 168),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s_red, REG_RSP) + 0x10u64) as u64) == h_ptr,
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 16u64) as u64) == spec_reg64(s0, REG_RBP),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 24u64) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 40u64) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 48u64) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 56u64) as u64) == spec_reg64(s0, REG_R14),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 64u64) as u64) == spec_reg64(s0, REG_R15),
        spec_read_u64_mem(s_red.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        (spec_reg64(s_red, REG_R10) as nat) < b44(),
        (spec_reg64(s_red, REG_R11) as nat) < b44() + 128nat,
        (spec_reg64(s_red, REG_R12) as nat) < b42(),
        eval3_u(spec_reg64(s_red, REG_R10), spec_reg64(s_red, REG_R11), spec_reg64(s_red, REG_R12)) % (spec_poly1305_p() as int)
            == eval5_u(fin.0, fin.1, fin.2, fin.3, fin.4) % (spec_poly1305_p() as int),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s_red, 54) == Some(s),
        s.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s),
        s.ymm == s0.ymm,
        spec_perms_eq(s0, s),
        ({
            let hf = spec_read_u64_array_5(s.mem, h_ptr);
            hf[0] < 0x0400_0000u64 && hf[1] < 0x0400_0000u64 && hf[2] < 0x0400_0000u64
                && hf[3] < 0x0400_0000u64 && hf[4] < 0x0400_0000u64
                && spec_poly1305_eval5(hf[0] as int, hf[1] as int, hf[2] as int, hf[3] as int, hf[4] as int) % (spec_poly1305_p() as int)
                    == spec_poly1305_eval5(fin.0 as int, fin.1 as int, fin.2 as int, fin.3 as int, fin.4 as int) % (spec_poly1305_p() as int)
        }),
        forall|k: int| 0 <= k < 16 ==> #[trigger] s.mem[((spec_reg64(s0, REG_RSP) - 88u64) + k) as u64] == 0u8,
        forall|addr: u64|
            !((h_ptr as nat) <= (addr as nat) && (addr as nat) < (h_ptr as nat) + 40)
            && !(((spec_reg64(s0, REG_RSP) - 88u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) - 72u64) as nat))
                ==> s.mem[addr] == s_red.mem[addr],
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 120u64) as u64;
    let s5a = lemma_p1305_final_red_a(code, code_base, exts, idx, s_red);
    let r11_0 = spec_reg64(s_red, REG_R11);
    let r12_0 = spec_reg64(s_red, REG_R12);
    assert((r11_0 >> 44u64) <= 1u64 && (r12_0.wrapping_add(r11_0 >> 44u64) >> 42u64) <= 1u64) by (bit_vector)
        requires r11_0 < 0x1000_0000_0080u64, r12_0 < 0x0400_0000_0000u64;
    let s5b = lemma_p1305_final_red_b(code, code_base, exts, idx + 9, s5a);
    lemma_exec_seq(code, code_base, exts, idx, s_red, s5a, s5b, 9, 6);
    lemma_poly1305_final_reduce(spec_reg64(s_red, REG_R10), spec_reg64(s_red, REG_R11), spec_reg64(s_red, REG_R12));
    lemma_poly1305_unpack_5(spec_reg64(s5b, REG_R10), spec_reg64(s5b, REG_R11), spec_reg64(s5b, REG_R12));
    let s6a = lemma_p1305_store_a(code, code_base, exts, idx + 15, s5b, h_ptr);
    lemma_exec_seq(code, code_base, exts, idx, s_red, s5b, s6a, 15, 12);
    let s6b = lemma_p1305_store_b(code, code_base, exts, idx + 27, s6a, h_ptr);
    lemma_exec_seq(code, code_base, exts, idx, s_red, s6a, s6b, 27, 14);
    lemma_mem_eq_outside_mono(s5b.mem, s6a.mem, h_ptr, 16, h_ptr, 40);
    lemma_mem_eq_outside_mono(s6a.mem, s6b.mem, (h_ptr + 16u64) as u64, 24, h_ptr, 40);
    lemma_mem_eq_outside_trans(s5b.mem, s6a.mem, s6b.mem, h_ptr, 40);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, (rsp0 - 8u64) as u64);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, (rsp0 - 16u64) as u64);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, (rsp0 - 24u64) as u64);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, (rsp0 - 32u64) as u64);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, (rsp0 - 40u64) as u64);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, (rsp0 - 48u64) as u64);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, (rsp0 - 56u64) as u64);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, (rsp0 - 64u64) as u64);
    lemma_mem_read_u64_frame(s_red.mem, s6b.mem, h_ptr, 40, rsp0);
    let s_end = lemma_p1305_epilogue(code, code_base, exts, idx + 41, s6b, s0, ret_addr);
    lemma_exec_seq(code, code_base, exts, idx, s_red, s6b, s_end, 41, 13);
    lemma_mem_read_u64_frame(s6b.mem, s_end.mem, (sb + 0x20u64) as u64, 16, h_ptr);
    lemma_mem_read_u64_frame(s6b.mem, s_end.mem, (sb + 0x20u64) as u64, 16, (h_ptr + 8u64) as u64);
    lemma_mem_read_u64_frame(s6b.mem, s_end.mem, (sb + 0x20u64) as u64, 16, (h_ptr + 16u64) as u64);
    lemma_mem_read_u64_frame(s6b.mem, s_end.mem, (sb + 0x20u64) as u64, 16, (h_ptr + 24u64) as u64);
    lemma_mem_read_u64_frame(s6b.mem, s_end.mem, (sb + 0x20u64) as u64, 16, (h_ptr + 32u64) as u64);
    lemma_mem_read_u64_frame(s6a.mem, s6b.mem, (h_ptr + 16u64) as u64, 24, h_ptr);
    lemma_mem_read_u64_frame(s6a.mem, s6b.mem, (h_ptr + 16u64) as u64, 24, (h_ptr + 8u64) as u64);
    s_end
}

proof fn lemma_mask26_27_eq_mod(x: u64)
    ensures
        (x & 0x07ff_ffffu64) < 0x0800_0000u64,
        (x & 0x07ff_ffffu64) == ((x as int) % 0x0800_0000) as u64,
        (x & 0x03ff_ffffu64) == ((x as int) % 0x0400_0000) as u64,
{
    assert((x & 0x07ff_ffffu64) < 0x0800_0000u64) by (bit_vector);
    assert((x & 0x07ff_ffffu64) == (x % 0x0800_0000u64)) by (bit_vector);
    assert((x & 0x03ff_ffffu64) == (x % 0x0400_0000u64)) by (bit_vector);
}

proof fn lemma_p1305_preserve_frame_after_loop(
    s4: SpecConcreteState, s_red: SpecConcreteState, s0: SpecConcreteState, ret_addr: u64, h_ptr: u64,
)
    requires
        spec_reg64(s0, REG_RSP) >= 120u64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_p1305_frame_ok(s4, s0, h_ptr, spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64)),
        spec_reg64(s_red, REG_RSP) == (spec_reg64(s0, REG_RSP) - 120u64) as u64,
        forall|addr: u64|
            !(((spec_reg64(s0, REG_RSP) - 120u64) as nat) <= (addr as nat) && (addr as nat) < ((spec_reg64(s0, REG_RSP) - 120u64) as nat) + 16)
            && !((((spec_reg64(s0, REG_RSP) - 120u64) + 0x20u64) as nat) <= (addr as nat) && (addr as nat) < (((spec_reg64(s0, REG_RSP) - 120u64) + 0x30u64) as nat))
                ==> s_red.mem[addr] == s4.mem[addr],
    ensures
        spec_read_u64_mem(s_red.mem, (spec_reg64(s_red, REG_RSP) + 0x10u64) as u64) == h_ptr,
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 16u64) as u64) == spec_reg64(s0, REG_RBP),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 24u64) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 32u64) as u64) == spec_reg64(s0, REG_RDI),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 40u64) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 48u64) as u64) == spec_reg64(s0, REG_R13),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 56u64) as u64) == spec_reg64(s0, REG_R14),
        spec_read_u64_mem(s_red.mem, (spec_reg64(s0, REG_RSP) - 64u64) as u64) == spec_reg64(s0, REG_R15),
        spec_read_u64_mem(s_red.mem, spec_reg64(s0, REG_RSP)) == spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 120u64) as u64;
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, (rsp0 - 8u64) as u64);
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, (rsp0 - 16u64) as u64);
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, (rsp0 - 24u64) as u64);
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, (rsp0 - 32u64) as u64);
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, (rsp0 - 40u64) as u64);
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, (rsp0 - 48u64) as u64);
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, (rsp0 - 56u64) as u64);
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, (rsp0 - 64u64) as u64);
    lemma_mem_read_u64_frame(s4.mem, s_red.mem, sb, 48, rsp0);
    lemma_mem_read_u64_frame(s0.mem, s4.mem, sb, 120, rsp0);
    assert(forall|i: int| 0 <= i < 8 ==> #[trigger] s_red.mem[((sb + 0x10u64) + i) as u64] == s4.mem[((sb + 0x10u64) + i) as u64]);
}

/// Full machine-code functional equivalence theorem for `uws_poly1305_blocks_fast_x86`.
#[verifier::rlimit(120)]
#[verifier::spinoff_prover]
pub proof fn theorem_uws_poly1305_blocks_fast_x86_equiv(
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
    data_len: nat,
    hibi: u64,
) -> (res: (SpecConcreteState, nat))
    requires
        spec_win64_entry(s0, code_base, ret_addr, 120),
        code_base as nat + POLY1305_CODE_LEN <= u64::MAX as nat + 1,
        exts.len() >= 100 * (data_len + 16) + 200,
        hibi <= 0x0100_0000u64,
        (spec_reg64(s0, REG_RSP) as nat) + 48 <= u64::MAX as nat + 1,
        spec_reg64(s0, REG_RSP) >= 120u64,
        spec_mem_range_readable(s0, (spec_reg64(s0, REG_RSP) + 40u64) as u64, 8),
        spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RSP) + 40u64) as u64) == hibi,
        spec_reg64(s0, REG_R9) == data_len as u64,
        (spec_reg64(s0, REG_RCX) as nat) + 40 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_RDX) as nat) + 40 <= u64::MAX as nat + 1,
        (spec_reg64(s0, REG_R8) as nat) + data_len <= u64::MAX as nat + 1,
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RCX), 40),
        spec_mem_range_writable(s0, spec_reg64(s0, REG_RCX), 40),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 40),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_R8), data_len),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 40, (spec_reg64(s0, REG_RSP) - 120u64) as u64, 168),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 40, (spec_reg64(s0, REG_RSP) - 120u64) as u64, 120),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), data_len, (spec_reg64(s0, REG_RSP) - 120u64) as u64, 120),
    ensures
        spec_exec_n(UWS_POLY1305_BLOCKS_FAST_X86_BYTES@, code_base, exts, s0, res.1) == Some(res.0),
        res.0.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, res.0),
        res.0.ymm == s0.ymm,
        spec_perms_eq(s0, res.0),
        ({
            let h0 = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RCX));
            let r = spec_read_u64_array_5(s0.mem, spec_reg64(s0, REG_RDX));
            let data = spec_read_bytes(s0.mem, spec_reg64(s0, REG_R8), data_len);
            let hf = spec_read_u64_array_5(res.0.mem, spec_reg64(s0, REG_RCX));
            let spec_h = spec_poly1305_blocks(h0@, r@, data, hibi);
            hf[0] < 0x0400_0000u64 && hf[1] < 0x0400_0000u64 && hf[2] < 0x0400_0000u64
                && hf[3] < 0x0400_0000u64 && hf[4] < 0x0400_0000u64
                && spec_poly1305_eval5(hf[0] as int, hf[1] as int, hf[2] as int, hf[3] as int, hf[4] as int) % (spec_poly1305_p() as int)
                    == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int) % (spec_poly1305_p() as int)
        }),
        forall|k: int| 0 <= k < 16 ==> #[trigger] res.0.mem[((spec_reg64(s0, REG_RSP) - 88u64) + k) as u64] == 0u8,
        forall|addr: u64|
            !((spec_reg64(s0, REG_RCX) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RCX) as nat) + 40)
            && !(((spec_reg64(s0, REG_RSP) - 120u64) as nat) <= (addr as nat) && (addr as nat) < (spec_reg64(s0, REG_RSP) as nat))
                ==> res.0.mem[addr] == s0.mem[addr],
{
    let code = UWS_POLY1305_BLOCKS_FAST_X86_BYTES@;
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 120u64) as u64;
    let h_ptr = spec_reg64(s0, REG_RCX);
    let r_ptr = spec_reg64(s0, REG_RDX);
    let d_ptr = spec_reg64(s0, REG_R8);
    let h0 = spec_read_u64_array_5(s0.mem, h_ptr);
    let r_arr = spec_read_u64_array_5(s0.mem, r_ptr);
    let data = spec_read_bytes(s0.mem, d_ptr, data_len);
    let h0_0 = h0[0]; let h0_1 = h0[1]; let h0_2 = h0[2]; let h0_3 = h0[3]; let h0_4 = h0[4];
    let r0_0 = r_arr[0]; let r0_1 = r_arr[1]; let r0_2 = r_arr[2]; let r0_3 = r_arr[3]; let r0_4 = r_arr[4];
    let hi0 = h0_0 & 0x07ff_ffffu64;
    let hi1 = h0_1 & 0x07ff_ffffu64;
    let hi2 = h0_2 & 0x07ff_ffffu64;
    let hi3 = h0_3 & 0x07ff_ffffu64;
    let hi4 = h0_4 & 0x07ff_ffffu64;
    let h_init = (hi0, hi1, hi2, hi3, hi4);
    lemma_mask26_27_eq_mod(h0_0);
    lemma_mask26_27_eq_mod(h0_1);
    lemma_mask26_27_eq_mod(h0_2);
    lemma_mask26_27_eq_mod(h0_3);
    lemma_mask26_27_eq_mod(h0_4);
    lemma_mask26_27_eq_mod(r0_0);
    lemma_mask26_27_eq_mod(r0_1);
    lemma_mask26_27_eq_mod(r0_2);
    lemma_mask26_27_eq_mod(r0_3);
    lemma_mask26_27_eq_mod(r0_4);
    assert(spec_poly1305_blocks(h0@, r_arr@, data, hibi) =~= {
        let fin = spec_poly1305_blocks_from(
            h_init, r_arr[0] & 0x03ff_ffffu64, r_arr[1] & 0x03ff_ffffu64,
            r_arr[2] & 0x03ff_ffffu64, r_arr[3] & 0x03ff_ffffu64, r_arr[4] & 0x03ff_ffffu64,
            data, hibi, 0,
        );
        seq![fin.0, fin.1, fin.2, fin.3, fin.4]
    }) by {
        reveal(spec_poly1305_blocks);
    };

    let s4 = lemma_p1305_setup(code, code_base, exts, s0, ret_addr, data_len, hibi);
    lemma_mem_range_readable_subrange(s4, sb, 120, sb, 48);
    lemma_mem_range_writable_subrange(s4, sb, 120, sb, 16);
    lemma_mem_range_writable_subrange(s4, sb, 120, (sb + 0x20u64) as u64, 16);
    let (s_red, n_loop) = if data_len >= 16 {
        lemma_p1305_main_loop(code, code_base, exts, 88, s4, d_ptr, data, 0, data_len, hibi, r_arr, h_init)
    } else if data_len > 0 {
        lemma_p1305_tail_path(code, code_base, exts, 88, s4, d_ptr, data, 0, data_len, hibi, r_arr, h_init)
    } else {
        (lemma_p1305_empty_path(code, code_base, exts, 88, s4), 2)
    };
    lemma_exec_seq(code, code_base, exts, 0, s0, s4, s_red, 88, n_loop);

    let fin = spec_poly1305_blocks_from(
        h_init, r_arr[0] & 0x03ff_ffffu64, r_arr[1] & 0x03ff_ffffu64,
        r_arr[2] & 0x03ff_ffffu64, r_arr[3] & 0x03ff_ffffu64, r_arr[4] & 0x03ff_ffffu64,
        data, hibi, 0,
    );
    lemma_p1305_preserve_frame_after_loop(s4, s_red, s0, ret_addr, h_ptr);
    lemma_mem_range_readable_subrange(s_red, sb, 120, (sb + 0x10u64) as u64, 8);
    lemma_mem_range_writable_subrange(s_red, sb, 120, (sb + 0x20u64) as u64, 16);
    assert(spec_mem_range_readable(s_red, (sb + 56u64) as u64, 72)) by {
        assert(((sb + 56u64) as nat) + 72 <= u64::MAX as nat + 1);
        assert forall|k: nat| k < 72 implies #[trigger] s_red.mem_readable[(((sb + 56u64) as nat) + k) as u64] by {
            if k < 64 {
                assert((((sb + 56u64) as nat) + k) as u64 == ((sb as nat) + (56 + k)) as u64);
                assert(s0.mem_readable[((sb as nat) + (56 + k)) as u64]);
            } else {
                assert((((sb + 56u64) as nat) + k) as u64 == ((rsp0 as nat) + (k - 64)) as u64);
                assert(s0.mem_readable[((rsp0 as nat) + (k - 64)) as u64]);
            }
        };
    };
    let i_fin = 88 + n_loop;
    let s_end = lemma_p1305_finish(code, code_base, exts, i_fin, s_red, s0, ret_addr, h_ptr, fin);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_red, s_end, i_fin, 54);
    (s_end, i_fin + 54)
}

} // verus!
