//! Verus machine-code functional-equivalence proof for `uws_poly1305_blocks_avx2`
//! (`1,415` bytes, `310` instructions, zero-secret-spill 4-way AVX2 Poly1305 kernel)
//! directly over `uws-x86-ct`.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::{
    lemma_decode_addsub_r64_imm8, lemma_decode_alu_rr64, lemma_decode_lea_r64_sib_x4,
    lemma_decode_mov_mr64_base_disp, lemma_decode_mov_ri32, lemma_decode_mov_rr64,
    lemma_decode_pop_r64, lemma_decode_push_r64, lemma_decode_ret, lemma_decode_shift_ri64,
    lemma_decode_xor_rr32, spec_modrm_byte,
};
use crate::exec_proof::{
    REG_R10, REG_R11, REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RSP,
    lemma_exec_one, lemma_exec_seq, lemma_exec_snoc, lemma_mem_eq_outside_mono,
    lemma_mem_eq_outside_trans, lemma_mem_eq_outside_write_u64, lemma_mem_range_readable_subrange,
    lemma_mem_range_writable_subrange, lemma_mem_read_u64_frame, lemma_read_write_mem64_disjoint,
    lemma_read_write_mem64_same, lemma_read_write_reg64_diff, lemma_step_alu_reg_dst,
    lemma_step_lea64, lemma_step_mov_mr64, lemma_step_mov_ri, lemma_step_mov_rr64,
    lemma_step_pop_reg, lemma_step_push_reg, lemma_step_ret, lemma_step_shift_imm64, spec_exec_n,
    spec_exec_n_from, spec_mem_bytes, spec_mem_eq_outside, spec_mem_range_readable,
    spec_mem_range_writable, spec_perms_eq, spec_ranges_disjoint, spec_read_u64_mem, spec_reg64,
    spec_step_bytes, spec_win64_entry, win64_callee_saved_gprs_eq, win64_callee_saved_xmm_eq,
    ymm_upper_zeroed, ymm_volatile_zeroed,
};
use crate::kernel_bytes::UWS_POLY1305_BLOCKS_AVX2_BYTES;
use crate::poly1305_avx2_math::*;
use crate::poly1305_math::lemma_poly1305_p_rels;
use crate::simd_exec_aead::*;
use uws_tls::aead::chacha20_poly1305::{
    lemma_poly1305_carry_4_04_04_0, spec_poly1305_blocks, spec_poly1305_blocks_from,
    spec_poly1305_eval5, spec_poly1305_p, spec_poly1305_r4_sched_wf, spec_poly1305_r_from_sched,
    spec_read_u64_le,
};
use uws_x86_ct::isa::decoder::{spec_decode_x86_64, spec_sext_u32_to_u64, spec_sext_u8_to_i64};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::*;

pub const POLY1305_AVX2_LEN: usize = 1415;

#[verifier::opaque]
pub open spec fn spec_is_poly1305_avx2_code(code: Seq<u8>) -> bool {
    code == UWS_POLY1305_BLOCKS_AVX2_BYTES@
}

proof fn lemma_reveal_poly_avx2_code(code: Seq<u8>)
    requires spec_is_poly1305_avx2_code(code),
    ensures code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
{
    reveal(spec_is_poly1305_avx2_code);
}

proof fn lemma_intro_poly_avx2_code(code: Seq<u8>)
    requires code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
    ensures spec_is_poly1305_avx2_code(code),
{
    reveal(spec_is_poly1305_avx2_code);
}

pub open spec fn spec_poly1305_avx2_steps(data_len: nat) -> nat {
    if data_len < 64 { 41 } else { 210 + 100 * ((data_len / 64) - 1) as nat }
}

pub open spec fn spec_mem_eq_outside2(
    m0: Map<u64, u8>, m1: Map<u64, u8>, a1: u64, n1: nat, a2: u64, n2: nat,
) -> bool {
    forall|a: u64|
        !((a1 as int) <= (a as int) && (a as int) < (a1 as int) + (n1 as int))
            && !((a2 as int) <= (a as int) && (a as int) < (a2 as int) + (n2 as int))
            ==> m1[a] == m0[a]
}

pub open spec fn spec_read_h5_mem(mem: Map<u64, u8>, addr: u64) -> Limb5 {
    (
        spec_read_u64_mem(mem, addr), spec_read_u64_mem(mem, (addr + 8u64) as u64),
        spec_read_u64_mem(mem, (addr + 16u64) as u64), spec_read_u64_mem(mem, (addr + 24u64) as u64),
        spec_read_u64_mem(mem, (addr + 32u64) as u64),
    )
}

pub open spec fn spec_ymms_5_lanes(s: SpecConcreteState, r0: u8, l0: Limb5, l1: Limb5, l2: Limb5, l3: Limb5) -> bool {
    spec_ymm_4q(s, r0, l0.0, l1.0, l2.0, l3.0)
        && spec_ymm_4q(s, (r0 + 1u8) as u8, l0.1, l1.1, l2.1, l3.1)
        && spec_ymm_4q(s, (r0 + 2u8) as u8, l0.2, l1.2, l2.2, l3.2)
        && spec_ymm_4q(s, (r0 + 3u8) as u8, l0.3, l1.3, l2.3, l3.3)
        && spec_ymm_4q(s, (r0 + 4u8) as u8, l0.4, l1.4, l2.4, l3.4)
}

#[verifier::opaque]
pub open spec fn spec_ymm_q(s: SpecConcreteState, r: u8, l: int) -> u64 {
    spec_ymm_q64(s, r, l)
}

pub open spec fn spec_ymm_4q_v(s: SpecConcreteState, r: u8, q0: u64, q1: u64, q2: u64, q3: u64) -> bool {
    spec_ymm_q(s, r, 0) == q0 && spec_ymm_q(s, r, 1) == q1
        && spec_ymm_q(s, r, 2) == q2 && spec_ymm_q(s, r, 3) == q3
}

pub open spec fn spec_ymms_5_v(s: SpecConcreteState, r0: u8, l0: Limb5, l1: Limb5, l2: Limb5, l3: Limb5) -> bool {
    spec_ymm_4q_v(s, r0, l0.0, l1.0, l2.0, l3.0)
        && spec_ymm_4q_v(s, (r0 + 1u8) as u8, l0.1, l1.1, l2.1, l3.1)
        && spec_ymm_4q_v(s, (r0 + 2u8) as u8, l0.2, l1.2, l2.2, l3.2)
        && spec_ymm_4q_v(s, (r0 + 3u8) as u8, l0.3, l1.3, l2.3, l3.3)
        && spec_ymm_4q_v(s, (r0 + 4u8) as u8, l0.4, l1.4, l2.4, l3.4)
}

proof fn lemma_ymm_q_same_ymm(s1: SpecConcreteState, s2: SpecConcreteState)
    requires s1.ymm == s2.ymm,
    ensures forall|r: u8, l: int| 0 <= l < 4 ==> #[trigger] spec_ymm_q(s2, r, l) == spec_ymm_q(s1, r, l),
{
    reveal(spec_ymm_q);
}

proof fn lemma_ymm_4q_to_v(s: SpecConcreteState, r: u8, q0: u64, q1: u64, q2: u64, q3: u64)
    requires spec_ymm_4q(s, r, q0, q1, q2, q3),
    ensures spec_ymm_4q_v(s, r, q0, q1, q2, q3),
{
    reveal(spec_ymm_q);
}

proof fn lemma_ymm_4q_from_v(s: SpecConcreteState, r: u8, q0: u64, q1: u64, q2: u64, q3: u64)
    requires spec_ymm_4q_v(s, r, q0, q1, q2, q3),
    ensures spec_ymm_4q(s, r, q0, q1, q2, q3),
{
    reveal(spec_ymm_q);
}

proof fn lemma_ymms_5_to_v(s: SpecConcreteState, r0: u8, l0: Limb5, l1: Limb5, l2: Limb5, l3: Limb5)
    requires spec_ymms_5_lanes(s, r0, l0, l1, l2, l3),
    ensures spec_ymms_5_v(s, r0, l0, l1, l2, l3),
{
    reveal(spec_ymm_q);
}

proof fn lemma_ymms_5_from_v(s: SpecConcreteState, r0: u8, l0: Limb5, l1: Limb5, l2: Limb5, l3: Limb5)
    requires spec_ymms_5_v(s, r0, l0, l1, l2, l3),
    ensures spec_ymms_5_lanes(s, r0, l0, l1, l2, l3),
{
    reveal(spec_ymm_q);
}

pub open spec fn spec_poly_avx2_frame_ok(s: SpecConcreteState, s0: SpecConcreteState, h_ptr: u64, sched_ptr: u64) -> bool {
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 168u64) as u64;
    &&& s.regs.len() == 128 && s.ymm.len() == 512 && spec_perms_eq(s0, s)
    &&& spec_reg64(s, REG_RSP) == sb && spec_reg64(s, REG_RCX) == h_ptr && spec_reg64(s, REG_RDX) == sched_ptr
    &&& spec_reg64(s, 3u8) == spec_reg64(s0, 3u8) && spec_reg64(s, 5u8) == spec_reg64(s0, 5u8)
    &&& spec_reg64(s, 7u8) == spec_reg64(s0, 7u8) && spec_reg64(s, 12u8) == spec_reg64(s0, 12u8)
    &&& spec_reg64(s, 13u8) == spec_reg64(s0, 13u8) && spec_reg64(s, 14u8) == spec_reg64(s0, 14u8)
    &&& spec_reg64(s, 15u8) == spec_reg64(s0, 15u8)
    &&& spec_read_u64_mem(s.mem, (rsp0 - 8u64) as u64) == spec_reg64(s0, REG_RSI)
    &&& (forall|i: int| 0 <= i < 10 ==> #[trigger] spec_mem_16(s.mem, (sb + (i * 16) as u64) as u64) == spec_xmm(s0, (6 + i) as u8))
    &&& spec_mem_eq_outside(s0.mem, s.mem, sb, 168nat)
}

// =========================================================================
// Trace chaining & 1-instruction helpers
// =========================================================================

proof fn lemma_exec_from_subrange(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, idx: nat, end: nat, s: SpecConcreteState, n: nat,
)
    requires idx + n <= end, end <= exts.len(),
    ensures spec_exec_n_from(code, base, exts, idx, s, n) == spec_exec_n(code, base, exts.subrange(idx as int, end as int), s, n),
    decreases n,
{
    if n > 0 {
        let sub = exts.subrange(idx as int, end as int);
        assert(sub[0] == exts[idx as int]);
        match spec_step_bytes(code, base, exts[idx as int], s) {
            Some(s1) => {
                lemma_exec_from_subrange(code, base, exts, idx + 1, end, s1, (n - 1) as nat);
                assert(sub.subrange(1, sub.len() as int) =~= exts.subrange((idx + 1) as int, end as int));
                lemma_exec_from_subrange(code, base, sub, 1, sub.len(), s1, (n - 1) as nat);
            }
            None => {}
        }
    }
}

proof fn lemma_chain1(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, s1: SpecConcreteState, s2: SpecConcreteState, n: nat,
)
    requires n < exts.len(), spec_exec_n(code, base, exts, s0, n) == Some(s1), spec_step_bytes(code, base, exts[n as int], s1) == Some(s2),
    ensures spec_exec_n(code, base, exts, s0, n + 1) == Some(s2),
{
    lemma_exec_snoc(code, base, exts, 0, s0, s1, s2, n);
}

proof fn lemma_chain_sub(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, s1: SpecConcreteState, s2: SpecConcreteState, n1: nat, n2: nat,
)
    requires
        n1 + n2 <= exts.len(),
        spec_exec_n(code, base, exts, s0, n1) == Some(s1),
        spec_exec_n(code, base, exts.subrange(n1 as int, (n1 + n2) as int), s1, n2) == Some(s2),
    ensures spec_exec_n(code, base, exts, s0, n1 + n2) == Some(s2),
{
    lemma_exec_from_subrange(code, base, exts, n1, n1 + n2, s1, n2);
    lemma_exec_seq(code, base, exts, 0, s0, s1, s2, n1, n2);
}

proof fn lemma_u64_shr26_and26(x: u64)
    ensures (x >> 26u64) as int == (x as int) / 0x0400_0000 && (x & 0x03ff_ffffu64) as int == (x as int) % 0x0400_0000,
{
    assert((x >> 26u64) == x / 0x0400_0000u64 && (x & 0x03ff_ffffu64) == x % 0x0400_0000u64) by (bit_vector);
}

proof fn lemma_mem_bytes_read_u64_eq(mem: Map<u64, u8>, base: u64, len: nat, data: Seq<u8>, off: int)
    requires
        (base as nat) + len <= 0x1_0000_0000_0000_0000nat,
        data == spec_mem_bytes(mem, base, len),
        0 <= off && off + 8 <= (len as int),
    ensures
        spec_read_u64_mem(mem, (base + off as u64) as u64) == spec_read_u64_le(data, off),
{
    assert(spec_read_u64_mem(mem, (base + off as u64) as u64) == spec_read_u64_le(data, off)) by {
        reveal(spec_read_u64_le);
    };
}

proof fn lemma_read_u32_le_4bytes(code: Seq<u8>, off: int, b0: u8, b1: u8, b2: u8, b3: u8, v: u32)
    requires
        0 <= off && off + 4 <= code.len(), code.len() <= usize::MAX as int,
        code[off] == b0 && code[off + 1] == b1 && code[off + 2] == b2 && code[off + 3] == b3,
        v == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)),
    ensures uws_x86_ct::isa::decoder::spec_read_u32_le(code, off) == Some((v, (off + 4) as usize)),
{
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_alu_rr(
    code: Seq<u8>, base: u64, ext: ExtStepInput, s: SpecConcreteState,
    op: SimdAluOp, op_b: u8, is_256: bool, dst: u8, src1: u8, src2: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128, s.ymm.len() == 512, dst < 16u8, src1 < 16u8, src2 < 16u8,
        (s.rip as int) >= (base as int), code.len() <= usize::MAX as int,
        (op == SimdAluOp::Vpaddq && op_b == 0xd4u8)
            || (op == SimdAluOp::Vpmuludq && op_b == 0xf4u8 && is_256)
            || (op == SimdAluOp::Vpand && op_b == 0xdbu8 && is_256)
            || (op == SimdAluOp::Vpor && op_b == 0xebu8 && is_256)
            || (op == SimdAluOp::Vpunpcklqdq && op_b == 0x6cu8 && is_256)
            || (op == SimdAluOp::Vpunpckhqdq && op_b == 0x6du8 && is_256),
        ({
            let off = (s.rip as int) - (base as int);
            if src2 < 8u8 {
                off + 4 <= code.len() && code[off] == 0xc5u8
                    && code[off + 1] == (((if dst < 8u8 { 0xf9u8 } else { 0x79u8 }) - (src1 * 8u8) as u8) + (if is_256 { 4u8 } else { 0u8 })) as u8
                    && code[off + 2] == op_b && code[off + 3] == spec_modrm_byte(3u8, dst, src2)
            } else {
                off + 5 <= code.len() && code[off] == 0xc4u8
                    && code[off + 1] == (if dst < 8u8 { 0xc1u8 } else { 0x41u8 })
                    && code[off + 2] == ((0x79u8 - (src1 * 8u8) as u8) + (if is_256 { 4u8 } else { 0u8 })) as u8
                    && code[off + 3] == op_b && code[off + 4] == spec_modrm_byte(3u8, dst, src2)
            }
        }),
    ensures
        spec_step_bytes(code, base, ext, s) == Some(s1),
        s1.regs == s.regs, s1.flags == s.flags, s1.mem == s.mem, s1.ymm.len() == 512, spec_perms_eq(s, s1),
        s1.rip == s.rip.wrapping_add(if src2 < 8u8 { 4u64 } else { 5u64 }),
        forall|r: u8| r < 16u8 && r != dst ==> #[trigger] spec_ymm(s1, r) == spec_ymm(s, r),
        op == SimdAluOp::Vpaddq ==> (
            spec_ymm_4q(s1, dst,
                spec_ymm_q64(s, src1, 0).wrapping_add(spec_ymm_q64(s, src2, 0)),
                spec_ymm_q64(s, src1, 1).wrapping_add(spec_ymm_q64(s, src2, 1)),
                if is_256 { spec_ymm_q64(s, src1, 2).wrapping_add(spec_ymm_q64(s, src2, 2)) } else { 0u64 },
                if is_256 { spec_ymm_q64(s, src1, 3).wrapping_add(spec_ymm_q64(s, src2, 3)) } else { 0u64 })
            && spec_ymm_4q(s1, dst,
                spec_ymm_q64(s, src2, 0).wrapping_add(spec_ymm_q64(s, src1, 0)),
                spec_ymm_q64(s, src2, 1).wrapping_add(spec_ymm_q64(s, src1, 1)),
                if is_256 { spec_ymm_q64(s, src2, 2).wrapping_add(spec_ymm_q64(s, src1, 2)) } else { 0u64 },
                if is_256 { spec_ymm_q64(s, src2, 3).wrapping_add(spec_ymm_q64(s, src1, 3)) } else { 0u64 })
        ),
        op == SimdAluOp::Vpmuludq ==> (
            spec_ymm_4q(s1, dst,
                (spec_ymm_q64(s, src2, 0) & 0xffff_ffffu64).wrapping_mul(spec_ymm_q64(s, src1, 0) & 0xffff_ffffu64),
                (spec_ymm_q64(s, src2, 1) & 0xffff_ffffu64).wrapping_mul(spec_ymm_q64(s, src1, 1) & 0xffff_ffffu64),
                (spec_ymm_q64(s, src2, 2) & 0xffff_ffffu64).wrapping_mul(spec_ymm_q64(s, src1, 2) & 0xffff_ffffu64),
                (spec_ymm_q64(s, src2, 3) & 0xffff_ffffu64).wrapping_mul(spec_ymm_q64(s, src1, 3) & 0xffff_ffffu64))
        ),
        op == SimdAluOp::Vpand ==> (
            spec_ymm_4q(s1, dst,
                spec_ymm_q64(s, src1, 0) & spec_ymm_q64(s, src2, 0),
                spec_ymm_q64(s, src1, 1) & spec_ymm_q64(s, src2, 1),
                spec_ymm_q64(s, src1, 2) & spec_ymm_q64(s, src2, 2),
                spec_ymm_q64(s, src1, 3) & spec_ymm_q64(s, src2, 3))
            && spec_ymm_4q(s1, dst,
                spec_ymm_q64(s, src2, 0) & spec_ymm_q64(s, src1, 0),
                spec_ymm_q64(s, src2, 1) & spec_ymm_q64(s, src1, 1),
                spec_ymm_q64(s, src2, 2) & spec_ymm_q64(s, src1, 2),
                spec_ymm_q64(s, src2, 3) & spec_ymm_q64(s, src1, 3))
        ),
        op == SimdAluOp::Vpor ==> spec_ymm_4q(s1, dst,
            spec_ymm_q64(s, src1, 0) | spec_ymm_q64(s, src2, 0),
            spec_ymm_q64(s, src1, 1) | spec_ymm_q64(s, src2, 1),
            spec_ymm_q64(s, src1, 2) | spec_ymm_q64(s, src2, 2),
            spec_ymm_q64(s, src1, 3) | spec_ymm_q64(s, src2, 3)),
        op == SimdAluOp::Vpunpcklqdq ==> spec_ymm_4q(s1, dst,
            spec_ymm_q64(s, src1, 0), spec_ymm_q64(s, src2, 0),
            spec_ymm_q64(s, src1, 2), spec_ymm_q64(s, src2, 2)),
        op == SimdAluOp::Vpunpckhqdq ==> spec_ymm_4q(s1, dst,
            spec_ymm_q64(s, src1, 1), spec_ymm_q64(s, src2, 1),
            spec_ymm_q64(s, src1, 3), spec_ymm_q64(s, src2, 3)),
{
    let off = (s.rip as int) - (base as int);
    let ilen: usize = if src2 < 8u8 { 4usize } else { 5usize };
    if src2 < 8u8 {
        let b1 = code[off + 1];
        assert(b1 == ((if dst >= 8u8 { 0x01u8 } else { 0x81u8 }) | ((src1 ^ 0x0fu8) << 3u8) | (if is_256 { 0x04u8 } else { 0u8 }))) by (bit_vector)
            requires dst < 16u8, src1 < 16u8,
                b1 == (((if dst < 8u8 { 0xf9u8 } else { 0x79u8 }) - (src1 * 8u8) as u8) + (if is_256 { 4u8 } else { 0u8 })) as u8;
        lemma_decode_vex2_bin_rr(code, off, s.rip, op_b, op, is_256, dst, src1, src2);
    } else {
        let b1 = code[off + 1]; let b2 = code[off + 2];
        assert((b1 & 0x1fu8) == 1u8 && ((b1 & 0x80u8) == 0u8) == (dst >= 8u8) && ((b1 & 0x40u8) == 0u8) == false && ((b1 & 0x20u8) == 0u8) == true) by (bit_vector)
            requires dst < 16u8, b1 == (if dst < 8u8 { 0xc1u8 } else { 0x41u8 });
        assert((b2 & 0x03u8) == 1u8 && ((b2 & 0x04u8) != 0u8) == is_256 && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == src1) by (bit_vector)
            requires src1 < 16u8, b2 == ((0x79u8 - (src1 * 8u8) as u8) + (if is_256 { 4u8 } else { 0u8 })) as u8;
        lemma_decode_vex3_bin_rr(code, off, s.rip, b1, b2, op_b, op, is_256, dst, src1, src2);
    }
    let s1 = lemma_step_simd_bin_rr(code, base, ext, s, ilen, op, is_256, dst, src1, src2);
    let a = spec_ymm(s, src1); let b = spec_ymm(s, src2);
    let out = spec_zero_upper_32(spec_eval_simd_bin(op, a, b), is_256);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_ymm(s1, r) == spec_ymm(s, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    };
    match op {
        SimdAluOp::Vpaddq => {
            lemma_vpaddq_q64_lanes(a, b, is_256);
            assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_seq_q64(a, l).wrapping_add(spec_seq_q64(b, l)) == spec_seq_q64(b, l).wrapping_add(spec_seq_q64(a, l)) by {
                let x = spec_seq_q64(a, l); let y = spec_seq_q64(b, l);
                assert(x.wrapping_add(y) == y.wrapping_add(x)) by (bit_vector);
            };
        }
        SimdAluOp::Vpmuludq => {
            lemma_vpmuludq_q64_lanes(a, b);
            assert forall|l: int| 0 <= l < 4 implies
                (#[trigger] spec_seq_q64(a, l) & 0xffff_ffffu64).wrapping_mul(spec_seq_q64(b, l) & 0xffff_ffffu64)
                    == (spec_seq_q64(b, l) & 0xffff_ffffu64).wrapping_mul(spec_seq_q64(a, l) & 0xffff_ffffu64)
            by {
                let x = spec_seq_q64(a, l) & 0xffff_ffffu64; let y = spec_seq_q64(b, l) & 0xffff_ffffu64;
                assert(x.wrapping_mul(y) == y.wrapping_mul(x)) by (bit_vector);
            };
        }
        SimdAluOp::Vpand => {
            lemma_vpand_vpor_q64_lanes(op, a, b);
            assert forall|l: int| 0 <= l < 4 implies (#[trigger] spec_seq_q64(a, l) & spec_seq_q64(b, l)) == (spec_seq_q64(b, l) & spec_seq_q64(a, l)) by {
                let x = spec_seq_q64(a, l); let y = spec_seq_q64(b, l);
                assert((x & y) == (y & x)) by (bit_vector);
            };
        }
        SimdAluOp::Vpor => { lemma_vpand_vpor_q64_lanes(op, a, b); }
        _ => { lemma_vpunpck_q64_lanes(op, a, b); }
    }
    s1
}

proof fn step_shift_q64(
    code: Seq<u8>, base: u64, ext: ExtStepInput, s: SpecConcreteState,
    op: SimdShiftImmOp, dst: u8, src: u8, imm: u8,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128, s.ymm.len() == 512, dst < 16u8, src < 16u8, imm < 64u8,
        matches!(op, SimdShiftImmOp::Vpsrlq | SimdShiftImmOp::Vpsllq),
        (s.rip as int) >= (base as int), code.len() <= usize::MAX as int,
        ({
            let off = (s.rip as int) - (base as int);
            let ext_f: u8 = if matches!(op, SimdShiftImmOp::Vpsrlq) { 2u8 } else { 6u8 };
            if src < 8u8 {
                off + 5 <= code.len() && code[off] == 0xc5u8
                    && code[off + 1] == (0xfdu8 - (dst * 8u8) as u8) as u8
                    && code[off + 2] == 0x73u8 && code[off + 3] == spec_modrm_byte(3u8, ext_f, src) && code[off + 4] == imm
            } else {
                off + 6 <= code.len() && code[off] == 0xc4u8 && code[off + 1] == 0xc1u8
                    && code[off + 2] == (0x7du8 - (dst * 8u8) as u8) as u8
                    && code[off + 3] == 0x73u8 && code[off + 4] == spec_modrm_byte(3u8, ext_f, src) && code[off + 5] == imm
            }
        }),
    ensures
        spec_step_bytes(code, base, ext, s) == Some(s1),
        s1.regs == s.regs, s1.flags == s.flags, s1.mem == s.mem, s1.ymm.len() == 512, spec_perms_eq(s, s1),
        s1.rip == s.rip.wrapping_add(if src < 8u8 { 5u64 } else { 6u64 }),
        forall|r: u8| r < 16u8 && r != dst ==> #[trigger] spec_ymm(s1, r) == spec_ymm(s, r),
        spec_ymm_4q(s1, dst,
            if matches!(op, SimdShiftImmOp::Vpsrlq) { spec_ymm_q64(s, src, 0) >> (imm as u64) } else { spec_ymm_q64(s, src, 0) << (imm as u64) },
            if matches!(op, SimdShiftImmOp::Vpsrlq) { spec_ymm_q64(s, src, 1) >> (imm as u64) } else { spec_ymm_q64(s, src, 1) << (imm as u64) },
            if matches!(op, SimdShiftImmOp::Vpsrlq) { spec_ymm_q64(s, src, 2) >> (imm as u64) } else { spec_ymm_q64(s, src, 2) << (imm as u64) },
            if matches!(op, SimdShiftImmOp::Vpsrlq) { spec_ymm_q64(s, src, 3) >> (imm as u64) } else { spec_ymm_q64(s, src, 3) << (imm as u64) }),
{
    let off = (s.rip as int) - (base as int);
    let ext_f: u8 = if matches!(op, SimdShiftImmOp::Vpsrlq) { 2u8 } else { 6u8 };
    let ilen: usize = if src < 8u8 { 5usize } else { 6usize };
    if src < 8u8 {
        let b1 = code[off + 1];
        assert(b1 == (0x81u8 | ((dst ^ 0x0fu8) << 3u8) | 0x04u8)) by (bit_vector)
            requires dst < 16u8, b1 == (0xfdu8 - (dst * 8u8) as u8) as u8;
        lemma_decode_vex2_shift_imm(code, off, s.rip, 0x73u8, ext_f, op, true, dst, src, imm);
    } else {
        let b2 = code[off + 2];
        assert((0xc1u8 & 0x1fu8) == 1u8 && ((0xc1u8 & 0x80u8) == 0u8) == false && ((0xc1u8 & 0x40u8) == 0u8) == false && ((0xc1u8 & 0x20u8) == 0u8) == true) by (bit_vector);
        assert((b2 & 0x03u8) == 1u8 && ((b2 & 0x04u8) != 0u8) == true && (((b2 ^ 0xffu8) >> 3u8) & 0x0fu8) == dst) by (bit_vector)
            requires dst < 16u8, b2 == (0x7du8 - (dst * 8u8) as u8) as u8;
        lemma_decode_vex3_shift_imm(code, off, s.rip, 0xc1u8, b2, 0x73u8, ext_f, op, true, dst, src, imm);
    }
    let s1 = lemma_step_simd_shift_imm(code, base, ext, s, ilen, op, true, dst, src, imm);
    let out = spec_zero_upper_32(spec_eval_simd_shift_imm(op, spec_ymm(s, src), imm), true);
    lemma_read_write_ymm_same(s.ymm, dst, out);
    lemma_simd_shift_q64_lanes(op, spec_ymm(s, src), imm);
    assert forall|r: u8| r < 16u8 && r != dst implies spec_ymm(s1, r) == spec_ymm(s, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, out);
    };
    s1
}

proof fn step_vmovdqu_load_256(
    code: Seq<u8>, base: u64, ext: ExtStepInput, s: SpecConcreteState,
    dst: u8, breg: u8, disp_kind: u8, d32: u32, ea: u64,
) -> (s1: SpecConcreteState)
    requires
        s.regs.len() == 128, s.ymm.len() == 512, 8u8 <= dst && dst < 16u8,
        (breg == REG_RDX || breg == REG_R8), disp_kind <= 2u8, breg < 8u8 || disp_kind <= 1u8,
        disp_kind != 1u8 || d32 < 128u32, disp_kind != 2u8 || d32 < 0x1_0000u32,
        ea == spec_reg64(s, breg).wrapping_add(if disp_kind == 0u8 { 0u64 } else { d32 as u64 }),
        (ea as nat) + 32nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, ea, 32nat),
        (s.rip as int) >= (base as int), code.len() <= usize::MAX as int,
        ({
            let off = (s.rip as int) - (base as int);
            let dlen: int = if disp_kind == 0u8 { 0 } else if disp_kind == 1u8 { 1 } else { 4 };
            if breg < 8u8 {
                off + 4 + dlen <= code.len() && code[off] == 0xc5u8 && code[off + 1] == 0x7eu8
                    && code[off + 2] == 0x6fu8 && code[off + 3] == spec_modrm_byte(disp_kind, dst, breg)
                    && (disp_kind != 1u8 || code[off + 4] == d32 as u8)
                    && (disp_kind != 2u8 || (code[off + 4] == (d32 % 256u32) as u8 && code[off + 5] == (d32 / 256u32) as u8 && code[off + 6] == 0u8 && code[off + 7] == 0u8))
            } else {
                off + 5 + dlen <= code.len() && code[off] == 0xc4u8 && code[off + 1] == 0x41u8 && code[off + 2] == 0x7eu8
                    && code[off + 3] == 0x6fu8 && code[off + 4] == spec_modrm_byte(disp_kind, dst, breg)
                    && (disp_kind != 1u8 || code[off + 5] == d32 as u8)
            }
        }),
    ensures
        spec_step_bytes(code, base, ext, s) == Some(s1),
        s1.regs == s.regs, s1.flags == s.flags, s1.mem == s.mem, s1.ymm.len() == 512, spec_perms_eq(s, s1),
        s1.rip == s.rip.wrapping_add(((if breg < 8u8 { 4int } else { 5int }) + (if disp_kind == 0u8 { 0int } else if disp_kind == 1u8 { 1int } else { 4int })) as u64),
        forall|r: u8| r < 16u8 && r != dst ==> #[trigger] spec_ymm(s1, r) == spec_ymm(s, r),
        spec_ymm_4q(s1, dst,
            spec_read_u64_mem(s.mem, ea), spec_read_u64_mem(s.mem, (ea + 8u64) as u64),
            spec_read_u64_mem(s.mem, (ea + 16u64) as u64), spec_read_u64_mem(s.mem, (ea + 24u64) as u64)),
{
    let off = (s.rip as int) - (base as int);
    let dlen: int = if disp_kind == 0u8 { 0 } else if disp_kind == 1u8 { 1 } else { 4 };
    let ilen: usize = ((if breg < 8u8 { 4int } else { 5int }) + dlen) as usize;
    let disp: i64 = if disp_kind == 0u8 { 0i64 } else { d32 as i64 };
    if disp_kind == 1u8 { assert(spec_sext_u8_to_i64(d32 as u8) == d32 as i64) by (bit_vector) requires d32 < 128u32; }
    if disp_kind == 2u8 {
        assert((d32 & 0xffu32) == d32 % 256u32 && ((d32 >> 8u32) & 0xffu32) == d32 / 256u32
            && ((d32 >> 16u32) & 0xffu32) == 0u32 && ((d32 >> 24u32) & 0xffu32) == 0u32) by (bit_vector) requires d32 < 0x1_0000u32;
        lemma_sext_u32_small_eq(d32);
    }
    if breg < 8u8 {
        assert((0x7au8 | 0x04u8) == 0x7eu8) by (bit_vector);
        lemma_decode_vex2_vmovdqu_load_base(code, off, s.rip, true, dst, breg, disp_kind, d32);
    } else {
        assert((0x41u8 & 0x1fu8) == 1u8 && ((0x41u8 & 0x80u8) == 0u8) == true && ((0x41u8 & 0x20u8) == 0u8) == true) by (bit_vector);
        assert((0x7eu8 & 0x03u8) == 2u8 && ((0x7eu8 & 0x04u8) != 0u8) == true && (((0x7eu8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8) by (bit_vector);
        lemma_decode_vex3_vmovdqu_base(code, off, s.rip, false, 0x41u8, 0x7eu8, true, dst, breg, disp_kind, d32);
    }
    let s1 = lemma_step_vmovdqu_load(code, base, ext, s, ilen, true, dst, breg, disp, ea);
    let m32 = Seq::new(32, |i: int| if i < 32 { s.mem[(ea as int + i) as u64] } else { 0u8 });
    lemma_read_write_ymm_same(s.ymm, dst, m32);
    assert(m32 =~= spec_mem_32(s.mem, ea));
    assert forall|r: u8| r < 16u8 && r != dst implies spec_ymm(s1, r) == spec_ymm(s, r) by {
        lemma_read_write_ymm_diff(s.ymm, dst, r, m32);
    };
    s1
}

// =========================================================================
// Phase 1: Prologue (off 0..83, 14 steps) & Phase 2: Epilogue (off 1296..1415, 27 steps)
// =========================================================================

#[verifier::spinoff_prover]
proof fn step_save_xmms(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, cur: SpecConcreteState, k: int,
) -> (s_end: SpecConcreteState)
    requires
        0 <= k <= 10, code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_win64_entry(s0, base, spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)), 168nat),
        exts.len() >= 12,
        spec_mem_range_writable_ns(s0, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        spec_exec_n(code, base, exts, s0, (2 + k) as nat) == Some(cur),
        cur.regs.len() == 128, cur.ymm == s0.ymm, spec_perms_eq(s0, cur),
        spec_reg64(cur, REG_RSP) == (spec_reg64(s0, REG_RSP) - 168u64) as u64,
        cur.rip == (base + (if k == 0 { 8int } else if k <= 8 { 7 + k * 6 } else { 55 + (k - 8) * 9 }) as u64) as u64,
        spec_mem_eq_outside(s0.mem, cur.mem, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168),
        spec_read_u64_mem(cur.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RSI),
        forall|j: int| 0 <= j < k ==> #[trigger] spec_mem_16(cur.mem, ((spec_reg64(s0, REG_RSP) - 168u64) + (j * 16) as u64) as u64) == spec_xmm(s0, (6 + j) as u8),
    ensures
        spec_exec_n(code, base, exts, s0, 12) == Some(s_end),
        s_end.regs == cur.regs, s_end.flags == cur.flags, s_end.ymm == s0.ymm, spec_perms_eq(s0, s_end),
        s_end.rip == (base + 73u64) as u64,
        spec_mem_eq_outside(s0.mem, s_end.mem, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168),
        spec_read_u64_mem(s_end.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RSI),
        forall|j: int| 0 <= j < 10 ==> #[trigger] spec_mem_16(s_end.mem, ((spec_reg64(s0, REG_RSP) - 168u64) + (j * 16) as u64) as u64) == spec_xmm(s0, (6 + j) as u8),
    decreases 10 - k,
{
    if k == 10 {
        cur
    } else {
        let rsp0 = spec_reg64(s0, REG_RSP);
        let sb = (rsp0 - 168u64) as u64;
        let rsp1 = (rsp0 - 8u64) as u64;
        let off: int = if k == 0 { 8int } else if k <= 8 { 7 + k * 6 } else { 55 + (k - 8) * 9 };
        let r = (6 + k) as u8;
        let disp = (k * 16) as u32;
        let dk: u8 = if k == 0 { 0u8 } else if k < 8 { 1u8 } else { 2u8 };
        let ilen: usize = if dk == 0u8 { 5usize } else if dk == 1u8 { 6usize } else { 9usize };
        let ea = (sb + disp as u64) as u64;
        lemma_mem_range_no_sink_subrange(cur, sb, 168, ea, 16);
        lemma_mem_range_writable_subrange(cur, sb, 168, ea, 16);
        if dk == 1u8 { assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector) requires disp < 128u32; }
        if dk == 2u8 {
            lemma_sext_u32_small_eq(disp);
            assert((disp & 0xffu32) == disp && ((disp >> 8u32) & 0xffu32) == 0u32 && ((disp >> 16u32) & 0xffu32) == 0u32 && ((disp >> 24u32) & 0xffu32) == 0u32) by (bit_vector) requires disp == 128u32 || disp == 144u32;
        }
        assert((0x7au8 | 0u8) == 0x7au8 && (0xfau8 | 0u8) == 0xfau8) by (bit_vector);
        assert(code[off] == 0xc5u8 && code[off + 1] == (if r >= 8u8 { 0x7au8 } else { 0xfau8 })
            && code[off + 2] == 0x7fu8 && code[off + 3] == spec_modrm_byte(dk, r, 4u8) && code[off + 4] == 0x24u8
            && (dk != 1u8 || code[off + 5] == disp as u8)
            && (dk != 2u8 || (code[off + 5] == disp as u8 && code[off + 6] == 0u8 && code[off + 7] == 0u8 && code[off + 8] == 0u8))) by {
            if k == 0 { assert(code[8] == 0xc5u8 && code[9] == 0xfau8 && code[10] == 0x7fu8 && code[11] == 0x34u8 && code[12] == 0x24u8); }
            else if k == 1 { assert(code[13] == 0xc5u8 && code[14] == 0xfau8 && code[15] == 0x7fu8 && code[16] == 0x7cu8 && code[17] == 0x24u8 && code[18] == 0x10u8); }
            else if k == 2 { assert(code[19] == 0xc5u8 && code[20] == 0x7au8 && code[21] == 0x7fu8 && code[22] == 0x44u8 && code[23] == 0x24u8 && code[24] == 0x20u8); }
            else if k == 3 { assert(code[25] == 0xc5u8 && code[26] == 0x7au8 && code[27] == 0x7fu8 && code[28] == 0x4cu8 && code[29] == 0x24u8 && code[30] == 0x30u8); }
            else if k == 4 { assert(code[31] == 0xc5u8 && code[32] == 0x7au8 && code[33] == 0x7fu8 && code[34] == 0x54u8 && code[35] == 0x24u8 && code[36] == 0x40u8); }
            else if k == 5 { assert(code[37] == 0xc5u8 && code[38] == 0x7au8 && code[39] == 0x7fu8 && code[40] == 0x5cu8 && code[41] == 0x24u8 && code[42] == 0x50u8); }
            else if k == 6 { assert(code[43] == 0xc5u8 && code[44] == 0x7au8 && code[45] == 0x7fu8 && code[46] == 0x64u8 && code[47] == 0x24u8 && code[48] == 0x60u8); }
            else if k == 7 { assert(code[49] == 0xc5u8 && code[50] == 0x7au8 && code[51] == 0x7fu8 && code[52] == 0x6cu8 && code[53] == 0x24u8 && code[54] == 0x70u8); }
            else if k == 8 { assert(code[55] == 0xc5u8 && code[56] == 0x7au8 && code[57] == 0x7fu8 && code[58] == 0xb4u8 && code[59] == 0x24u8 && code[60] == 0x80u8 && code[61] == 0u8 && code[62] == 0u8 && code[63] == 0u8); }
            else { assert(code[64] == 0xc5u8 && code[65] == 0x7au8 && code[66] == 0x7fu8 && code[67] == 0xbcu8 && code[68] == 0x24u8 && code[69] == 0x90u8 && code[70] == 0u8 && code[71] == 0u8 && code[72] == 0u8); }
        };
        lemma_decode_vex2_vmovdqu_store_rsp(code, off, cur.rip, false, r, dk, disp);
        let nxt = lemma_step_vmovdqu_store(code, base, exts[2 + k], cur, ilen, false, REG_RSP, disp as i64, r, ea);
        lemma_chain1(code, base, exts, s0, cur, nxt, (2 + k) as nat);
        lemma_mem_eq_outside_mono(cur.mem, nxt.mem, ea, 16, sb, 168);
        lemma_mem_eq_outside_trans(s0.mem, cur.mem, nxt.mem, sb, 168);
        lemma_mem_read_u64_frame(cur.mem, nxt.mem, ea, 16, rsp1);
        assert forall|j: int| 0 <= j < (k + 1) implies #[trigger] spec_mem_16(nxt.mem, (sb + (j * 16) as u64) as u64) == spec_xmm(s0, (6 + j) as u8) by {
            if j == k {
                assert(spec_mem_16(nxt.mem, ea) =~= spec_xmm(s0, r));
            } else {
                let ej = (sb + (j * 16) as u64) as u64;
                lemma_mem_bytes_eq_of_outside(cur.mem, nxt.mem, ea, 16, ej, 16);
                assert(spec_mem_16(nxt.mem, ej) =~= spec_mem_16(cur.mem, ej));
            }
        };
        step_save_xmms(code, base, exts, s0, nxt, k + 1)
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_prologue(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
    h_ptr: u64, sched_ptr: u64, data_ptr: u64, data_len: u64,
) -> (s1: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_win64_entry(s0, base, spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)), 168nat),
        exts.len() >= 14,
        spec_reg64(s0, REG_RCX) == h_ptr, spec_reg64(s0, REG_RDX) == sched_ptr,
        spec_reg64(s0, REG_R8) == data_ptr, spec_reg64(s0, REG_R9) == data_len,
        spec_mem_range_writable_ns(s0, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
    ensures
        spec_exec_n(code, base, exts, s0, 14) == Some(s1),
        spec_poly_avx2_frame_ok(s1, s0, h_ptr, sched_ptr),
        spec_reg64(s1, REG_R8) == data_ptr, spec_reg64(s1, REG_R9) == data_len,
        s1.ymm == s0.ymm,
        s1.rip == (if data_len < 64u64 { (base + 1296u64) as u64 } else { (base + 83u64) as u64 }),
{
    lemma_reveal_poly_avx2_code(code);
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 168u64) as u64;
    let rsp1 = (rsp0 - 8u64) as u64;
    lemma_mem_range_writable_subrange(s0, sb, 168, rsp1, 8);
    lemma_decode_push_r64(code, 0, base, REG_RSI);
    let s1 = lemma_step_push_reg(code, base, exts[0], s0, 1usize, REG_RSI);
    lemma_exec_one(code, base, exts, 0, s0, s1);
    lemma_mem_eq_outside_write_u64(s0.mem, rsp1, spec_reg64(s0, REG_RSI), sb, 168);
    lemma_read_write_mem64_same(s0.mem, rsp1, spec_reg64(s0, REG_RSI));
    assert((160u32 & 0xffu32) == 0xa0u32 && ((160u32 >> 8u32) & 0xffu32) == 0u32 && ((160u32 >> 16u32) & 0xffu32) == 0u32 && ((160u32 >> 24u32) & 0xffu32) == 0u32) by (bit_vector);
    let s2 = lemma_decode_step_addsub_rsp_imm32(code, base, 1, exts[1], s1, true, 160u32);
    lemma_chain1(code, base, exts, s0, s1, s2, 1);
    let cur = step_save_xmms(code, base, exts, s0, s2, 0);
    let s13 = lemma_decode_step_cmp_r64_imm(code, base, 73, exts[12], cur, REG_R9, 64u32, false);
    lemma_chain1(code, base, exts, s0, cur, s13, 12);
    assert(spec_eval_cond(s13.flags, 2u8) == s13.flags.cf) by {
        reveal(spec_eval_cond);
        assert((2u8 & 0xfu8) == 2u8) by (bit_vector);
    };
    assert((0x80u8 | 2u8) == 0x82u8 && (0x4bdu32 & 0xffu32) == 0xbdu32 && ((0x4bdu32 >> 8u32) & 0xffu32) == 0x04u32
        && ((0x4bdu32 >> 16u32) & 0xffu32) == 0u32 && ((0x4bdu32 >> 24u32) & 0xffu32) == 0u32
        && spec_sext_u32_to_u64(0x4bdu32) == 1213u64) by (bit_vector);
    assert(base.wrapping_add(77u64).wrapping_add(6u64).wrapping_add(1213u64) == base.wrapping_add(1296u64)) by (bit_vector);
    let s14 = lemma_decode_step_jcc(code, base, 77, exts[13], s13, 2u8, true, 0x4bdu32, 1296, data_len < 64u64);
    lemma_chain1(code, base, exts, s0, s13, s14, 13);
    s14
}

#[verifier::spinoff_prover]
proof fn step_restore_xmms(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, se: SpecConcreteState, cur: SpecConcreteState, k: int,
) -> (s_end: SpecConcreteState)
    requires
        0 <= k <= 10, code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_win64_entry(s0, base, spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)), 168nat),
        exts.len() >= 10, se.regs.len() == 128,
        spec_reg64(se, REG_RSP) == (spec_reg64(s0, REG_RSP) - 168u64) as u64,
        forall|i: int| 0 <= i < 10 ==> #[trigger] spec_mem_16(se.mem, ((spec_reg64(s0, REG_RSP) - 168u64) + (i * 16) as u64) as u64) == spec_xmm(s0, (6 + i) as u8),
        spec_exec_n(code, base, exts, se, k as nat) == Some(cur),
        cur.regs == se.regs, cur.mem == se.mem, cur.ymm.len() == 512, spec_perms_eq(s0, cur),
        cur.rip == (base + (if k == 0 { 1296int } else if k <= 8 { 1295 + k * 6 } else { 1343 + (k - 8) * 9 }) as u64) as u64,
        forall|j: int| 0 <= j < k ==> #[trigger] spec_ymm(cur, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)),
    ensures
        spec_exec_n(code, base, exts, se, 10) == Some(s_end),
        s_end.regs == se.regs, s_end.mem == se.mem, s_end.ymm.len() == 512, spec_perms_eq(s0, s_end),
        s_end.rip == (base + 1361u64) as u64,
        forall|j: int| 0 <= j < 10 ==> #[trigger] spec_ymm(s_end, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)),
    decreases 10 - k,
{
    if k == 10 {
        cur
    } else {
        let sb = (spec_reg64(s0, REG_RSP) - 168u64) as u64;
        let off: int = if k == 0 { 1296int } else if k <= 8 { 1295 + k * 6 } else { 1343 + (k - 8) * 9 };
        let r = (6 + k) as u8; let disp = (k * 16) as u32;
        let dk: u8 = if k == 0 { 0u8 } else if k < 8 { 1u8 } else { 2u8 };
        let ilen: usize = if dk == 0u8 { 5usize } else if dk == 1u8 { 6usize } else { 9usize };
        let ea = (sb + disp as u64) as u64;
        lemma_mem_range_readable_subrange(cur, sb, 168, ea, 16);
        if dk == 1u8 { assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector) requires disp < 128u32; }
        if dk == 2u8 {
            lemma_sext_u32_small_eq(disp);
            assert((disp & 0xffu32) == disp && ((disp >> 8u32) & 0xffu32) == 0u32 && ((disp >> 16u32) & 0xffu32) == 0u32 && ((disp >> 24u32) & 0xffu32) == 0u32) by (bit_vector) requires disp == 128u32 || disp == 144u32;
        }
        assert((0x7au8 | 0u8) == 0x7au8 && (0xfau8 | 0u8) == 0xfau8) by (bit_vector);
        assert(code[off] == 0xc5u8 && code[off + 1] == (if r >= 8u8 { 0x7au8 } else { 0xfau8 })
            && code[off + 2] == 0x6fu8 && code[off + 3] == spec_modrm_byte(dk, r, 4u8) && code[off + 4] == 0x24u8
            && (dk != 1u8 || code[off + 5] == disp as u8)
            && (dk != 2u8 || (code[off + 5] == disp as u8 && code[off + 6] == 0u8 && code[off + 7] == 0u8 && code[off + 8] == 0u8))) by {
            if k == 0 { assert(code[1296] == 0xc5u8 && code[1297] == 0xfau8 && code[1298] == 0x6fu8 && code[1299] == 0x34u8 && code[1300] == 0x24u8); }
            else if k == 1 { assert(code[1301] == 0xc5u8 && code[1302] == 0xfau8 && code[1303] == 0x6fu8 && code[1304] == 0x7cu8 && code[1305] == 0x24u8 && code[1306] == 0x10u8); }
            else if k == 2 { assert(code[1307] == 0xc5u8 && code[1308] == 0x7au8 && code[1309] == 0x6fu8 && code[1310] == 0x44u8 && code[1311] == 0x24u8 && code[1312] == 0x20u8); }
            else if k == 3 { assert(code[1313] == 0xc5u8 && code[1314] == 0x7au8 && code[1315] == 0x6fu8 && code[1316] == 0x4cu8 && code[1317] == 0x24u8 && code[1318] == 0x30u8); }
            else if k == 4 { assert(code[1319] == 0xc5u8 && code[1320] == 0x7au8 && code[1321] == 0x6fu8 && code[1322] == 0x54u8 && code[1323] == 0x24u8 && code[1324] == 0x40u8); }
            else if k == 5 { assert(code[1325] == 0xc5u8 && code[1326] == 0x7au8 && code[1327] == 0x6fu8 && code[1328] == 0x5cu8 && code[1329] == 0x24u8 && code[1330] == 0x50u8); }
            else if k == 6 { assert(code[1331] == 0xc5u8 && code[1332] == 0x7au8 && code[1333] == 0x6fu8 && code[1334] == 0x64u8 && code[1335] == 0x24u8 && code[1336] == 0x60u8); }
            else if k == 7 { assert(code[1337] == 0xc5u8 && code[1338] == 0x7au8 && code[1339] == 0x6fu8 && code[1340] == 0x6cu8 && code[1341] == 0x24u8 && code[1342] == 0x70u8); }
            else if k == 8 { assert(code[1343] == 0xc5u8 && code[1344] == 0x7au8 && code[1345] == 0x6fu8 && code[1346] == 0xb4u8 && code[1347] == 0x24u8 && code[1348] == 0x80u8 && code[1349] == 0u8 && code[1350] == 0u8 && code[1351] == 0u8); }
            else { assert(code[1352] == 0xc5u8 && code[1353] == 0x7au8 && code[1354] == 0x6fu8 && code[1355] == 0xbcu8 && code[1356] == 0x24u8 && code[1357] == 0x90u8 && code[1358] == 0u8 && code[1359] == 0u8 && code[1360] == 0u8); }
        };
        lemma_decode_vex2_vmovdqu_load_rsp(code, off, cur.rip, false, r, dk, disp);
        let nxt = lemma_step_vmovdqu_load(code, base, exts[k], cur, ilen, false, r, REG_RSP, disp as i64, ea);
        lemma_chain1(code, base, exts, se, cur, nxt, k as nat);
        let loaded = Seq::new(32, |i: int| if i < 16 { cur.mem[(ea as int + i) as u64] } else { 0u8 });
        let pad = spec_pad_zero_32(spec_xmm(s0, r));
        assert(spec_mem_16(se.mem, (sb + (k * 16) as u64) as u64) == spec_xmm(s0, (6 + k) as u8));
        assert(loaded =~= pad) by {
            assert forall|bi: int| 0 <= bi < 16 implies loaded[bi] == pad[bi] by {
                assert(spec_mem_16(se.mem, ea)[bi] == se.mem[(ea as int + bi) as u64]);
            };
        };
        lemma_read_write_ymm_same(cur.ymm, r, loaded);
        assert forall|j: int| 0 <= j < (k + 1) implies #[trigger] spec_ymm(nxt, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)) by {
            if j == k {
                assert(spec_ymm(nxt, r) == loaded);
            } else {
                lemma_read_write_ymm_diff(cur.ymm, r, (6 + j) as u8, loaded);
                assert(spec_ymm(cur, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)));
            }
        };
        step_restore_xmms(code, base, exts, s0, se, nxt, k + 1)
    }
}

#[verifier::spinoff_prover]
proof fn step_zero_ymms(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, se: SpecConcreteState, cur: SpecConcreteState, zi: int,
) -> (s_end: SpecConcreteState)
    requires
        0 <= zi <= 6, code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s0.ymm.len() == 512, exts.len() >= 16, se.regs.len() == 128,
        spec_exec_n(code, base, exts, se, (10 + zi) as nat) == Some(cur),
        cur.regs == se.regs, cur.mem == se.mem, cur.ymm.len() == 512, spec_perms_eq(s0, cur),
        cur.rip == (base + (1361 + zi * 4) as u64) as u64,
        forall|j: int| 0 <= j < 10 ==> #[trigger] spec_ymm(cur, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)),
        forall|j: int| 0 <= j < zi ==> #[trigger] spec_ymm(cur, j as u8) == spec_zero_32(),
    ensures
        spec_exec_n(code, base, exts, se, 16) == Some(s_end),
        s_end.regs == se.regs, s_end.mem == se.mem, s_end.ymm.len() == 512, spec_perms_eq(s0, s_end),
        s_end.rip == (base + 1385u64) as u64,
        forall|j: int| 0 <= j < 10 ==> #[trigger] spec_ymm(s_end, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)),
        forall|j: int| 0 <= j < 6 ==> #[trigger] spec_ymm(s_end, j as u8) == spec_zero_32(),
    decreases 6 - zi,
{
    if zi == 6 {
        cur
    } else {
        let r = zi as u8;
        let off = 1361 + zi * 4;
        assert((0x81u8 | ((r ^ 0x0fu8) << 3u8) | 0u8) == (0xf9u8 - (r * 8u8) as u8) as u8) by (bit_vector) requires r < 6u8;
        assert(code[off] == 0xc5u8 && code[off + 1] == (0xf9u8 - (r * 8u8) as u8) as u8 && code[off + 2] == 0xefu8 && code[off + 3] == spec_modrm_byte(3u8, r, r)) by {
            if zi == 0 { assert(code[1361] == 0xc5u8 && code[1362] == 0xf9u8 && code[1363] == 0xefu8 && code[1364] == 0xc0u8); }
            else if zi == 1 { assert(code[1365] == 0xc5u8 && code[1366] == 0xf1u8 && code[1367] == 0xefu8 && code[1368] == 0xc9u8); }
            else if zi == 2 { assert(code[1369] == 0xc5u8 && code[1370] == 0xe9u8 && code[1371] == 0xefu8 && code[1372] == 0xd2u8); }
            else if zi == 3 { assert(code[1373] == 0xc5u8 && code[1374] == 0xe1u8 && code[1375] == 0xefu8 && code[1376] == 0xdbu8); }
            else if zi == 4 { assert(code[1377] == 0xc5u8 && code[1378] == 0xd9u8 && code[1379] == 0xefu8 && code[1380] == 0xe4u8); }
            else { assert(code[1381] == 0xc5u8 && code[1382] == 0xd1u8 && code[1383] == 0xefu8 && code[1384] == 0xedu8); }
        };
        lemma_decode_vpxor_rr_2byte(code, off, cur.rip, false, r, r, r);
        let nxt = lemma_step_simd_bin_rr(code, base, exts[10 + zi], cur, 4, SimdAluOp::Vpxor, false, r, r, r);
        lemma_chain1(code, base, exts, se, cur, nxt, (10 + zi) as nat);
        let val = spec_zero_upper_32(spec_eval_simd_bin(SimdAluOp::Vpxor, spec_read_ymm_concrete(cur.ymm, r), spec_read_ymm_concrete(cur.ymm, r)), false);
        let z = spec_zero_32();
        assert(val =~= z) by {
            assert forall|bi: int| 0 <= bi < 16 implies (#[trigger] spec_read_ymm_concrete(cur.ymm, r)[bi] ^ spec_read_ymm_concrete(cur.ymm, r)[bi]) == 0u8 by {
                let x = spec_read_ymm_concrete(cur.ymm, r)[bi];
                assert((x ^ x) == 0u8) by (bit_vector);
            };
        };
        lemma_read_write_ymm_same(cur.ymm, r, val);
        assert forall|j: int| 0 <= j < 10 implies #[trigger] spec_ymm(nxt, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)) by {
            lemma_read_write_ymm_diff(cur.ymm, r, (6 + j) as u8, val);
            assert(spec_ymm(cur, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)));
        };
        assert forall|j: int| 0 <= j < (zi + 1) implies #[trigger] spec_ymm(nxt, j as u8) == z by {
            if j == zi { assert(spec_ymm(nxt, r) == val); }
            else {
                lemma_read_write_ymm_diff(cur.ymm, r, j as u8, val);
                assert(spec_ymm(cur, j as u8) == z);
            }
        };
        step_zero_ymms(code, base, exts, s0, se, nxt, zi + 1)
    }
}

#[verifier::spinoff_prover]
proof fn step_zero_vgprs(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, se: SpecConcreteState,
    s17: SpecConcreteState, gcur: SpecConcreteState, gi: int,
) -> (s_end: SpecConcreteState)
    requires
        0 <= gi <= 7, code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s0.regs.len() == 128, spec_reg64(s0, REG_RSP) >= 168u64, exts.len() >= 24,
        spec_exec_n(code, base, exts, se, (17 + gi) as nat) == Some(gcur),
        gcur.regs.len() == 128, gcur.mem == se.mem, gcur.ymm == s17.ymm, spec_perms_eq(s0, gcur),
        gcur.rip == (base + (if gi <= 3 { 1388 + gi * 2 } else { 1394 + (gi - 3) * 3 }) as u64) as u64,
        spec_reg64(gcur, REG_RSP) == (spec_reg64(s0, REG_RSP) - 168u64) as u64,
        spec_reg64(gcur, 3u8) == spec_reg64(s0, 3u8) && spec_reg64(gcur, 5u8) == spec_reg64(s0, 5u8)
            && spec_reg64(gcur, 7u8) == spec_reg64(s0, 7u8) && spec_reg64(gcur, 12u8) == spec_reg64(s0, 12u8)
            && spec_reg64(gcur, 13u8) == spec_reg64(s0, 13u8) && spec_reg64(gcur, 14u8) == spec_reg64(s0, 14u8)
            && spec_reg64(gcur, 15u8) == spec_reg64(s0, 15u8),
    ensures
        spec_exec_n(code, base, exts, se, 24) == Some(s_end),
        s_end.regs.len() == 128, s_end.mem == se.mem, s_end.ymm == s17.ymm, spec_perms_eq(s0, s_end),
        s_end.rip == (base + 1406u64) as u64,
        spec_reg64(s_end, REG_RSP) == (spec_reg64(s0, REG_RSP) - 168u64) as u64,
        spec_reg64(s_end, 3u8) == spec_reg64(s0, 3u8) && spec_reg64(s_end, 5u8) == spec_reg64(s0, 5u8)
            && spec_reg64(s_end, 7u8) == spec_reg64(s0, 7u8) && spec_reg64(s_end, 12u8) == spec_reg64(s0, 12u8)
            && spec_reg64(s_end, 13u8) == spec_reg64(s0, 13u8) && spec_reg64(s_end, 14u8) == spec_reg64(s0, 14u8)
            && spec_reg64(s_end, 15u8) == spec_reg64(s0, 15u8),
    decreases 7 - gi,
{
    if gi == 7 {
        gcur
    } else {
        let goff: int = if gi <= 3 { 1388 + gi * 2 } else { 1394 + (gi - 3) * 3 };
        let vr: u8 = if gi == 0 { REG_RAX } else if gi == 1 { REG_RCX } else if gi == 2 { REG_RDX }
            else if gi == 3 { REG_R8 } else if gi == 4 { REG_R9 } else if gi == 5 { REG_R10 } else { REG_R11 };
        let ilen: usize = if vr < 8u8 { 2usize } else { 3usize };
        let vb = spec_read_reg_concrete(gcur.regs, vr, Width::W32, true);
        assert(if vr >= 8u8 {
            code[goff] == 0x45u8 && code[goff + 1] == 0x31u8 && code[goff + 2] == spec_modrm_byte(3u8, vr, vr)
        } else {
            code[goff] == 0x31u8 && code[goff + 1] == spec_modrm_byte(3u8, vr, vr)
        }) by {
            if gi == 0 { assert(code[1388] == 0x31u8 && code[1389] == 0xc0u8); }
            else if gi == 1 { assert(code[1390] == 0x31u8 && code[1391] == 0xc9u8); }
            else if gi == 2 { assert(code[1392] == 0x31u8 && code[1393] == 0xd2u8); }
            else if gi == 3 { assert(code[1394] == 0x45u8 && code[1395] == 0x31u8 && code[1396] == 0xc0u8); }
            else if gi == 4 { assert(code[1397] == 0x45u8 && code[1398] == 0x31u8 && code[1399] == 0xc9u8); }
            else if gi == 5 { assert(code[1400] == 0x45u8 && code[1401] == 0x31u8 && code[1402] == 0xd2u8); }
            else { assert(code[1403] == 0x45u8 && code[1404] == 0x31u8 && code[1405] == 0xdbu8); }
        };
        lemma_decode_xor_rr32(code, goff, gcur.rip, vr, vr);
        let nxt = lemma_step_alu_reg_dst(code, base, exts[17 + gi], gcur, ilen, AluOp::Xor, Width::W32, true, vr, Operand::Reg(vr), vb, None);
        lemma_chain1(code, base, exts, se, gcur, nxt, (17 + gi) as nat);
        let v0 = spec_compute_alu(AluOp::Xor, Width::W32, vb, vb, gcur.flags.cf, gcur.flags.df).0;
        lemma_read_write_reg64_diff(gcur.regs, vr, REG_RSP, Width::W32, true, v0);
        lemma_read_write_reg64_diff(gcur.regs, vr, 3u8, Width::W32, true, v0);
        lemma_read_write_reg64_diff(gcur.regs, vr, 5u8, Width::W32, true, v0);
        lemma_read_write_reg64_diff(gcur.regs, vr, 7u8, Width::W32, true, v0);
        lemma_read_write_reg64_diff(gcur.regs, vr, 12u8, Width::W32, true, v0);
        lemma_read_write_reg64_diff(gcur.regs, vr, 13u8, Width::W32, true, v0);
        lemma_read_write_reg64_diff(gcur.regs, vr, 14u8, Width::W32, true, v0);
        lemma_read_write_reg64_diff(gcur.regs, vr, 15u8, Width::W32, true, v0);
        step_zero_vgprs(code, base, exts, s0, se, s17, nxt, gi + 1)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_epilogue(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, se: SpecConcreteState, ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_win64_entry(s0, base, ret_addr, 168nat),
        exts.len() >= 27, se.rip == (base + 1296u64) as u64,
        se.regs.len() == 128, se.ymm.len() == 512, spec_perms_eq(s0, se),
        spec_reg64(se, REG_RSP) == (spec_reg64(s0, REG_RSP) - 168u64) as u64,
        spec_reg64(se, 3u8) == spec_reg64(s0, 3u8) && spec_reg64(se, 5u8) == spec_reg64(s0, 5u8)
            && spec_reg64(se, 7u8) == spec_reg64(s0, 7u8) && spec_reg64(se, 12u8) == spec_reg64(s0, 12u8)
            && spec_reg64(se, 13u8) == spec_reg64(s0, 13u8) && spec_reg64(se, 14u8) == spec_reg64(s0, 14u8)
            && spec_reg64(se, 15u8) == spec_reg64(s0, 15u8),
        spec_read_u64_mem(se.mem, (spec_reg64(s0, REG_RSP) - 8u64) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(se.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        forall|i: int| 0 <= i < 10 ==> #[trigger] spec_mem_16(se.mem, ((spec_reg64(s0, REG_RSP) - 168u64) + (i * 16) as u64) as u64) == spec_xmm(s0, (6 + i) as u8),
    ensures
        spec_exec_n(code, base, exts, se, 27) == Some(sf),
        sf.mem == se.mem, spec_perms_eq(s0, sf), sf.rip == ret_addr, sf.regs.len() == 128, sf.ymm.len() == 512,
        spec_reg64(sf, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_add(8u64),
        win64_callee_saved_gprs_eq(s0, sf), win64_callee_saved_xmm_eq(s0, sf),
        ymm_volatile_zeroed(sf), ymm_upper_zeroed(sf),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let sb = (rsp0 - 168u64) as u64;
    lemma_reveal_poly_avx2_code(code);
    let s10 = step_restore_xmms(code, base, exts, s0, se, se, 0);
    let s16 = step_zero_ymms(code, base, exts, s0, se, s10, 0);
    lemma_decode_vzeroupper(code, 1385, s16.rip);
    let s17 = lemma_step_vzeroupper(code, base, exts[16], s16);
    lemma_chain1(code, base, exts, se, s16, s17, 16);
    assert(win64_callee_saved_xmm_eq(s0, s17) && ymm_volatile_zeroed(s17) && ymm_upper_zeroed(s17)) by {
        assert forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 implies #[trigger] s17.ymm[r * 32 + k] == s0.ymm[r * 32 + k] by {
            let j: int = r - 6;
            assert(spec_ymm(s16, (6 + j) as u8) == spec_pad_zero_32(spec_xmm(s0, (6 + j) as u8)));
            assert(s17.ymm[r * 32 + k] == s16.ymm[r * 32 + k]);
            assert(s16.ymm[r * 32 + k] == spec_ymm(s16, (6 + j) as u8)[k]);
        };
        assert forall|r: int, k: int| 0 <= r < 6 && 0 <= k < 32 implies #[trigger] s17.ymm[r * 32 + k] == 0u8 by {
            assert(spec_ymm(s16, r as u8) == spec_zero_32());
            if k < 16 { assert(s17.ymm[r * 32 + k] == spec_ymm(s16, r as u8)[k]); }
        };
    };
    let s24 = step_zero_vgprs(code, base, exts, s0, se, s17, s17, 0);
    assert((160u32 & 0xffu32) == 0xa0u32 && ((160u32 >> 8u32) & 0xffu32) == 0u32 && ((160u32 >> 16u32) & 0xffu32) == 0u32 && ((160u32 >> 24u32) & 0xffu32) == 0u32) by (bit_vector);
    let s25 = lemma_decode_step_addsub_rsp_imm32(code, base, 1406, exts[24], s24, false, 160u32);
    lemma_chain1(code, base, exts, se, s24, s25, 24);
    lemma_mem_range_readable_subrange(s25, sb, 168, (rsp0 - 8u64) as u64, 8);
    lemma_decode_pop_r64(code, 1413, s25.rip, REG_RSI);
    let s26 = lemma_step_pop_reg(code, base, exts[25], s25, 1usize, REG_RSI);
    lemma_chain1(code, base, exts, se, s25, s26, 25);
    lemma_decode_ret(code, 1414, s26.rip);
    let sf = lemma_step_ret(code, base, exts[26], s26, 1usize);
    lemma_chain1(code, base, exts, se, s26, sf, 26);
    sf
}

// =========================================================================
// Phase 3: Init ymm14/ymm15 + load h[0..5] (off 83..135, 11 steps)
// =========================================================================

#[verifier::spinoff_prover]
proof fn step_load_h5(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState, cur: SpecConcreteState, h_ptr: u64, i: int,
) -> (s_end: SpecConcreteState)
    requires
        0 <= i <= 5, code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        exts.len() >= 11, (h_ptr as nat) + 40nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, h_ptr, 40nat),
        spec_exec_n(code, base, exts, s, (6 + i) as nat) == Some(cur),
        cur.regs.len() == 128, spec_reg64(cur, REG_RCX) == h_ptr, cur.mem == s.mem, cur.ymm.len() == 512, spec_perms_eq(s, cur),
        cur.rip == (base + (if i == 0 { 111int } else { 110 + i * 5 }) as u64) as u64,
        spec_ymm_4q(cur, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q(cur, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        forall|j: int| 0 <= j < i ==>
            #[trigger] spec_ymm_4q(cur, j as u8, spec_read_u64_mem(s.mem, (h_ptr + (j * 8) as u64) as u64), 0u64, 0u64, 0u64),
    ensures
        spec_exec_n(code, base, exts, s, 11) == Some(s_end),
        s_end.regs == cur.regs, s_end.mem == s.mem, s_end.ymm.len() == 512, spec_perms_eq(s, s_end),
        s_end.rip == (base + 135u64) as u64,
        spec_ymm_4q(s_end, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q(s_end, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        forall|j: int| 0 <= j < 5 ==>
            #[trigger] spec_ymm_4q(s_end, j as u8, spec_read_u64_mem(s.mem, (h_ptr + (j * 8) as u64) as u64), 0u64, 0u64, 0u64),
    decreases 5 - i,
{
    if i == 5 {
        cur
    } else {
        let off: int = if i == 0 { 111int } else { 110 + i * 5 };
        let r = i as u8; let disp = (i * 8) as u32;
        let dk: u8 = if i == 0 { 0u8 } else { 1u8 };
        let ilen: usize = if i == 0 { 4usize } else { 5usize };
        let ea = (h_ptr + disp as u64) as u64;
        lemma_mem_range_readable_subrange(cur, h_ptr, 40, ea, 8);
        if dk == 1u8 { assert(spec_sext_u8_to_i64(disp as u8) == disp as i64) by (bit_vector) requires disp < 128u32; }
        assert((0xf8u8 | 0x02u8) == 0xfau8) by (bit_vector);
        assert(code[off] == 0xc5u8 && code[off + 1] == 0xfau8 && code[off + 2] == 0x7eu8
            && code[off + 3] == spec_modrm_byte(dk, r, REG_RCX) && (dk != 1u8 || code[off + 4] == disp as u8)) by {
            if i == 0 { assert(code[111] == 0xc5u8 && code[112] == 0xfau8 && code[113] == 0x7eu8 && code[114] == 0x01u8); }
            else if i == 1 { assert(code[115] == 0xc5u8 && code[116] == 0xfau8 && code[117] == 0x7eu8 && code[118] == 0x49u8 && code[119] == 0x08u8); }
            else if i == 2 { assert(code[120] == 0xc5u8 && code[121] == 0xfau8 && code[122] == 0x7eu8 && code[123] == 0x51u8 && code[124] == 0x10u8); }
            else if i == 3 { assert(code[125] == 0xc5u8 && code[126] == 0xfau8 && code[127] == 0x7eu8 && code[128] == 0x59u8 && code[129] == 0x18u8); }
            else { assert(code[130] == 0xc5u8 && code[131] == 0xfau8 && code[132] == 0x7eu8 && code[133] == 0x61u8 && code[134] == 0x20u8); }
        };
        lemma_decode_vex_mov_mem_to_xmm(code, off, cur.rip, false, true, r, REG_RCX, dk, disp);
        let nxt = lemma_step_vmovq_to_xmm_mem(code, base, exts[6 + i], cur, ilen, r, REG_RCX, disp as i64, ea);
        lemma_chain1(code, base, exts, s, cur, nxt, (6 + i) as nat);
        let qv = spec_read_u64_mem(s.mem, ea);
        let raw = Seq::new(32, |bi: int| if bi < 8 { cur.mem[(ea as int + bi) as u64] } else { 0u8 });
        lemma_read_write_ymm_same(cur.ymm, r, raw);
        assert(spec_pack_u64(0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == 0u64) by (bit_vector);
        assert(spec_ymm_4q(nxt, r, qv, 0u64, 0u64, 0u64)) by {
            assert(spec_ymm(nxt, r) == raw);
            assert(raw[0] == s.mem[ea] && raw[1] == s.mem[(ea + 1u64) as u64]
                && raw[2] == s.mem[(ea + 2u64) as u64] && raw[3] == s.mem[(ea + 3u64) as u64]
                && raw[4] == s.mem[(ea + 4u64) as u64] && raw[5] == s.mem[(ea + 5u64) as u64]
                && raw[6] == s.mem[(ea + 6u64) as u64] && raw[7] == s.mem[(ea + 7u64) as u64]);
        };
        lemma_read_write_ymm_diff(cur.ymm, r, 14u8, raw);
        lemma_read_write_ymm_diff(cur.ymm, r, 15u8, raw);
        assert forall|j: int| 0 <= j < (i + 1) implies
            #[trigger] spec_ymm_4q(nxt, j as u8, spec_read_u64_mem(s.mem, (h_ptr + (j * 8) as u64) as u64), 0u64, 0u64, 0u64)
        by {
            if j == i { assert(spec_ymm_4q(nxt, r, qv, 0u64, 0u64, 0u64)); }
            else {
                lemma_read_write_ymm_diff(cur.ymm, r, j as u8, raw);
                assert(spec_ymm_4q(cur, j as u8, spec_read_u64_mem(s.mem, (h_ptr + (j * 8) as u64) as u64), 0u64, 0u64, 0u64));
            }
        };
        step_load_h5(code, base, exts, s, nxt, h_ptr, i + 1)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_init_h(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState, h_ptr: u64,
) -> (s1: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 11,
        s.rip == (base + 83u64) as u64, spec_reg64(s, REG_RCX) == h_ptr,
        (h_ptr as nat) + 40nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, h_ptr, 40nat),
    ensures
        spec_exec_n(code, base, exts, s, 11) == Some(s1),
        s1.regs.len() == 128, s1.ymm.len() == 512, s1.mem == s.mem, spec_perms_eq(s, s1),
        s1.rip == (base + 135u64) as u64,
        forall|r: u8| r < 16u8 && r != REG_RAX ==> #[trigger] spec_reg64(s1, r) == spec_reg64(s, r),
        spec_ymm_4q_v(s1, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q_v(s1, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        spec_ymms_5_v(s1, 0u8, spec_read_h5_mem(s.mem, h_ptr), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)),
{
    lemma_reveal_poly_avx2_code(code);
    assert(0x03ff_ffffu32 == ((0xffu8 as u32) | ((0xffu8 as u32) << 8u32) | ((0xffu8 as u32) << 16u32) | ((0x03u8 as u32) << 24u32))) by (bit_vector);
    lemma_read_u32_le_4bytes(code, 84, 0xffu8, 0xffu8, 0xffu8, 0x03u8, 0x03ff_ffffu32);
    lemma_decode_mov_ri32(code, 83, s.rip, REG_RAX, 0x03ff_ffffu32);
    let t1 = lemma_step_mov_ri(code, base, exts[0], s, 5, Width::W32, true, REG_RAX, 0x03ff_ffffu64);
    lemma_exec_one(code, base, exts, 0, s, t1);
    crate::exec_proof::lemma_read_write_reg64_w32_same(s.regs, REG_RAX, 0x03ff_ffffu64);
    assert((0x03ff_ffffu64 & 0xffff_ffffu64) == 0x03ff_ffffu64) by (bit_vector);
    assert forall|r: u8| r < 16u8 && r != REG_RAX implies spec_reg64(t1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, REG_RAX, r, Width::W32, true, 0x03ff_ffffu64);
    };
    assert(((0x79u8 & 0x80u8) == 0u8) == true && (((0x79u8 ^ 0xffu8) >> 3u8) & 0x0fu8) == 0u8 && ((0x79u8 & 0x04u8) != 0u8) == false && (0x79u8 & 0x03u8) == 1u8) by (bit_vector);
    lemma_decode_vex2_payload(code, 88, t1.rip, 0x79u8, true, 0u8, false, 1u8);
    lemma_modrm_reg_reg(code, 91, true, false, false, 14u8, REG_RAX);
    let t2 = lemma_step_vmovd_to_xmm_reg(code, base, exts[1], t1, 4, 14u8, REG_RAX);
    lemma_chain1(code, base, exts, s, t1, t2, 1);
    let raw14 = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(t1, REG_RAX) & 0xffff_ffffu64, i) } else { 0u8 });
    lemma_read_write_ymm_same(t1.ymm, 14u8, raw14);
    assert(spec_ymm_q64(t2, 14u8, 0) == 0x03ff_ffffu64) by {
        assert(spec_reg64(t1, REG_RAX) == 0x03ff_ffffu64);
        assert((spec_reg64(t1, REG_RAX) & 0xffff_ffffu64) == 0x03ff_ffffu64);
        assert(spec_ymm(t2, 14u8) == raw14);
        assert(raw14[0] == 0xffu8 && raw14[1] == 0xffu8 && raw14[2] == 0xffu8 && raw14[3] == 0x03u8) by {
            reveal(spec_extract_byte);
            assert((0x03ff_ffffu64 & 0xffu64) as u8 == 0xffu8
                && ((0x03ff_ffffu64 >> 8u64) & 0xffu64) as u8 == 0xffu8
                && ((0x03ff_ffffu64 >> 16u64) & 0xffu64) as u8 == 0xffu8
                && ((0x03ff_ffffu64 >> 24u64) & 0xffu64) as u8 == 0x03u8) by (bit_vector);
        };
        assert(spec_pack_u64(0xffu8, 0xffu8, 0xffu8, 0x03u8, 0u8, 0u8, 0u8, 0u8) == 0x03ff_ffffu64) by (bit_vector);
    };
    assert((0u8 | 0x40u8 | 0u8 | 0x02u8) == 0x42u8) by (bit_vector);
    lemma_decode_vex3_vpbroadcastq_reg(code, 92, t2.rip, 14u8, 14u8);
    let t3 = lemma_step_vpbroadcastq_reg(code, base, exts[2], t2, 14u8, 14u8);
    lemma_chain1(code, base, exts, s, t2, t3, 2);
    lemma_read_write_ymm_same(t2.ymm, 14u8, spec_eval_broadcast_concrete(SimdElemWidth::Q64, true, spec_ymm(t2, 14u8)));
    lemma_broadcast_q64_lanes(spec_ymm(t2, 14u8));

    assert(0x0100_0000u32 == ((0x00u8 as u32) | ((0x00u8 as u32) << 8u32) | ((0x00u8 as u32) << 16u32) | ((0x01u8 as u32) << 24u32))) by (bit_vector);
    lemma_read_u32_le_4bytes(code, 98, 0x00u8, 0x00u8, 0x00u8, 0x01u8, 0x0100_0000u32);
    lemma_decode_mov_ri32(code, 97, t3.rip, REG_RAX, 0x0100_0000u32);
    let t4 = lemma_step_mov_ri(code, base, exts[3], t3, 5, Width::W32, true, REG_RAX, 0x0100_0000u64);
    crate::exec_proof::lemma_read_write_reg64_w32_same(t3.regs, REG_RAX, 0x0100_0000u64);
    assert((0x0100_0000u64 & 0xffff_ffffu64) == 0x0100_0000u64) by (bit_vector);
    assert forall|r: u8| r < 16u8 && r != REG_RAX implies spec_reg64(t4, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(t3.regs, REG_RAX, r, Width::W32, true, 0x0100_0000u64);
    };
    lemma_chain1(code, base, exts, s, t3, t4, 3);
    lemma_decode_vex2_payload(code, 102, t4.rip, 0x79u8, true, 0u8, false, 1u8);
    lemma_modrm_reg_reg(code, 105, true, false, false, 15u8, REG_RAX);
    let t5 = lemma_step_vmovd_to_xmm_reg(code, base, exts[4], t4, 4, 15u8, REG_RAX);
    lemma_chain1(code, base, exts, s, t4, t5, 4);
    let raw15 = Seq::new(32, |i: int| if i < 4 { spec_extract_byte(spec_reg64(t4, REG_RAX) & 0xffff_ffffu64, i) } else { 0u8 });
    lemma_read_write_ymm_same(t4.ymm, 15u8, raw15);
    lemma_read_write_ymm_diff(t4.ymm, 15u8, 14u8, raw15);
    assert(spec_ymm_q64(t5, 15u8, 0) == 0x0100_0000u64) by {
        assert(spec_reg64(t4, REG_RAX) == 0x0100_0000u64);
        assert((spec_reg64(t4, REG_RAX) & 0xffff_ffffu64) == 0x0100_0000u64);
        assert(spec_ymm(t5, 15u8) == raw15);
        assert(raw15[0] == 0x00u8 && raw15[1] == 0x00u8 && raw15[2] == 0x00u8 && raw15[3] == 0x01u8) by {
            reveal(spec_extract_byte);
            assert((0x0100_0000u64 & 0xffu64) as u8 == 0x00u8
                && ((0x0100_0000u64 >> 8u64) & 0xffu64) as u8 == 0x00u8
                && ((0x0100_0000u64 >> 16u64) & 0xffu64) as u8 == 0x00u8
                && ((0x0100_0000u64 >> 24u64) & 0xffu64) as u8 == 0x01u8) by (bit_vector);
        };
        assert(spec_pack_u64(0x00u8, 0x00u8, 0x00u8, 0x01u8, 0u8, 0u8, 0u8, 0u8) == 0x0100_0000u64) by (bit_vector);
    };
    lemma_decode_vex3_vpbroadcastq_reg(code, 106, t5.rip, 15u8, 15u8);
    let t6 = lemma_step_vpbroadcastq_reg(code, base, exts[5], t5, 15u8, 15u8);
    lemma_chain1(code, base, exts, s, t5, t6, 5);
    let b15 = spec_eval_broadcast_concrete(SimdElemWidth::Q64, true, spec_ymm(t5, 15u8));
    lemma_read_write_ymm_same(t5.ymm, 15u8, b15);
    lemma_read_write_ymm_diff(t5.ymm, 15u8, 14u8, b15);
    lemma_broadcast_q64_lanes(spec_ymm(t5, 15u8));
    let s_end = step_load_h5(code, base, exts, s, t6, h_ptr, 0);
    assert(spec_ymm_4q(s_end, 0int as u8, spec_read_u64_mem(s.mem, (h_ptr + (0int * 8) as u64) as u64), 0u64, 0u64, 0u64));
    assert(spec_ymm_4q(s_end, 1int as u8, spec_read_u64_mem(s.mem, (h_ptr + (1int * 8) as u64) as u64), 0u64, 0u64, 0u64));
    assert(spec_ymm_4q(s_end, 2int as u8, spec_read_u64_mem(s.mem, (h_ptr + (2int * 8) as u64) as u64), 0u64, 0u64, 0u64));
    assert(spec_ymm_4q(s_end, 3int as u8, spec_read_u64_mem(s.mem, (h_ptr + (3int * 8) as u64) as u64), 0u64, 0u64, 0u64));
    assert(spec_ymm_4q(s_end, 4int as u8, spec_read_u64_mem(s.mem, (h_ptr + (4int * 8) as u64) as u64), 0u64, 0u64, 0u64));
    lemma_ymm_4q_to_v(s_end, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64);
    lemma_ymm_4q_to_v(s_end, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64);
    lemma_ymms_5_to_v(s_end, 0u8, spec_read_h5_mem(s.mem, h_ptr), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0));
    s_end
}

// =========================================================================
// Phase 4: Parametric UNPACK_ADD (22 steps, prime off=135 & loop off=522)
// =========================================================================

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn unpack_add_transpose(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState, off0: int, ptr: u64,
) -> (s6: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        off0 == 135 || off0 == 522,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 6,
        s.rip == (base + off0 as u64) as u64, spec_reg64(s, REG_R8) == ptr,
        (ptr as nat) + 64nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, ptr, 64nat),
    ensures
        spec_exec_n(code, base, exts, s, 6) == Some(s6),
        s6.regs == s.regs, s6.flags == s.flags, s6.mem == s.mem, s6.ymm.len() == 512, spec_perms_eq(s, s6),
        s6.rip == (base + (off0 + 33) as u64) as u64,
        forall|r: u8| (r < 10u8 || r == 14u8 || r == 15u8) ==> spec_ymm(s6, r) == spec_ymm(s, r),
        spec_ymm_4q(s6, 10u8,
            spec_read_u64_mem(s.mem, ptr), spec_read_u64_mem(s.mem, (ptr + 16u64) as u64),
            spec_read_u64_mem(s.mem, (ptr + 32u64) as u64), spec_read_u64_mem(s.mem, (ptr + 48u64) as u64)),
        spec_ymm_4q(s6, 11u8,
            spec_read_u64_mem(s.mem, (ptr + 8u64) as u64), spec_read_u64_mem(s.mem, (ptr + 24u64) as u64),
            spec_read_u64_mem(s.mem, (ptr + 40u64) as u64), spec_read_u64_mem(s.mem, (ptr + 56u64) as u64)),
{
    lemma_mem_range_readable_subrange(s, ptr, 64, ptr, 32);
    lemma_mem_range_readable_subrange(s, ptr, 64, (ptr + 32u64) as u64, 32);
    let t1 = step_vmovdqu_load_256(code, base, exts[0], s, 10u8, REG_R8, 0u8, 0u32, ptr);
    lemma_exec_one(code, base, exts, 0, s, t1);
    let t2 = step_vmovdqu_load_256(code, base, exts[1], t1, 11u8, REG_R8, 1u8, 32u32, (ptr + 32u64) as u64);
    lemma_chain1(code, base, exts, s, t1, t2, 1);
    let t3 = step_alu_rr(code, base, exts[2], t2, SimdAluOp::Vpunpcklqdq, 0x6cu8, true, 12u8, 10u8, 11u8);
    lemma_chain1(code, base, exts, s, t2, t3, 2);
    let t4 = step_alu_rr(code, base, exts[3], t3, SimdAluOp::Vpunpckhqdq, 0x6du8, true, 13u8, 10u8, 11u8);
    lemma_chain1(code, base, exts, s, t3, t4, 3);
    lemma_decode_vex3_vpermq_rr(code, off0 + 21, t4.rip, 10u8, 12u8, 0xd8u8);
    let t5 = lemma_step_simd_shuffle_imm_rr(code, base, exts[4], t4, 6, SimdShuffleImmOp::Vpermq, true, 10u8, 12u8, 0xd8u8);
    let p10 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpermq, spec_ymm(t4, 12u8), 0xd8u8), true);
    lemma_read_write_ymm_same(t4.ymm, 10u8, p10); lemma_vpermq_d8_lanes(spec_ymm(t4, 12u8));
    assert forall|r: u8| r < 16u8 && r != 10u8 implies spec_ymm(t5, r) == spec_ymm(t4, r) by { lemma_read_write_ymm_diff(t4.ymm, 10u8, r, p10); };
    lemma_chain1(code, base, exts, s, t4, t5, 4);
    lemma_decode_vex3_vpermq_rr(code, off0 + 27, t5.rip, 11u8, 13u8, 0xd8u8);
    let t6 = lemma_step_simd_shuffle_imm_rr(code, base, exts[5], t5, 6, SimdShuffleImmOp::Vpermq, true, 11u8, 13u8, 0xd8u8);
    let p11 = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpermq, spec_ymm(t5, 13u8), 0xd8u8), true);
    lemma_read_write_ymm_same(t5.ymm, 11u8, p11); lemma_vpermq_d8_lanes(spec_ymm(t5, 13u8));
    assert forall|r: u8| r < 16u8 && r != 11u8 implies spec_ymm(t6, r) == spec_ymm(t5, r) by { lemma_read_write_ymm_diff(t5.ymm, 11u8, r, p11); };
    lemma_chain1(code, base, exts, s, t5, t6, 5);
    t6
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn unpack_add_limbs012(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s6: SpecConcreteState,
    off0: int, dst0: u8,
    lo0: u64, lo1: u64, lo2: u64, lo3: u64, hi0: u64, hi1: u64, hi2: u64, hi3: u64,
    a0: Limb5, a1: Limb5, a2: Limb5, a3: Limb5,
) -> (s16: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        (off0 == 135 && dst0 == 0u8) || (off0 == 522 && dst0 == 5u8),
        s6.regs.len() == 128, s6.ymm.len() == 512, exts.len() >= 10,
        s6.rip == (base + (off0 + 33) as u64) as u64,
        spec_ymm_4q(s6, 10u8, lo0, lo1, lo2, lo3), spec_ymm_4q(s6, 11u8, hi0, hi1, hi2, hi3),
        spec_ymm_4q(s6, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q(s6, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        spec_ymms_5_lanes(s6, dst0, a0, a1, a2, a3),
    ensures
        spec_exec_n(code, base, exts, s6, 10) == Some(s16),
        s16.regs == s6.regs, s16.flags == s6.flags, s16.mem == s6.mem, s16.ymm.len() == 512, spec_perms_eq(s6, s16),
        s16.rip == (base + (off0 + 83) as u64) as u64,
        spec_ymm_4q(s16, 11u8, hi0, hi1, hi2, hi3),
        spec_ymm_4q(s16, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q(s16, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        spec_ymm(s16, (dst0 + 3u8) as u8) == spec_ymm(s6, (dst0 + 3u8) as u8),
        spec_ymm(s16, (dst0 + 4u8) as u8) == spec_ymm(s6, (dst0 + 4u8) as u8),
        ({
            let m0 = spec_unpack_16_limbs(lo0, hi0); let m1 = spec_unpack_16_limbs(lo1, hi1);
            let m2 = spec_unpack_16_limbs(lo2, hi2); let m3 = spec_unpack_16_limbs(lo3, hi3);
            spec_ymm_4q(s16, dst0, a0.0.wrapping_add(m0.0), a1.0.wrapping_add(m1.0), a2.0.wrapping_add(m2.0), a3.0.wrapping_add(m3.0))
            && spec_ymm_4q(s16, (dst0 + 1u8) as u8, a0.1.wrapping_add(m0.1), a1.1.wrapping_add(m1.1), a2.1.wrapping_add(m2.1), a3.1.wrapping_add(m3.1))
            && spec_ymm_4q(s16, (dst0 + 2u8) as u8, a0.2.wrapping_add(m0.2), a1.2.wrapping_add(m1.2), a2.2.wrapping_add(m2.2), a3.2.wrapping_add(m3.2))
        }),
{
    let t7 = step_alu_rr(code, base, exts[0], s6, SimdAluOp::Vpand, 0xdbu8, true, 12u8, 10u8, 14u8);
    lemma_exec_one(code, base, exts, 0, s6, t7);
    let t8 = step_alu_rr(code, base, exts[1], t7, SimdAluOp::Vpaddq, 0xd4u8, true, dst0, 12u8, dst0);
    lemma_chain1(code, base, exts, s6, t7, t8, 1);
    let t9 = step_shift_q64(code, base, exts[2], t8, SimdShiftImmOp::Vpsrlq, 12u8, 10u8, 26u8);
    lemma_chain1(code, base, exts, s6, t8, t9, 2);
    let t10 = step_alu_rr(code, base, exts[3], t9, SimdAluOp::Vpand, 0xdbu8, true, 12u8, 12u8, 14u8);
    lemma_chain1(code, base, exts, s6, t9, t10, 3);
    let t11 = step_alu_rr(code, base, exts[4], t10, SimdAluOp::Vpaddq, 0xd4u8, true, (dst0 + 1u8) as u8, 12u8, (dst0 + 1u8) as u8);
    lemma_chain1(code, base, exts, s6, t10, t11, 4);
    let t12 = step_shift_q64(code, base, exts[5], t11, SimdShiftImmOp::Vpsrlq, 12u8, 10u8, 52u8);
    lemma_chain1(code, base, exts, s6, t11, t12, 5);
    let t13 = step_shift_q64(code, base, exts[6], t12, SimdShiftImmOp::Vpsllq, 13u8, 11u8, 12u8);
    lemma_chain1(code, base, exts, s6, t12, t13, 6);
    let t14 = step_alu_rr(code, base, exts[7], t13, SimdAluOp::Vpor, 0xebu8, true, 12u8, 12u8, 13u8);
    lemma_chain1(code, base, exts, s6, t13, t14, 7);
    let t15 = step_alu_rr(code, base, exts[8], t14, SimdAluOp::Vpand, 0xdbu8, true, 12u8, 12u8, 14u8);
    lemma_chain1(code, base, exts, s6, t14, t15, 8);
    let t16 = step_alu_rr(code, base, exts[9], t15, SimdAluOp::Vpaddq, 0xd4u8, true, (dst0 + 2u8) as u8, 12u8, (dst0 + 2u8) as u8);
    lemma_chain1(code, base, exts, s6, t15, t16, 9);
    t16
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn unpack_add_limbs34(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s16: SpecConcreteState,
    off0: int, dst0: u8, hi0: u64, hi1: u64, hi2: u64, hi3: u64,
    a0: Limb5, a1: Limb5, a2: Limb5, a3: Limb5,
) -> (s22: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        (off0 == 135 && dst0 == 0u8) || (off0 == 522 && dst0 == 5u8),
        s16.regs.len() == 128, s16.ymm.len() == 512, exts.len() >= 6,
        s16.rip == (base + (off0 + 83) as u64) as u64,
        spec_ymm_4q(s16, 11u8, hi0, hi1, hi2, hi3),
        spec_ymm_4q(s16, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q(s16, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        spec_ymm_4q(s16, (dst0 + 3u8) as u8, a0.3, a1.3, a2.3, a3.3),
        spec_ymm_4q(s16, (dst0 + 4u8) as u8, a0.4, a1.4, a2.4, a3.4),
    ensures
        spec_exec_n(code, base, exts, s16, 6) == Some(s22),
        s22.regs == s16.regs, s22.flags == s16.flags, s22.mem == s16.mem, s22.ymm.len() == 512, spec_perms_eq(s16, s22),
        s22.rip == (base + (if dst0 == 0u8 { 248u64 } else { 637u64 })) as u64,
        forall|r: u8| r < 16u8 && r != 12u8 && r != (dst0 + 3u8) as u8 && r != (dst0 + 4u8) as u8 ==> spec_ymm(s22, r) == spec_ymm(s16, r),
        spec_ymm_4q(s22, (dst0 + 3u8) as u8,
            a0.3.wrapping_add((hi0 >> 14u64) & 0x03ff_ffffu64), a1.3.wrapping_add((hi1 >> 14u64) & 0x03ff_ffffu64),
            a2.3.wrapping_add((hi2 >> 14u64) & 0x03ff_ffffu64), a3.3.wrapping_add((hi3 >> 14u64) & 0x03ff_ffffu64)),
        spec_ymm_4q(s22, (dst0 + 4u8) as u8,
            a0.4.wrapping_add((hi0 >> 40u64) | 0x0100_0000u64), a1.4.wrapping_add((hi1 >> 40u64) | 0x0100_0000u64),
            a2.4.wrapping_add((hi2 >> 40u64) | 0x0100_0000u64), a3.4.wrapping_add((hi3 >> 40u64) | 0x0100_0000u64)),
{
    let t17 = step_shift_q64(code, base, exts[0], s16, SimdShiftImmOp::Vpsrlq, 12u8, 11u8, 14u8);
    lemma_exec_one(code, base, exts, 0, s16, t17);
    let t18 = step_alu_rr(code, base, exts[1], t17, SimdAluOp::Vpand, 0xdbu8, true, 12u8, 12u8, 14u8);
    lemma_chain1(code, base, exts, s16, t17, t18, 1);
    let d3 = (dst0 + 3u8) as u8;
    let t19 = if dst0 == 0u8 {
        step_alu_rr(code, base, exts[2], t18, SimdAluOp::Vpaddq, 0xd4u8, true, d3, 12u8, d3)
    } else {
        step_alu_rr(code, base, exts[2], t18, SimdAluOp::Vpaddq, 0xd4u8, true, d3, d3, 12u8)
    };
    lemma_chain1(code, base, exts, s16, t18, t19, 2);
    let t20 = step_shift_q64(code, base, exts[3], t19, SimdShiftImmOp::Vpsrlq, 12u8, 11u8, 40u8);
    lemma_chain1(code, base, exts, s16, t19, t20, 3);
    let t21 = step_alu_rr(code, base, exts[4], t20, SimdAluOp::Vpor, 0xebu8, true, 12u8, 12u8, 15u8);
    lemma_chain1(code, base, exts, s16, t20, t21, 4);
    let d4 = (dst0 + 4u8) as u8;
    let t22 = if dst0 == 0u8 {
        step_alu_rr(code, base, exts[5], t21, SimdAluOp::Vpaddq, 0xd4u8, true, d4, 12u8, d4)
    } else {
        step_alu_rr(code, base, exts[5], t21, SimdAluOp::Vpaddq, 0xd4u8, true, d4, d4, 12u8)
    };
    lemma_chain1(code, base, exts, s16, t21, t22, 5);
    t22
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_unpack_add(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    off0: int, dst0: u8, ptr: u64, a0: Limb5, a1: Limb5, a2: Limb5, a3: Limb5,
) -> (s1: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        (off0 == 135 && dst0 == 0u8) || (off0 == 522 && dst0 == 5u8),
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 22,
        s.rip == (base + off0 as u64) as u64, spec_reg64(s, REG_R8) == ptr,
        (ptr as nat) + 64nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, ptr, 64nat),
        spec_ymm_4q_v(s, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q_v(s, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        spec_ymms_5_v(s, dst0, a0, a1, a2, a3),
    ensures
        spec_exec_n(code, base, exts, s, 22) == Some(s1),
        s1.regs == s.regs, s1.flags == s.flags, s1.mem == s.mem, s1.ymm.len() == 512, spec_perms_eq(s, s1),
        s1.rip == (base + (if dst0 == 0u8 { 248u64 } else { 637u64 })) as u64,
        spec_ymm_4q_v(s1, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q_v(s1, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        ({
            let m0 = spec_unpack_16_limbs(spec_read_u64_mem(s.mem, ptr), spec_read_u64_mem(s.mem, (ptr + 8u64) as u64));
            let m1 = spec_unpack_16_limbs(spec_read_u64_mem(s.mem, (ptr + 16u64) as u64), spec_read_u64_mem(s.mem, (ptr + 24u64) as u64));
            let m2 = spec_unpack_16_limbs(spec_read_u64_mem(s.mem, (ptr + 32u64) as u64), spec_read_u64_mem(s.mem, (ptr + 40u64) as u64));
            let m3 = spec_unpack_16_limbs(spec_read_u64_mem(s.mem, (ptr + 48u64) as u64), spec_read_u64_mem(s.mem, (ptr + 56u64) as u64));
            spec_ymms_5_v(s1, dst0, spec_add_limb5(a0, m0), spec_add_limb5(a1, m1), spec_add_limb5(a2, m2), spec_add_limb5(a3, m3))
        }),
{
    lemma_reveal_poly_avx2_code(code);
    lemma_ymm_4q_from_v(s, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64);
    lemma_ymm_4q_from_v(s, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64);
    lemma_ymms_5_from_v(s, dst0, a0, a1, a2, a3);
    let lo0 = spec_read_u64_mem(s.mem, ptr); let hi0 = spec_read_u64_mem(s.mem, (ptr + 8u64) as u64);
    let lo1 = spec_read_u64_mem(s.mem, (ptr + 16u64) as u64); let hi1 = spec_read_u64_mem(s.mem, (ptr + 24u64) as u64);
    let lo2 = spec_read_u64_mem(s.mem, (ptr + 32u64) as u64); let hi2 = spec_read_u64_mem(s.mem, (ptr + 40u64) as u64);
    let lo3 = spec_read_u64_mem(s.mem, (ptr + 48u64) as u64); let hi3 = spec_read_u64_mem(s.mem, (ptr + 56u64) as u64);
    let s6 = unpack_add_transpose(code, base, exts.subrange(0, 6), s, off0, ptr);
    lemma_exec_from_subrange(code, base, exts, 0, 6, s, 6);
    let s16 = unpack_add_limbs012(code, base, exts.subrange(6, 16), s6, off0, dst0, lo0, lo1, lo2, lo3, hi0, hi1, hi2, hi3, a0, a1, a2, a3);
    lemma_chain_sub(code, base, exts, s, s6, s16, 6, 10);
    let s22 = unpack_add_limbs34(code, base, exts.subrange(16, 22), s16, off0, dst0, hi0, hi1, hi2, hi3, a0, a1, a2, a3);
    lemma_chain_sub(code, base, exts, s, s16, s22, 16, 6);
    lemma_ymm_4q_to_v(s22, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64);
    lemma_ymm_4q_to_v(s22, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64);
    let m0 = spec_unpack_16_limbs(lo0, hi0); let m1 = spec_unpack_16_limbs(lo1, hi1);
    let m2 = spec_unpack_16_limbs(lo2, hi2); let m3 = spec_unpack_16_limbs(lo3, hi3);
    lemma_ymms_5_to_v(s22, dst0, spec_add_limb5(a0, m0), spec_add_limb5(a1, m1), spec_add_limb5(a2, m2), spec_add_limb5(a3, m3));
    s22
}

// =========================================================================
// Phase 5: Parametric MUL5 (54 steps)
// =========================================================================

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_mul5_mac_one(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState, cur: SpecConcreteState,
    k: int, hi: u8, use_sv: bool,
) -> (nxt: SpecConcreteState)
    requires
        0 <= k < 5, hi < 5u8, code.len() <= usize::MAX as int,
        (base as nat) + (code.len() as nat) <= 0x1_0000_0000_0000_0000nat,
        cur.regs.len() == 128, cur.ymm.len() == 512, exts.len() >= k * 2 + 2,
        spec_exec_n(code, base, exts, s, (k * 2) as nat) == Some(cur),
        (cur.rip as int) >= (base as int), (cur.rip as int) - (base as int) + (if k < 3 { 8int } else { 9int }) <= code.len(),
        spec_ymm_q(cur, hi, 0) < 0x0800_0000u64 && spec_ymm_q(cur, hi, 1) < 0x0800_0000u64
            && spec_ymm_q(cur, hi, 2) < 0x0800_0000u64 && spec_ymm_q(cur, hi, 3) < 0x0800_0000u64,
        spec_ymm_q(cur, if use_sv { 11u8 } else { 10u8 }, 0) < 0x1400_0000u64
            && spec_ymm_q(cur, if use_sv { 11u8 } else { 10u8 }, 1) < 0x1400_0000u64
            && spec_ymm_q(cur, if use_sv { 11u8 } else { 10u8 }, 2) < 0x1400_0000u64
            && spec_ymm_q(cur, if use_sv { 11u8 } else { 10u8 }, 3) < 0x1400_0000u64,
        ({
            let o = (cur.rip as int) - (base as int);
            let mv: u8 = if use_sv { 0x25u8 } else { 0x2du8 };
            let dk: u8 = (5 + k) as u8;
            code[o] == 0xc5u8 && code[o + 1] == mv && code[o + 2] == 0xf4u8 && code[o + 3] == spec_modrm_byte(3u8, 12u8, hi)
            && if k < 3 {
                code[o + 4] == 0xc5u8 && code[o + 5] == 0x9du8 && code[o + 6] == 0xd4u8 && code[o + 7] == spec_modrm_byte(3u8, dk, dk)
            } else {
                code[o + 4] == 0xc4u8 && code[o + 5] == 0x41u8
                    && code[o + 6] == (if k == 3 { 0x3du8 } else { 0x35u8 }) && code[o + 7] == 0xd4u8 && code[o + 8] == spec_modrm_byte(3u8, dk, 12u8)
            }
        }),
    ensures
        spec_exec_n(code, base, exts, s, (k * 2 + 2) as nat) == Some(nxt),
        nxt.regs == cur.regs, nxt.flags == cur.flags, nxt.mem == cur.mem, nxt.ymm.len() == 512, spec_perms_eq(cur, nxt),
        nxt.rip == cur.rip.wrapping_add(if k < 3 { 8u64 } else { 9u64 }),
        forall|r: u8, l: int| r < 16u8 && r != 12u8 && r != (5 + k) as u8 && 0 <= l < 4 ==> #[trigger] spec_ymm_q(nxt, r, l) == spec_ymm_q(cur, r, l),
        ({
            let sr: u8 = if use_sv { 11u8 } else { 10u8 };
            let dk: u8 = (5 + k) as u8;
            spec_ymm_4q_v(nxt, dk,
                spec_ymm_q(cur, dk, 0).wrapping_add(spec_ymm_q(cur, hi, 0).wrapping_mul(spec_ymm_q(cur, sr, 0))),
                spec_ymm_q(cur, dk, 1).wrapping_add(spec_ymm_q(cur, hi, 1).wrapping_mul(spec_ymm_q(cur, sr, 1))),
                spec_ymm_q(cur, dk, 2).wrapping_add(spec_ymm_q(cur, hi, 2).wrapping_mul(spec_ymm_q(cur, sr, 2))),
                spec_ymm_q(cur, dk, 3).wrapping_add(spec_ymm_q(cur, hi, 3).wrapping_mul(spec_ymm_q(cur, sr, 3))))
        }),
{
    let sr: u8 = if use_sv { 11u8 } else { 10u8 };
    let dk: u8 = (5 + k) as u8;
    assert(forall|l: int| 0 <= l < 4 ==> spec_ymm_q64(cur, hi, l) == #[trigger] spec_ymm_q(cur, hi, l)
        && spec_ymm_q64(cur, sr, l) == spec_ymm_q(cur, sr, l)
        && spec_ymm_q64(cur, dk, l) == spec_ymm_q(cur, dk, l)) by { reveal(spec_ymm_q); };
    let t1 = step_alu_rr(code, base, exts[k * 2], cur, SimdAluOp::Vpmuludq, 0xf4u8, true, 12u8, sr, hi);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_q64(t1, 12u8, l) == spec_ymm_q64(cur, hi, l).wrapping_mul(spec_ymm_q64(cur, sr, l)) by {
        let x = spec_ymm_q64(cur, sr, l); let y = spec_ymm_q64(cur, hi, l);
        assert((x & 0xffff_ffffu64) == x && (y & 0xffff_ffffu64) == y) by (bit_vector) requires x < 0x1400_0000u64, y < 0x0800_0000u64;
    };
    lemma_chain1(code, base, exts, s, cur, t1, (k * 2) as nat);
    let t2 = if k < 3 {
        step_alu_rr(code, base, exts[k * 2 + 1], t1, SimdAluOp::Vpaddq, 0xd4u8, true, dk, 12u8, dk)
    } else {
        step_alu_rr(code, base, exts[k * 2 + 1], t1, SimdAluOp::Vpaddq, 0xd4u8, true, dk, dk, 12u8)
    };
    lemma_chain1(code, base, exts, s, t1, t2, (k * 2 + 1) as nat);
    assert(forall|r: u8, l: int| r < 16u8 && r != 12u8 && r != dk && 0 <= l < 4 ==> #[trigger] spec_ymm_q(t2, r, l) == spec_ymm_q(cur, r, l)) by {
        reveal(spec_ymm_q);
    };
    assert(spec_ymm_4q_v(t2, dk,
        spec_ymm_q(cur, dk, 0).wrapping_add(spec_ymm_q(cur, hi, 0).wrapping_mul(spec_ymm_q(cur, sr, 0))),
        spec_ymm_q(cur, dk, 1).wrapping_add(spec_ymm_q(cur, hi, 1).wrapping_mul(spec_ymm_q(cur, sr, 1))),
        spec_ymm_q(cur, dk, 2).wrapping_add(spec_ymm_q(cur, hi, 2).wrapping_mul(spec_ymm_q(cur, sr, 2))),
        spec_ymm_q(cur, dk, 3).wrapping_add(spec_ymm_q(cur, hi, 3).wrapping_mul(spec_ymm_q(cur, sr, 3))))) by {
        reveal(spec_ymm_q);
    };
    t2
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_mul5_mac_col(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    h0_i: u8, h1_i: u8, h2_i: u8, h3_i: u8, h4_i: u8,
    u0: bool, u1: bool, u2: bool, u3: bool, u4: bool,
    d0: Limb5, d1: Limb5, d2: Limb5, d3: Limb5,
    h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
    r0: u64, r1: u64, r2: u64, r3: u64, s0_v: u64, s1_v: u64, s2_v: u64, s3_v: u64,
) -> (s_out: SpecConcreteState)
    requires
        code.len() <= usize::MAX as int,
        (base as nat) + (code.len() as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 10,
        h0_i < 5u8 && h1_i < 5u8 && h2_i < 5u8 && h3_i < 5u8 && h4_i < 5u8,
        spec_limb5_lt(h0, 0x0800_0000u64) && spec_limb5_lt(h1, 0x0800_0000u64)
            && spec_limb5_lt(h2, 0x0800_0000u64) && spec_limb5_lt(h3, 0x0800_0000u64),
        r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64 && r3 < 0x0400_0000u64,
        s0_v < 0x1400_0000u64 && s1_v < 0x1400_0000u64 && s2_v < 0x1400_0000u64 && s3_v < 0x1400_0000u64,
        spec_ymms_5_v(s, 0u8, h0, h1, h2, h3), spec_ymms_5_v(s, 5u8, d0, d1, d2, d3),
        spec_ymm_4q_v(s, 10u8, r0, r1, r2, r3), spec_ymm_4q_v(s, 11u8, s0_v, s1_v, s2_v, s3_v),
        (s.rip as int) >= (base as int), (s.rip as int) - (base as int) + 42 <= code.len(),
        ({
            let o = (s.rip as int) - (base as int);
            let m0: u8 = if u0 { 0x25u8 } else { 0x2du8 };
            let m1: u8 = if u1 { 0x25u8 } else { 0x2du8 };
            let m2: u8 = if u2 { 0x25u8 } else { 0x2du8 };
            let m3: u8 = if u3 { 0x25u8 } else { 0x2du8 };
            let m4: u8 = if u4 { 0x25u8 } else { 0x2du8 };
            code[o] == 0xc5u8 && code[o + 1] == m0 && code[o + 2] == 0xf4u8 && code[o + 3] == spec_modrm_byte(3u8, 12u8, h0_i)
            && code[o + 4] == 0xc5u8 && code[o + 5] == 0x9du8 && code[o + 6] == 0xd4u8 && code[o + 7] == 0xedu8
            && code[o + 8] == 0xc5u8 && code[o + 9] == m1 && code[o + 10] == 0xf4u8 && code[o + 11] == spec_modrm_byte(3u8, 12u8, h1_i)
            && code[o + 12] == 0xc5u8 && code[o + 13] == 0x9du8 && code[o + 14] == 0xd4u8 && code[o + 15] == 0xf6u8
            && code[o + 16] == 0xc5u8 && code[o + 17] == m2 && code[o + 18] == 0xf4u8 && code[o + 19] == spec_modrm_byte(3u8, 12u8, h2_i)
            && code[o + 20] == 0xc5u8 && code[o + 21] == 0x9du8 && code[o + 22] == 0xd4u8 && code[o + 23] == 0xffu8
            && code[o + 24] == 0xc5u8 && code[o + 25] == m3 && code[o + 26] == 0xf4u8 && code[o + 27] == spec_modrm_byte(3u8, 12u8, h3_i)
            && code[o + 28] == 0xc4u8 && code[o + 29] == 0x41u8 && code[o + 30] == 0x3du8 && code[o + 31] == 0xd4u8 && code[o + 32] == 0xc4u8
            && code[o + 33] == 0xc5u8 && code[o + 34] == m4 && code[o + 35] == 0xf4u8 && code[o + 36] == spec_modrm_byte(3u8, 12u8, h4_i)
            && code[o + 37] == 0xc4u8 && code[o + 38] == 0x41u8 && code[o + 39] == 0x35u8 && code[o + 40] == 0xd4u8 && code[o + 41] == 0xccu8
        }),
    ensures
        spec_exec_n(code, base, exts, s, 10) == Some(s_out),
        s_out.regs == s.regs, s_out.flags == s.flags, s_out.mem == s.mem, s_out.ymm.len() == 512, spec_perms_eq(s, s_out),
        s_out.rip == s.rip.wrapping_add(42u64),
        forall|r: u8, l: int| (r < 5u8 || r == 14u8 || r == 15u8) && 0 <= l < 4 ==> #[trigger] spec_ymm_q(s_out, r, l) == spec_ymm_q(s, r, l),
        spec_ymms_5_v(s_out, 5u8,
            (d0.0.wrapping_add(spec_ymm_q(s, h0_i, 0).wrapping_mul(if u0 { s0_v } else { r0 })),
             d0.1.wrapping_add(spec_ymm_q(s, h1_i, 0).wrapping_mul(if u1 { s0_v } else { r0 })),
             d0.2.wrapping_add(spec_ymm_q(s, h2_i, 0).wrapping_mul(if u2 { s0_v } else { r0 })),
             d0.3.wrapping_add(spec_ymm_q(s, h3_i, 0).wrapping_mul(if u3 { s0_v } else { r0 })),
             d0.4.wrapping_add(spec_ymm_q(s, h4_i, 0).wrapping_mul(if u4 { s0_v } else { r0 }))),
            (d1.0.wrapping_add(spec_ymm_q(s, h0_i, 1).wrapping_mul(if u0 { s1_v } else { r1 })),
             d1.1.wrapping_add(spec_ymm_q(s, h1_i, 1).wrapping_mul(if u1 { s1_v } else { r1 })),
             d1.2.wrapping_add(spec_ymm_q(s, h2_i, 1).wrapping_mul(if u2 { s1_v } else { r1 })),
             d1.3.wrapping_add(spec_ymm_q(s, h3_i, 1).wrapping_mul(if u3 { s1_v } else { r1 })),
             d1.4.wrapping_add(spec_ymm_q(s, h4_i, 1).wrapping_mul(if u4 { s1_v } else { r1 }))),
            (d2.0.wrapping_add(spec_ymm_q(s, h0_i, 2).wrapping_mul(if u0 { s2_v } else { r2 })),
             d2.1.wrapping_add(spec_ymm_q(s, h1_i, 2).wrapping_mul(if u1 { s2_v } else { r2 })),
             d2.2.wrapping_add(spec_ymm_q(s, h2_i, 2).wrapping_mul(if u2 { s2_v } else { r2 })),
             d2.3.wrapping_add(spec_ymm_q(s, h3_i, 2).wrapping_mul(if u3 { s2_v } else { r2 })),
             d2.4.wrapping_add(spec_ymm_q(s, h4_i, 2).wrapping_mul(if u4 { s2_v } else { r2 }))),
            (d3.0.wrapping_add(spec_ymm_q(s, h0_i, 3).wrapping_mul(if u0 { s3_v } else { r3 })),
             d3.1.wrapping_add(spec_ymm_q(s, h1_i, 3).wrapping_mul(if u1 { s3_v } else { r3 })),
             d3.2.wrapping_add(spec_ymm_q(s, h2_i, 3).wrapping_mul(if u2 { s3_v } else { r3 })),
             d3.3.wrapping_add(spec_ymm_q(s, h3_i, 3).wrapping_mul(if u3 { s3_v } else { r3 })),
             d3.4.wrapping_add(spec_ymm_q(s, h4_i, 3).wrapping_mul(if u4 { s3_v } else { r3 })))),
{
    let c1 = step_mul5_mac_one(code, base, exts, s, s, 0, h0_i, u0);
    let c2 = step_mul5_mac_one(code, base, exts, s, c1, 1, h1_i, u1);
    let c3 = step_mul5_mac_one(code, base, exts, s, c2, 2, h2_i, u2);
    let c4 = step_mul5_mac_one(code, base, exts, s, c3, 3, h3_i, u3);
    let c5 = step_mul5_mac_one(code, base, exts, s, c4, 4, h4_i, u4);
    c5
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_mul5_load_vec(
    code: Seq<u8>, base: u64, ext: ExtStepInput, s: SpecConcreteState,
    is_bcast: bool, dst: u8, disp: u32, sched_ptr: u64,
) -> (s1: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, (dst == 10u8 || dst == 11u8),
        spec_reg64(s, REG_RDX) == sched_ptr,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, sched_ptr, 288nat),
        disp <= 256u32, (s.rip as int) >= (base as int),
        ({
            let off = (s.rip as int) - (base as int);
            let dk: u8 = if disp == 0u32 { 0u8 } else if disp < 128u32 { 1u8 } else { 2u8 };
            let dlen: int = if dk == 0u8 { 0 } else if dk == 1u8 { 1 } else { 4 };
            if is_bcast {
                off + 5 + dlen <= code.len() && code[off] == 0xc4u8 && code[off + 1] == 0x62u8
                    && code[off + 2] == 0x7du8 && code[off + 3] == 0x59u8 && code[off + 4] == spec_modrm_byte(dk, dst, REG_RDX)
                    && (dk != 1u8 || code[off + 5] == disp as u8)
                    && (dk != 2u8 || (code[off + 5] == (disp % 256u32) as u8 && code[off + 6] == (disp / 256u32) as u8 && code[off + 7] == 0u8 && code[off + 8] == 0u8))
            } else {
                off + 4 + dlen <= code.len() && code[off] == 0xc5u8 && code[off + 1] == 0x7eu8
                    && code[off + 2] == 0x6fu8 && code[off + 3] == spec_modrm_byte(dk, dst, REG_RDX)
                    && (dk != 1u8 || code[off + 4] == disp as u8)
                    && (dk != 2u8 || (code[off + 4] == (disp % 256u32) as u8 && code[off + 5] == (disp / 256u32) as u8 && code[off + 6] == 0u8 && code[off + 7] == 0u8))
            }
        }),
    ensures
        spec_step_bytes(code, base, ext, s) == Some(s1),
        s1.regs == s.regs, s1.flags == s.flags, s1.mem == s.mem, s1.ymm.len() == 512, spec_perms_eq(s, s1),
        s1.rip == s.rip.wrapping_add(((if is_bcast { 5int } else { 4int }) + (if disp == 0u32 { 0int } else if disp < 128u32 { 1int } else { 4int })) as u64),
        forall|r: u8, l: int| r < 16u8 && r != dst && 0 <= l < 4 ==> #[trigger] spec_ymm_q(s1, r, l) == spec_ymm_q(s, r, l),
        spec_ymm_4q_v(s1, dst,
            spec_read_u64_mem(s.mem, (sched_ptr + disp as u64) as u64),
            spec_read_u64_mem(s.mem, (sched_ptr + (disp as u64) + (if is_bcast { 0u64 } else { 8u64 })) as u64),
            spec_read_u64_mem(s.mem, (sched_ptr + (disp as u64) + (if is_bcast { 0u64 } else { 16u64 })) as u64),
            spec_read_u64_mem(s.mem, (sched_ptr + (disp as u64) + (if is_bcast { 0u64 } else { 24u64 })) as u64)),
{
    let ea = (sched_ptr + disp as u64) as u64;
    let dk: u8 = if disp == 0u32 { 0u8 } else if disp < 128u32 { 1u8 } else { 2u8 };
    let s1 = if is_bcast {
        let ilen: usize = if dk == 0u8 { 5usize } else if dk == 1u8 { 6usize } else { 9usize };
        lemma_mem_range_readable_subrange(s, sched_ptr, 288, ea, 8);
        assert((0u8 | 0x62u8) == 0x62u8) by (bit_vector);
        if dk == 2u8 {
            assert((disp & 0xffu32) == disp % 256u32 && ((disp >> 8u32) & 0xffu32) == disp / 256u32) by (bit_vector) requires disp <= 256u32;
        }
        lemma_decode_vex3_vpbroadcastq_mem_base(code, (s.rip as int) - (base as int), s.rip, dst, REG_RDX, disp as i64, ilen);
        lemma_step_vpbroadcastq_mem(code, base, ext, s, ilen, dst, REG_RDX, disp as i64, ea)
    } else {
        lemma_mem_range_readable_subrange(s, sched_ptr, 288, ea, 32);
        step_vmovdqu_load_256(code, base, ext, s, dst, REG_RDX, dk, disp, ea)
    };
    assert(forall|r: u8, l: int| r < 16u8 && r != dst && 0 <= l < 4 ==> #[trigger] spec_ymm_q(s1, r, l) == spec_ymm_q(s, r, l)) by {
        reveal(spec_ymm_q);
    };
    assert(spec_ymm_4q_v(s1, dst,
        spec_read_u64_mem(s.mem, (sched_ptr + disp as u64) as u64),
        spec_read_u64_mem(s.mem, (sched_ptr + (disp as u64) + (if is_bcast { 0u64 } else { 8u64 })) as u64),
        spec_read_u64_mem(s.mem, (sched_ptr + (disp as u64) + (if is_bcast { 0u64 } else { 16u64 })) as u64),
        spec_read_u64_mem(s.mem, (sched_ptr + (disp as u64) + (if is_bcast { 0u64 } else { 24u64 })) as u64))) by {
        reveal(spec_ymm_q);
    };
    s1
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_mul5_col0_one(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState, cur: SpecConcreteState, k: int,
) -> (nxt: SpecConcreteState)
    requires
        0 <= k < 5, code.len() <= usize::MAX as int,
        (base as nat) + (code.len() as nat) <= 0x1_0000_0000_0000_0000nat,
        cur.regs.len() == 128, cur.ymm.len() == 512, exts.len() >= k + 2,
        spec_exec_n(code, base, exts, s, (1 + k) as nat) == Some(cur),
        (cur.rip as int) >= (base as int), (cur.rip as int) - (base as int) + 4 <= code.len(),
        spec_ymm_q(cur, 10u8, 0) < 0x0400_0000u64 && spec_ymm_q(cur, 10u8, 1) < 0x0400_0000u64
            && spec_ymm_q(cur, 10u8, 2) < 0x0400_0000u64 && spec_ymm_q(cur, 10u8, 3) < 0x0400_0000u64,
        spec_ymm_q(cur, k as u8, 0) < 0x0800_0000u64 && spec_ymm_q(cur, k as u8, 1) < 0x0800_0000u64
            && spec_ymm_q(cur, k as u8, 2) < 0x0800_0000u64 && spec_ymm_q(cur, k as u8, 3) < 0x0800_0000u64,
        ({
            let o = (cur.rip as int) - (base as int);
            let dk = (5 + k) as u8;
            code[o] == 0xc5u8 && code[o + 1] == (if dk < 8u8 { 0xadu8 } else { 0x2du8 })
                && code[o + 2] == 0xf4u8 && code[o + 3] == spec_modrm_byte(3u8, dk, k as u8)
        }),
    ensures
        spec_exec_n(code, base, exts, s, (2 + k) as nat) == Some(nxt),
        nxt.regs == cur.regs, nxt.flags == cur.flags, nxt.mem == cur.mem, nxt.ymm.len() == 512, spec_perms_eq(cur, nxt),
        nxt.rip == cur.rip.wrapping_add(4u64),
        forall|r: u8, l: int| r < 16u8 && r != (5 + k) as u8 && 0 <= l < 4 ==> #[trigger] spec_ymm_q(nxt, r, l) == spec_ymm_q(cur, r, l),
        spec_ymm_4q_v(nxt, (5 + k) as u8,
            spec_ymm_q(cur, k as u8, 0).wrapping_mul(spec_ymm_q(cur, 10u8, 0)),
            spec_ymm_q(cur, k as u8, 1).wrapping_mul(spec_ymm_q(cur, 10u8, 1)),
            spec_ymm_q(cur, k as u8, 2).wrapping_mul(spec_ymm_q(cur, 10u8, 2)),
            spec_ymm_q(cur, k as u8, 3).wrapping_mul(spec_ymm_q(cur, 10u8, 3))),
{
    assert(forall|l: int| 0 <= l < 4 ==> spec_ymm_q64(cur, 10u8, l) == #[trigger] spec_ymm_q(cur, 10u8, l)
        && spec_ymm_q64(cur, k as u8, l) == spec_ymm_q(cur, k as u8, l)) by { reveal(spec_ymm_q); };
    let nxt = step_alu_rr(code, base, exts[1 + k], cur, SimdAluOp::Vpmuludq, 0xf4u8, true, (5 + k) as u8, 10u8, k as u8);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_q64(nxt, (5 + k) as u8, l) == spec_ymm_q64(cur, k as u8, l).wrapping_mul(spec_ymm_q64(cur, 10u8, l)) by {
        let x = spec_ymm_q64(cur, 10u8, l); let y = spec_ymm_q64(cur, k as u8, l);
        assert((x & 0xffff_ffffu64) == x && (y & 0xffff_ffffu64) == y) by (bit_vector) requires x < 0x0400_0000u64, y < 0x0800_0000u64;
    };
    lemma_chain1(code, base, exts, s, cur, nxt, (1 + k) as nat);
    assert(forall|r: u8, l: int| r < 16u8 && r != (5 + k) as u8 && 0 <= l < 4 ==> #[trigger] spec_ymm_q(nxt, r, l) == spec_ymm_q(cur, r, l)) by {
        reveal(spec_ymm_q);
    };
    assert(spec_ymm_4q_v(nxt, (5 + k) as u8,
        spec_ymm_q(cur, k as u8, 0).wrapping_mul(spec_ymm_q(cur, 10u8, 0)),
        spec_ymm_q(cur, k as u8, 1).wrapping_mul(spec_ymm_q(cur, 10u8, 1)),
        spec_ymm_q(cur, k as u8, 2).wrapping_mul(spec_ymm_q(cur, 10u8, 2)),
        spec_ymm_q(cur, k as u8, 3).wrapping_mul(spec_ymm_q(cur, 10u8, 3)))) by {
        reveal(spec_ymm_q);
    };
    nxt
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn mul5_col_load_and_mac(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    is_bcast: bool, sched_ptr: u64, col: int,
    h0_i: u8, h1_i: u8, h2_i: u8, h3_i: u8, h4_i: u8,
    u0: bool, u1: bool, u2: bool, u3: bool, u4: bool,
    d0: Limb5, d1: Limb5, d2: Limb5, d3: Limb5,
    h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
    r0: u64, r1: u64, r2: u64, r3: u64,
) -> (s_out: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        1 <= col <= 4, s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 12,
        spec_reg64(s, REG_RDX) == sched_ptr,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, sched_ptr, 288nat),
        (col == 1 && h0_i == 4u8 && h1_i == 0u8 && h2_i == 1u8 && h3_i == 2u8 && h4_i == 3u8 && u0 && !u1 && !u2 && !u3 && !u4
            && s.rip == (base + (if is_bcast { 291u64 } else { 774u64 })) as u64)
        || (col == 2 && h0_i == 3u8 && h1_i == 4u8 && h2_i == 0u8 && h3_i == 1u8 && h4_i == 2u8 && u0 && u1 && !u2 && !u3 && !u4
            && s.rip == (base + (if is_bcast { 348u64 } else { 829u64 })) as u64)
        || (col == 3 && h0_i == 2u8 && h1_i == 3u8 && h2_i == 4u8 && h3_i == 0u8 && h4_i == 1u8 && u0 && u1 && u2 && !u3 && !u4
            && s.rip == (base + (if is_bcast { 405u64 } else { 884u64 })) as u64)
        || (col == 4 && h0_i == 1u8 && h1_i == 2u8 && h2_i == 3u8 && h3_i == 4u8 && h4_i == 0u8 && u0 && u1 && u2 && u3 && !u4
            && s.rip == (base + (if is_bcast { 462u64 } else { 939u64 })) as u64),
        spec_limb5_lt(h0, 0x0800_0000u64) && spec_limb5_lt(h1, 0x0800_0000u64)
            && spec_limb5_lt(h2, 0x0800_0000u64) && spec_limb5_lt(h3, 0x0800_0000u64),
        r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64 && r3 < 0x0400_0000u64,
        spec_ymms_5_v(s, 0u8, h0, h1, h2, h3), spec_ymms_5_v(s, 5u8, d0, d1, d2, d3),
        spec_read_u64_mem(s.mem, (sched_ptr + (col * 32) as u64) as u64) == r0,
        spec_read_u64_mem(s.mem, (sched_ptr + (col * 32) as u64 + (if is_bcast { 0u64 } else { 8u64 })) as u64) == r1,
        spec_read_u64_mem(s.mem, (sched_ptr + (col * 32) as u64 + (if is_bcast { 0u64 } else { 16u64 })) as u64) == r2,
        spec_read_u64_mem(s.mem, (sched_ptr + (col * 32) as u64 + (if is_bcast { 0u64 } else { 24u64 })) as u64) == r3,
        spec_read_u64_mem(s.mem, (sched_ptr + (128 + col * 32) as u64) as u64) == (r0 * 5u64) as u64,
        spec_read_u64_mem(s.mem, (sched_ptr + (128 + col * 32) as u64 + (if is_bcast { 0u64 } else { 8u64 })) as u64) == (r1 * 5u64) as u64,
        spec_read_u64_mem(s.mem, (sched_ptr + (128 + col * 32) as u64 + (if is_bcast { 0u64 } else { 16u64 })) as u64) == (r2 * 5u64) as u64,
        spec_read_u64_mem(s.mem, (sched_ptr + (128 + col * 32) as u64 + (if is_bcast { 0u64 } else { 24u64 })) as u64) == (r3 * 5u64) as u64,
    ensures
        spec_exec_n(code, base, exts, s, 12) == Some(s_out),
        s_out.regs == s.regs, s_out.flags == s.flags, s_out.mem == s.mem, s_out.ymm.len() == 512, spec_perms_eq(s, s_out),
        s_out.rip == (base + (
            if col == 1 { if is_bcast { 348u64 } else { 829u64 } }
            else if col == 2 { if is_bcast { 405u64 } else { 884u64 } }
            else if col == 3 { if is_bcast { 462u64 } else { 939u64 } }
            else { if is_bcast { 522u64 } else { 997u64 } }
        )) as u64,
        forall|r: u8, l: int| (r < 5u8 || r == 14u8 || r == 15u8) && 0 <= l < 4 ==> #[trigger] spec_ymm_q(s_out, r, l) == spec_ymm_q(s, r, l),
        ({
            let s0_v = (r0 * 5u64) as u64; let s1_v = (r1 * 5u64) as u64;
            let s2_v = (r2 * 5u64) as u64; let s3_v = (r3 * 5u64) as u64;
            spec_ymms_5_v(s_out, 5u8,
                (d0.0.wrapping_add(spec_ymm_q(s, h0_i, 0).wrapping_mul(if u0 { s0_v } else { r0 })),
                 d0.1.wrapping_add(spec_ymm_q(s, h1_i, 0).wrapping_mul(if u1 { s0_v } else { r0 })),
                 d0.2.wrapping_add(spec_ymm_q(s, h2_i, 0).wrapping_mul(if u2 { s0_v } else { r0 })),
                 d0.3.wrapping_add(spec_ymm_q(s, h3_i, 0).wrapping_mul(if u3 { s0_v } else { r0 })),
                 d0.4.wrapping_add(spec_ymm_q(s, h4_i, 0).wrapping_mul(if u4 { s0_v } else { r0 }))),
                (d1.0.wrapping_add(spec_ymm_q(s, h0_i, 1).wrapping_mul(if u0 { s1_v } else { r1 })),
                 d1.1.wrapping_add(spec_ymm_q(s, h1_i, 1).wrapping_mul(if u1 { s1_v } else { r1 })),
                 d1.2.wrapping_add(spec_ymm_q(s, h2_i, 1).wrapping_mul(if u2 { s1_v } else { r1 })),
                 d1.3.wrapping_add(spec_ymm_q(s, h3_i, 1).wrapping_mul(if u3 { s1_v } else { r1 })),
                 d1.4.wrapping_add(spec_ymm_q(s, h4_i, 1).wrapping_mul(if u4 { s1_v } else { r1 }))),
                (d2.0.wrapping_add(spec_ymm_q(s, h0_i, 2).wrapping_mul(if u0 { s2_v } else { r2 })),
                 d2.1.wrapping_add(spec_ymm_q(s, h1_i, 2).wrapping_mul(if u1 { s2_v } else { r2 })),
                 d2.2.wrapping_add(spec_ymm_q(s, h2_i, 2).wrapping_mul(if u2 { s2_v } else { r2 })),
                 d2.3.wrapping_add(spec_ymm_q(s, h3_i, 2).wrapping_mul(if u3 { s2_v } else { r2 })),
                 d2.4.wrapping_add(spec_ymm_q(s, h4_i, 2).wrapping_mul(if u4 { s2_v } else { r2 }))),
                (d3.0.wrapping_add(spec_ymm_q(s, h0_i, 3).wrapping_mul(if u0 { s3_v } else { r3 })),
                 d3.1.wrapping_add(spec_ymm_q(s, h1_i, 3).wrapping_mul(if u1 { s3_v } else { r3 })),
                 d3.2.wrapping_add(spec_ymm_q(s, h2_i, 3).wrapping_mul(if u2 { s3_v } else { r3 })),
                 d3.3.wrapping_add(spec_ymm_q(s, h3_i, 3).wrapping_mul(if u3 { s3_v } else { r3 })),
                 d3.4.wrapping_add(spec_ymm_q(s, h4_i, 3).wrapping_mul(if u4 { s3_v } else { r3 }))))
        }),
{
    lemma_reveal_poly_avx2_code(code);
    let rd = (col * 32) as u32; let sd = (128 + col * 32) as u32;
    let ca = step_mul5_load_vec(code, base, exts[0], s, is_bcast, 10u8, rd, sched_ptr);
    lemma_exec_one(code, base, exts, 0, s, ca);
    let cb = step_mul5_load_vec(code, base, exts[1], ca, is_bcast, 11u8, sd, sched_ptr);
    lemma_chain1(code, base, exts, s, ca, cb, 1);
    let c_out = step_mul5_mac_col(code, base, exts.subrange(2, 12), cb,
        h0_i, h1_i, h2_i, h3_i, h4_i, u0, u1, u2, u3, u4,
        d0, d1, d2, d3, h0, h1, h2, h3, r0, r1, r2, r3,
        (r0 * 5u64) as u64, (r1 * 5u64) as u64, (r2 * 5u64) as u64, (r3 * 5u64) as u64);
    lemma_chain_sub(code, base, exts, s, cb, c_out, 2, 10);
    c_out
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn mul5_col0_load_and_mul(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    is_bcast: bool, sched_ptr: u64, h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
    r0: u64, r1: u64, r2: u64, r3: u64,
) -> (c: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 6,
        s.rip == (base + (if is_bcast { 266u64 } else { 750u64 })) as u64,
        spec_reg64(s, REG_RDX) == sched_ptr,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, sched_ptr, 288nat),
        spec_limb5_lt(h0, 0x0800_0000u64) && spec_limb5_lt(h1, 0x0800_0000u64)
            && spec_limb5_lt(h2, 0x0800_0000u64) && spec_limb5_lt(h3, 0x0800_0000u64),
        r0 < 0x0400_0000u64 && r1 < 0x0400_0000u64 && r2 < 0x0400_0000u64 && r3 < 0x0400_0000u64,
        spec_ymms_5_v(s, 0u8, h0, h1, h2, h3),
        spec_read_u64_mem(s.mem, sched_ptr) == r0,
        spec_read_u64_mem(s.mem, (sched_ptr + (if is_bcast { 0u64 } else { 8u64 })) as u64) == r1,
        spec_read_u64_mem(s.mem, (sched_ptr + (if is_bcast { 0u64 } else { 16u64 })) as u64) == r2,
        spec_read_u64_mem(s.mem, (sched_ptr + (if is_bcast { 0u64 } else { 24u64 })) as u64) == r3,
    ensures
        spec_exec_n(code, base, exts, s, 6) == Some(c),
        c.regs == s.regs, c.flags == s.flags, c.mem == s.mem, c.ymm.len() == 512, spec_perms_eq(s, c),
        c.rip == (base + (if is_bcast { 291u64 } else { 774u64 })) as u64,
        forall|r: u8, l: int| (r < 5u8 || r == 14u8 || r == 15u8) && 0 <= l < 4 ==> #[trigger] spec_ymm_q(c, r, l) == spec_ymm_q(s, r, l),
        spec_ymms_5_v(c, 5u8,
            (h0.0.wrapping_mul(r0), h0.1.wrapping_mul(r0), h0.2.wrapping_mul(r0), h0.3.wrapping_mul(r0), h0.4.wrapping_mul(r0)),
            (h1.0.wrapping_mul(r1), h1.1.wrapping_mul(r1), h1.2.wrapping_mul(r1), h1.3.wrapping_mul(r1), h1.4.wrapping_mul(r1)),
            (h2.0.wrapping_mul(r2), h2.1.wrapping_mul(r2), h2.2.wrapping_mul(r2), h2.3.wrapping_mul(r2), h2.4.wrapping_mul(r2)),
            (h3.0.wrapping_mul(r3), h3.1.wrapping_mul(r3), h3.2.wrapping_mul(r3), h3.3.wrapping_mul(r3), h3.4.wrapping_mul(r3))),
{
    lemma_reveal_poly_avx2_code(code);
    let t1 = step_mul5_load_vec(code, base, exts[0], s, is_bcast, 10u8, 0u32, sched_ptr);
    lemma_exec_one(code, base, exts, 0, s, t1);
    let m1 = step_mul5_col0_one(code, base, exts, s, t1, 0);
    let m2 = step_mul5_col0_one(code, base, exts, s, m1, 1);
    let m3 = step_mul5_col0_one(code, base, exts, s, m2, 2);
    let m4 = step_mul5_col0_one(code, base, exts, s, m3, 3);
    let m5 = step_mul5_col0_one(code, base, exts, s, m4, 4);
    m5
}

proof fn lemma_sched_col_mem(mem: Map<u64, u8>, sched_ptr: u64, sched: Seq<u8>, col: int, is_bcast: bool)
    requires
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat,
        sched == spec_mem_bytes(mem, sched_ptr, 288nat),
        spec_poly1305_r4_sched_wf(sched),
        1 <= col <= 4,
    ensures ({
        let r0 = spec_read_u64_le(sched, col * 32 + 0);
        let r1 = if is_bcast { r0 } else { spec_read_u64_le(sched, col * 32 + 8) };
        let r2 = if is_bcast { r0 } else { spec_read_u64_le(sched, col * 32 + 16) };
        let r3 = if is_bcast { r0 } else { spec_read_u64_le(sched, col * 32 + 24) };
        spec_read_u64_mem(mem, (sched_ptr + (col * 32) as u64) as u64) == r0
            && spec_read_u64_mem(mem, (sched_ptr + (col * 32) as u64 + (if is_bcast { 0u64 } else { 8u64 })) as u64) == r1
            && spec_read_u64_mem(mem, (sched_ptr + (col * 32) as u64 + (if is_bcast { 0u64 } else { 16u64 })) as u64) == r2
            && spec_read_u64_mem(mem, (sched_ptr + (col * 32) as u64 + (if is_bcast { 0u64 } else { 24u64 })) as u64) == r3
            && spec_read_u64_mem(mem, (sched_ptr + (128 + col * 32) as u64) as u64) == (r0 * 5u64) as u64
            && spec_read_u64_mem(mem, (sched_ptr + (128 + col * 32) as u64 + (if is_bcast { 0u64 } else { 8u64 })) as u64) == (r1 * 5u64) as u64
            && spec_read_u64_mem(mem, (sched_ptr + (128 + col * 32) as u64 + (if is_bcast { 0u64 } else { 16u64 })) as u64) == (r2 * 5u64) as u64
            && spec_read_u64_mem(mem, (sched_ptr + (128 + col * 32) as u64 + (if is_bcast { 0u64 } else { 24u64 })) as u64) == (r3 * 5u64) as u64
    }),
{
    lemma_mem_bytes_read_u64_eq(mem, sched_ptr, 288nat, sched, col * 32 + 0);
    lemma_mem_bytes_read_u64_eq(mem, sched_ptr, 288nat, sched, col * 32 + 8);
    lemma_mem_bytes_read_u64_eq(mem, sched_ptr, 288nat, sched, col * 32 + 16);
    lemma_mem_bytes_read_u64_eq(mem, sched_ptr, 288nat, sched, col * 32 + 24);
    lemma_mem_bytes_read_u64_eq(mem, sched_ptr, 288nat, sched, 160 + (col - 1) * 32 + 0);
    lemma_mem_bytes_read_u64_eq(mem, sched_ptr, 288nat, sched, 160 + (col - 1) * 32 + 8);
    lemma_mem_bytes_read_u64_eq(mem, sched_ptr, 288nat, sched, 160 + (col - 1) * 32 + 16);
    lemma_mem_bytes_read_u64_eq(mem, sched_ptr, 288nat, sched, 160 + (col - 1) * 32 + 24);
    assert(spec_read_u64_le(sched, 160 + (col - 1) * 32 + 0int * 8) == spec_read_u64_le(sched, col * 32 + 0int * 8) * 5u64);
    assert(spec_read_u64_le(sched, 160 + (col - 1) * 32 + 1int * 8) == spec_read_u64_le(sched, col * 32 + 1int * 8) * 5u64);
    assert(spec_read_u64_le(sched, 160 + (col - 1) * 32 + 2int * 8) == spec_read_u64_le(sched, col * 32 + 2int * 8) * 5u64);
    assert(spec_read_u64_le(sched, 160 + (col - 1) * 32 + 3int * 8) == spec_read_u64_le(sched, col * 32 + 3int * 8) * 5u64);
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_mul5(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    is_bcast: bool, sched_ptr: u64, sched: Seq<u8>, h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
) -> (s1: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 54,
        s.rip == (base + (if is_bcast { 266u64 } else { 750u64 })) as u64,
        spec_reg64(s, REG_RDX) == sched_ptr,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, sched_ptr, 288nat),
        sched == spec_mem_bytes(s.mem, sched_ptr, 288nat), spec_poly1305_r4_sched_wf(sched),
        spec_limb5_lt(h0, 0x0800_0000u64) && spec_limb5_lt(h1, 0x0800_0000u64)
            && spec_limb5_lt(h2, 0x0800_0000u64) && spec_limb5_lt(h3, 0x0800_0000u64),
        spec_ymms_5_v(s, 0u8, h0, h1, h2, h3),
    ensures
        spec_exec_n(code, base, exts, s, 54) == Some(s1),
        s1.regs == s.regs, s1.flags == s.flags, s1.mem == s.mem, s1.ymm.len() == 512, spec_perms_eq(s, s1),
        s1.rip == (base + (if is_bcast { 522u64 } else { 997u64 })) as u64,
        spec_ymm_4q_v(s1, 14u8, spec_ymm_q(s, 14u8, 0), spec_ymm_q(s, 14u8, 1), spec_ymm_q(s, 14u8, 2), spec_ymm_q(s, 14u8, 3)),
        spec_ymm_4q_v(s1, 15u8, spec_ymm_q(s, 15u8, 0), spec_ymm_q(s, 15u8, 1), spec_ymm_q(s, 15u8, 2), spec_ymm_q(s, 15u8, 3)),
        ({
            let r4_l = spec_sched_lane_r(sched, 0);
            let r3_l = if is_bcast { r4_l } else { spec_sched_lane_r(sched, 1) };
            let r2_l = if is_bcast { r4_l } else { spec_sched_lane_r(sched, 2) };
            let r1_l = if is_bcast { r4_l } else { spec_sched_lane_r(sched, 3) };
            spec_ymms_5_v(s1, 5u8, spec_mul5_lane(h0, r4_l), spec_mul5_lane(h1, r3_l), spec_mul5_lane(h2, r2_l), spec_mul5_lane(h3, r1_l))
        }),
{
    lemma_sched_wf_lanes(sched);
    lemma_mem_bytes_read_u64_eq(s.mem, sched_ptr, 288nat, sched, 0);
    lemma_mem_bytes_read_u64_eq(s.mem, sched_ptr, 288nat, sched, 8);
    lemma_mem_bytes_read_u64_eq(s.mem, sched_ptr, 288nat, sched, 16);
    lemma_mem_bytes_read_u64_eq(s.mem, sched_ptr, 288nat, sched, 24);
    lemma_sched_col_mem(s.mem, sched_ptr, sched, 1, is_bcast);
    lemma_sched_col_mem(s.mem, sched_ptr, sched, 2, is_bcast);
    lemma_sched_col_mem(s.mem, sched_ptr, sched, 3, is_bcast);
    lemma_sched_col_mem(s.mem, sched_ptr, sched, 4, is_bcast);
    let r4_l = spec_sched_lane_r(sched, 0);
    let r3_l = if is_bcast { r4_l } else { spec_sched_lane_r(sched, 1) };
    let r2_l = if is_bcast { r4_l } else { spec_sched_lane_r(sched, 2) };
    let r1_l = if is_bcast { r4_l } else { spec_sched_lane_r(sched, 3) };
    let c = mul5_col0_load_and_mul(code, base, exts.subrange(0, 6), s, is_bcast, sched_ptr, h0, h1, h2, h3, r4_l.0, r3_l.0, r2_l.0, r1_l.0);
    lemma_exec_from_subrange(code, base, exts, 0, 6, s, 6);
    let a0 = (h0.0.wrapping_mul(r4_l.0), h0.1.wrapping_mul(r4_l.0), h0.2.wrapping_mul(r4_l.0), h0.3.wrapping_mul(r4_l.0), h0.4.wrapping_mul(r4_l.0));
    let a1 = (h1.0.wrapping_mul(r3_l.0), h1.1.wrapping_mul(r3_l.0), h1.2.wrapping_mul(r3_l.0), h1.3.wrapping_mul(r3_l.0), h1.4.wrapping_mul(r3_l.0));
    let a2 = (h2.0.wrapping_mul(r2_l.0), h2.1.wrapping_mul(r2_l.0), h2.2.wrapping_mul(r2_l.0), h2.3.wrapping_mul(r2_l.0), h2.4.wrapping_mul(r2_l.0));
    let a3 = (h3.0.wrapping_mul(r1_l.0), h3.1.wrapping_mul(r1_l.0), h3.2.wrapping_mul(r1_l.0), h3.3.wrapping_mul(r1_l.0), h3.4.wrapping_mul(r1_l.0));
    let c1 = mul5_col_load_and_mac(code, base, exts.subrange(6, 18), c, is_bcast, sched_ptr, 1,
        4, 0, 1, 2, 3, true, false, false, false, false, a0, a1, a2, a3, h0, h1, h2, h3, r4_l.1, r3_l.1, r2_l.1, r1_l.1);
    lemma_chain_sub(code, base, exts, s, c, c1, 6, 12);
    let b0 = (a0.0.wrapping_add(h0.4.wrapping_mul((r4_l.1 * 5u64) as u64)), a0.1.wrapping_add(h0.0.wrapping_mul(r4_l.1)), a0.2.wrapping_add(h0.1.wrapping_mul(r4_l.1)), a0.3.wrapping_add(h0.2.wrapping_mul(r4_l.1)), a0.4.wrapping_add(h0.3.wrapping_mul(r4_l.1)));
    let b1 = (a1.0.wrapping_add(h1.4.wrapping_mul((r3_l.1 * 5u64) as u64)), a1.1.wrapping_add(h1.0.wrapping_mul(r3_l.1)), a1.2.wrapping_add(h1.1.wrapping_mul(r3_l.1)), a1.3.wrapping_add(h1.2.wrapping_mul(r3_l.1)), a1.4.wrapping_add(h1.3.wrapping_mul(r3_l.1)));
    let b2 = (a2.0.wrapping_add(h2.4.wrapping_mul((r2_l.1 * 5u64) as u64)), a2.1.wrapping_add(h2.0.wrapping_mul(r2_l.1)), a2.2.wrapping_add(h2.1.wrapping_mul(r2_l.1)), a2.3.wrapping_add(h2.2.wrapping_mul(r2_l.1)), a2.4.wrapping_add(h2.3.wrapping_mul(r2_l.1)));
    let b3 = (a3.0.wrapping_add(h3.4.wrapping_mul((r1_l.1 * 5u64) as u64)), a3.1.wrapping_add(h3.0.wrapping_mul(r1_l.1)), a3.2.wrapping_add(h3.1.wrapping_mul(r1_l.1)), a3.3.wrapping_add(h3.2.wrapping_mul(r1_l.1)), a3.4.wrapping_add(h3.3.wrapping_mul(r1_l.1)));
    let c2 = mul5_col_load_and_mac(code, base, exts.subrange(18, 30), c1, is_bcast, sched_ptr, 2,
        3, 4, 0, 1, 2, true, true, false, false, false, b0, b1, b2, b3, h0, h1, h2, h3, r4_l.2, r3_l.2, r2_l.2, r1_l.2);
    lemma_chain_sub(code, base, exts, s, c1, c2, 18, 12);
    let e0 = (b0.0.wrapping_add(h0.3.wrapping_mul((r4_l.2 * 5u64) as u64)), b0.1.wrapping_add(h0.4.wrapping_mul((r4_l.2 * 5u64) as u64)), b0.2.wrapping_add(h0.0.wrapping_mul(r4_l.2)), b0.3.wrapping_add(h0.1.wrapping_mul(r4_l.2)), b0.4.wrapping_add(h0.2.wrapping_mul(r4_l.2)));
    let e1 = (b1.0.wrapping_add(h1.3.wrapping_mul((r3_l.2 * 5u64) as u64)), b1.1.wrapping_add(h1.4.wrapping_mul((r3_l.2 * 5u64) as u64)), b1.2.wrapping_add(h1.0.wrapping_mul(r3_l.2)), b1.3.wrapping_add(h1.1.wrapping_mul(r3_l.2)), b1.4.wrapping_add(h1.2.wrapping_mul(r3_l.2)));
    let e2 = (b2.0.wrapping_add(h2.3.wrapping_mul((r2_l.2 * 5u64) as u64)), b2.1.wrapping_add(h2.4.wrapping_mul((r2_l.2 * 5u64) as u64)), b2.2.wrapping_add(h2.0.wrapping_mul(r2_l.2)), b2.3.wrapping_add(h2.1.wrapping_mul(r2_l.2)), b2.4.wrapping_add(h2.2.wrapping_mul(r2_l.2)));
    let e3 = (b3.0.wrapping_add(h3.3.wrapping_mul((r1_l.2 * 5u64) as u64)), b3.1.wrapping_add(h3.4.wrapping_mul((r1_l.2 * 5u64) as u64)), b3.2.wrapping_add(h3.0.wrapping_mul(r1_l.2)), b3.3.wrapping_add(h3.1.wrapping_mul(r1_l.2)), b3.4.wrapping_add(h3.2.wrapping_mul(r1_l.2)));
    let c3 = mul5_col_load_and_mac(code, base, exts.subrange(30, 42), c2, is_bcast, sched_ptr, 3,
        2, 3, 4, 0, 1, true, true, true, false, false, e0, e1, e2, e3, h0, h1, h2, h3, r4_l.3, r3_l.3, r2_l.3, r1_l.3);
    lemma_chain_sub(code, base, exts, s, c2, c3, 30, 12);
    let f0 = (e0.0.wrapping_add(h0.2.wrapping_mul((r4_l.3 * 5u64) as u64)), e0.1.wrapping_add(h0.3.wrapping_mul((r4_l.3 * 5u64) as u64)), e0.2.wrapping_add(h0.4.wrapping_mul((r4_l.3 * 5u64) as u64)), e0.3.wrapping_add(h0.0.wrapping_mul(r4_l.3)), e0.4.wrapping_add(h0.1.wrapping_mul(r4_l.3)));
    let f1 = (e1.0.wrapping_add(h1.2.wrapping_mul((r3_l.3 * 5u64) as u64)), e1.1.wrapping_add(h1.3.wrapping_mul((r3_l.3 * 5u64) as u64)), e1.2.wrapping_add(h1.4.wrapping_mul((r3_l.3 * 5u64) as u64)), e1.3.wrapping_add(h1.0.wrapping_mul(r3_l.3)), e1.4.wrapping_add(h1.1.wrapping_mul(r3_l.3)));
    let f2 = (e2.0.wrapping_add(h2.2.wrapping_mul((r2_l.3 * 5u64) as u64)), e2.1.wrapping_add(h2.3.wrapping_mul((r2_l.3 * 5u64) as u64)), e2.2.wrapping_add(h2.4.wrapping_mul((r2_l.3 * 5u64) as u64)), e2.3.wrapping_add(h2.0.wrapping_mul(r2_l.3)), e2.4.wrapping_add(h2.1.wrapping_mul(r2_l.3)));
    let f3 = (e3.0.wrapping_add(h3.2.wrapping_mul((r1_l.3 * 5u64) as u64)), e3.1.wrapping_add(h3.3.wrapping_mul((r1_l.3 * 5u64) as u64)), e3.2.wrapping_add(h3.4.wrapping_mul((r1_l.3 * 5u64) as u64)), e3.3.wrapping_add(h3.0.wrapping_mul(r1_l.3)), e3.4.wrapping_add(h3.1.wrapping_mul(r1_l.3)));
    let c4 = mul5_col_load_and_mac(code, base, exts.subrange(42, 54), c3, is_bcast, sched_ptr, 4,
        1, 2, 3, 4, 0, true, true, true, true, false, f0, f1, f2, f3, h0, h1, h2, h3, r4_l.4, r3_l.4, r2_l.4, r1_l.4);
    lemma_chain_sub(code, base, exts, s, c3, c4, 42, 12);
    c4
}

// =========================================================================
// Phase 6: Lazy carry (off 637..732, 20 steps) & Phase 7: Loop induction
// =========================================================================

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_lazy_carry(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    d0: Limb5, d1: Limb5, d2: Limb5, d3: Limb5,
) -> (s1: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 20, s.rip == (base + 637u64) as u64,
        spec_ymm_4q_v(s, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q_v(s, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        spec_ymms_5_v(s, 5u8, d0, d1, d2, d3),
    ensures
        spec_exec_n(code, base, exts, s, 20) == Some(s1),
        s1.regs == s.regs, s1.flags == s.flags, s1.mem == s.mem, s1.ymm.len() == 512, spec_perms_eq(s, s1),
        s1.rip == (base + 732u64) as u64,
        spec_ymm_4q_v(s1, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q_v(s1, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        spec_ymms_5_v(s1, 0u8, spec_lazy_carry5(d0), spec_lazy_carry5(d1), spec_lazy_carry5(d2), spec_lazy_carry5(d3)),
{
    lemma_reveal_poly_avx2_code(code);
    lemma_ymm_4q_from_v(s, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64);
    lemma_ymm_4q_from_v(s, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64);
    lemma_ymms_5_from_v(s, 5u8, d0, d1, d2, d3);
    let t1 = step_shift_q64(code, base, exts[0], s, SimdShiftImmOp::Vpsrlq, 10u8, 5u8, 26u8);
    lemma_exec_one(code, base, exts, 0, s, t1);
    let t2 = step_alu_rr(code, base, exts[1], t1, SimdAluOp::Vpand, 0xdbu8, true, 0u8, 14u8, 5u8);
    lemma_chain1(code, base, exts, s, t1, t2, 1);
    let t3 = step_alu_rr(code, base, exts[2], t2, SimdAluOp::Vpaddq, 0xd4u8, true, 6u8, 10u8, 6u8);
    lemma_chain1(code, base, exts, s, t2, t3, 2);
    let t4 = step_shift_q64(code, base, exts[3], t3, SimdShiftImmOp::Vpsrlq, 10u8, 6u8, 26u8);
    lemma_chain1(code, base, exts, s, t3, t4, 3);
    let t5 = step_alu_rr(code, base, exts[4], t4, SimdAluOp::Vpand, 0xdbu8, true, 1u8, 14u8, 6u8);
    lemma_chain1(code, base, exts, s, t4, t5, 4);
    let t6 = step_alu_rr(code, base, exts[5], t5, SimdAluOp::Vpaddq, 0xd4u8, true, 7u8, 10u8, 7u8);
    lemma_chain1(code, base, exts, s, t5, t6, 5);
    let t7 = step_shift_q64(code, base, exts[6], t6, SimdShiftImmOp::Vpsrlq, 10u8, 7u8, 26u8);
    lemma_chain1(code, base, exts, s, t6, t7, 6);
    let t8 = step_alu_rr(code, base, exts[7], t7, SimdAluOp::Vpand, 0xdbu8, true, 2u8, 14u8, 7u8);
    lemma_chain1(code, base, exts, s, t7, t8, 7);
    let t9 = step_alu_rr(code, base, exts[8], t8, SimdAluOp::Vpaddq, 0xd4u8, true, 8u8, 8u8, 10u8);
    lemma_chain1(code, base, exts, s, t8, t9, 8);
    let t10 = step_shift_q64(code, base, exts[9], t9, SimdShiftImmOp::Vpsrlq, 10u8, 8u8, 26u8);
    lemma_chain1(code, base, exts, s, t9, t10, 9);
    let t11 = step_alu_rr(code, base, exts[10], t10, SimdAluOp::Vpand, 0xdbu8, true, 3u8, 8u8, 14u8);
    lemma_chain1(code, base, exts, s, t10, t11, 10);
    let t12 = step_alu_rr(code, base, exts[11], t11, SimdAluOp::Vpaddq, 0xd4u8, true, 9u8, 9u8, 10u8);
    lemma_chain1(code, base, exts, s, t11, t12, 11);
    let t13 = step_shift_q64(code, base, exts[12], t12, SimdShiftImmOp::Vpsrlq, 10u8, 9u8, 26u8);
    lemma_chain1(code, base, exts, s, t12, t13, 12);
    let t14 = step_alu_rr(code, base, exts[13], t13, SimdAluOp::Vpand, 0xdbu8, true, 4u8, 9u8, 14u8);
    lemma_chain1(code, base, exts, s, t13, t14, 13);
    let t15 = step_shift_q64(code, base, exts[14], t14, SimdShiftImmOp::Vpsllq, 11u8, 10u8, 2u8);
    lemma_chain1(code, base, exts, s, t14, t15, 14);
    let t16 = step_alu_rr(code, base, exts[15], t15, SimdAluOp::Vpaddq, 0xd4u8, true, 10u8, 10u8, 11u8);
    lemma_chain1(code, base, exts, s, t15, t16, 15);
    let t17 = step_alu_rr(code, base, exts[16], t16, SimdAluOp::Vpaddq, 0xd4u8, true, 0u8, 10u8, 0u8);
    lemma_chain1(code, base, exts, s, t16, t17, 16);
    let t18 = step_shift_q64(code, base, exts[17], t17, SimdShiftImmOp::Vpsrlq, 10u8, 0u8, 26u8);
    lemma_chain1(code, base, exts, s, t17, t18, 17);
    let t19 = step_alu_rr(code, base, exts[18], t18, SimdAluOp::Vpand, 0xdbu8, true, 0u8, 14u8, 0u8);
    lemma_chain1(code, base, exts, s, t18, t19, 18);
    let t20 = step_alu_rr(code, base, exts[19], t19, SimdAluOp::Vpaddq, 0xd4u8, true, 1u8, 10u8, 1u8);
    lemma_chain1(code, base, exts, s, t19, t20, 19);
    lemma_ymm_4q_to_v(t20, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64);
    lemma_ymm_4q_to_v(t20, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64);
    lemma_ymms_5_to_v(t20, 0u8, spec_lazy_carry5(d0), spec_lazy_carry5(d1), spec_lazy_carry5(d2), spec_lazy_carry5(d3));
    t20
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_advance64_jcc(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState, is_loop: bool,
) -> (s4: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 4,
        s.rip == (base + (if is_loop { 732u64 } else { 248u64 })) as u64,
        spec_reg64(s, REG_R9) >= 64u64,
        (spec_reg64(s, REG_R8) as nat) + 64nat <= 0x1_0000_0000_0000_0000nat,
    ensures
        spec_exec_n(code, base, exts, s, 4) == Some(s4),
        s4.regs.len() == 128, s4.ymm == s.ymm, s4.mem == s.mem, spec_perms_eq(s, s4),
        spec_reg64(s4, REG_R8) == spec_reg64(s, REG_R8).wrapping_add(64u64),
        spec_reg64(s4, REG_R9) == (spec_reg64(s, REG_R9) - 64u64) as u64,
        forall|r: u8| r < 16u8 && r != REG_R8 && r != REG_R9 ==> #[trigger] spec_reg64(s4, r) == spec_reg64(s, r),
        s4.rip == (base + (if ((spec_reg64(s, REG_R9) - 64u64) as u64) >= 64u64 { 266u64 } else { 750u64 })) as u64,
{
    lemma_reveal_poly_avx2_code(code);
    let ptr = spec_reg64(s, REG_R8); let rem = spec_reg64(s, REG_R9);
    let rem1 = (rem - 64u64) as u64;
    let o0: int = if is_loop { 732int } else { 248int };
    lemma_decode_addsub_r64_imm8(code, o0, s.rip, 0u8, AluOp::Add, REG_R8, 64u8);
    let t1 = lemma_step_alu_reg_dst(code, base, exts[0], s, 4, AluOp::Add, Width::W64, true, REG_R8, Operand::Imm(64u64), 64u64, None);
    lemma_exec_one(code, base, exts, 0, s, t1);
    let vr8 = spec_compute_alu(AluOp::Add, Width::W64, ptr, 64u64, s.flags.cf, s.flags.df).0;
    crate::exec_proof::lemma_read_write_reg64_same(s.regs, REG_R8, vr8);
    assert forall|r: u8| r < 16u8 && r != REG_R8 implies spec_reg64(t1, r) == spec_reg64(s, r) by {
        lemma_read_write_reg64_diff(s.regs, REG_R8, r, Width::W64, true, vr8);
    };
    lemma_decode_addsub_r64_imm8(code, o0 + 4, t1.rip, 5u8, AluOp::Sub, REG_R9, 64u8);
    let t2 = lemma_step_alu_reg_dst(code, base, exts[1], t1, 4, AluOp::Sub, Width::W64, true, REG_R9, Operand::Imm(64u64), 64u64, None);
    lemma_chain1(code, base, exts, s, t1, t2, 1);
    let vr9 = spec_compute_alu(AluOp::Sub, Width::W64, rem, 64u64, t1.flags.cf, t1.flags.df).0;
    crate::exec_proof::lemma_read_write_reg64_same(t1.regs, REG_R9, vr9);
    assert forall|r: u8| r < 16u8 && r != REG_R9 implies spec_reg64(t2, r) == spec_reg64(t1, r) by {
        lemma_read_write_reg64_diff(t1.regs, REG_R9, r, Width::W64, true, vr9);
    };
    assert(spec_reg64(t1, REG_R8) == ptr.wrapping_add(64u64) && spec_reg64(t2, REG_R9) == rem1) by {
        reveal(spec_compute_alu);
        assert(((ptr & 0xffff_ffff_ffff_ffffu64).wrapping_add(64u64 & 0xffff_ffff_ffff_ffffu64) & 0xffff_ffff_ffff_ffffu64) == ptr.wrapping_add(64u64)) by (bit_vector);
        assert(((rem & 0xffff_ffff_ffff_ffffu64).wrapping_sub(64u64 & 0xffff_ffff_ffff_ffffu64) & 0xffff_ffff_ffff_ffffu64) == rem.wrapping_sub(64u64)) by (bit_vector);
    };
    let t3 = lemma_decode_step_cmp_r64_imm(code, base, o0 + 8, exts[2], t2, REG_R9, 64u32, false);
    lemma_chain1(code, base, exts, s, t2, t3, 2);
    if is_loop {
        assert(spec_eval_cond(t3.flags, 3u8) == !t3.flags.cf) by { reveal(spec_eval_cond); assert((3u8 & 0xfu8) == 3u8) by (bit_vector); };
        assert((0x80u8 | 3u8) == 0x83u8 && (0xffff_fe1cu32 & 0xffu32) == 0x1cu32 && ((0xffff_fe1cu32 >> 8u32) & 0xffu32) == 0xfeu32
            && ((0xffff_fe1cu32 >> 16u32) & 0xffu32) == 0xffu32 && ((0xffff_fe1cu32 >> 24u32) & 0xffu32) == 0xffu32
            && spec_sext_u32_to_u64(0xffff_fe1cu32) == 0xffff_ffff_ffff_fe1cu64) by (bit_vector);
        assert(base.wrapping_add(744u64).wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_fe1cu64) == base.wrapping_add(266u64)) by (bit_vector);
        let t4 = lemma_decode_step_jcc(code, base, 744, exts[3], t3, 3u8, true, 0xffff_fe1cu32, 266, rem1 >= 64u64);
        lemma_chain1(code, base, exts, s, t3, t4, 3);
        t4
    } else {
        assert(spec_eval_cond(t3.flags, 2u8) == t3.flags.cf) by { reveal(spec_eval_cond); assert((2u8 & 0xfu8) == 2u8) by (bit_vector); };
        assert((0x80u8 | 2u8) == 0x82u8 && (0x1e4u32 & 0xffu32) == 0xe4u32 && ((0x1e4u32 >> 8u32) & 0xffu32) == 0x01u32
            && ((0x1e4u32 >> 16u32) & 0xffu32) == 0u32 && ((0x1e4u32 >> 24u32) & 0xffu32) == 0u32
            && spec_sext_u32_to_u64(0x1e4u32) == 484u64) by (bit_vector);
        assert(base.wrapping_add(260u64).wrapping_add(6u64).wrapping_add(484u64) == base.wrapping_add(750u64)) by (bit_vector);
        let t4 = lemma_decode_step_jcc(code, base, 260, exts[3], t3, 2u8, true, 0x1e4u32, 750, rem1 < 64u64);
        lemma_chain1(code, base, exts, s, t3, t4, 3);
        t4
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_loop_step(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    sched_ptr: u64, sched: Seq<u8>, data_ptr: u64, data: Seq<u8>, data_len: u64,
    pos: nat, h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
) -> (res: (SpecConcreteState, Limb5, Limb5, Limb5, Limb5))
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, s.rip == (base + 266u64) as u64, exts.len() >= 100,
        spec_reg64(s, REG_RDX) == sched_ptr,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, sched_ptr, 288nat),
        sched == spec_mem_bytes(s.mem, sched_ptr, 288nat), spec_poly1305_r4_sched_wf(sched),
        (data_ptr as nat) + (data_len as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_mem_range_readable(s, data_ptr, data_len as nat), data == spec_mem_bytes(s.mem, data_ptr, data_len as nat),
        pos + 64 <= (data_len as nat),
        spec_reg64(s, REG_R8) == (data_ptr + pos as u64) as u64,
        spec_reg64(s, REG_R9) == ((data_len as nat) - pos) as u64,
        spec_limb5_lt(h0, 0x0800_0000u64) && spec_limb5_lt(h1, 0x0800_0000u64)
            && spec_limb5_lt(h2, 0x0800_0000u64) && spec_limb5_lt(h3, 0x0800_0000u64),
        spec_ymms_5_v(s, 0u8, h0, h1, h2, h3),
        spec_ymm_4q_v(s, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q_v(s, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
    ensures ({
        let (s100, n0, n1, n2, n3) = res;
        let r4_l = spec_sched_lane_r(sched, 0);
        let m0 = spec_unpack_16_limbs(spec_read_u64_le(data, pos as int), spec_read_u64_le(data, (pos + 8) as int));
        let m1 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 16) as int), spec_read_u64_le(data, (pos + 24) as int));
        let m2 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 32) as int), spec_read_u64_le(data, (pos + 40) as int));
        let m3 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 48) as int), spec_read_u64_le(data, (pos + 56) as int));
        let rem1 = (((data_len as nat) - pos) as u64 - 64u64) as u64;
        &&& spec_exec_n(code, base, exts, s, 100) == Some(s100)
        &&& s100.regs.len() == 128 && s100.ymm.len() == 512 && s100.mem == s.mem && spec_perms_eq(s, s100)
        &&& s100.rip == (base + (if rem1 >= 64u64 { 266u64 } else { 750u64 })) as u64
        &&& spec_reg64(s100, REG_R8) == (data_ptr + (pos + 64) as u64) as u64
        &&& spec_reg64(s100, REG_R9) == ((data_len as nat) - (pos + 64)) as u64
        &&& (forall|r: u8| r < 16u8 && r != REG_R8 && r != REG_R9 ==> #[trigger] spec_reg64(s100, r) == spec_reg64(s, r))
        &&& spec_ymm_4q_v(s100, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64)
        &&& spec_ymm_4q_v(s100, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64)
        &&& n0 == spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h0, r4_l), m0))
        &&& n1 == spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h1, r4_l), m1))
        &&& n2 == spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h2, r4_l), m2))
        &&& n3 == spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h3, r4_l), m3))
        &&& spec_ymms_5_v(s100, 0u8, n0, n1, n2, n3)
    }),
{
    hide(spec_mul5_lane);
    hide(spec_lazy_carry5);
    hide(spec_add_limb5);
    hide(spec_unpack_16_limbs);
    hide(spec_poly1305_r4_sched_wf);
    let r4_l = spec_sched_lane_r(sched, 0);
    let ptr = (data_ptr + pos as u64) as u64;
    let s54 = lemma_poly_avx2_mul5(code, base, exts.subrange(0, 54), s, true, sched_ptr, sched, h0, h1, h2, h3);
    lemma_exec_from_subrange(code, base, exts, 0, 54, s, 54);
    lemma_mem_range_readable_subrange(s54, data_ptr, data_len as nat, ptr, 64);
    let d0 = spec_mul5_lane(h0, r4_l); let d1 = spec_mul5_lane(h1, r4_l);
    let d2 = spec_mul5_lane(h2, r4_l); let d3 = spec_mul5_lane(h3, r4_l);
    let s76 = lemma_poly_avx2_unpack_add(code, base, exts.subrange(54, 76), s54, 522, 5u8, ptr, d0, d1, d2, d3);
    lemma_chain_sub(code, base, exts, s, s54, s76, 54, 22);
    lemma_mem_bytes_read_u64_eq(s.mem, data_ptr, data_len as nat, data, pos as int);
    lemma_mem_bytes_read_u64_eq(s.mem, data_ptr, data_len as nat, data, (pos + 8) as int);
    lemma_mem_bytes_read_u64_eq(s.mem, data_ptr, data_len as nat, data, (pos + 16) as int);
    lemma_mem_bytes_read_u64_eq(s.mem, data_ptr, data_len as nat, data, (pos + 24) as int);
    lemma_mem_bytes_read_u64_eq(s.mem, data_ptr, data_len as nat, data, (pos + 32) as int);
    lemma_mem_bytes_read_u64_eq(s.mem, data_ptr, data_len as nat, data, (pos + 40) as int);
    lemma_mem_bytes_read_u64_eq(s.mem, data_ptr, data_len as nat, data, (pos + 48) as int);
    lemma_mem_bytes_read_u64_eq(s.mem, data_ptr, data_len as nat, data, (pos + 56) as int);
    let m0 = spec_unpack_16_limbs(spec_read_u64_le(data, pos as int), spec_read_u64_le(data, (pos + 8) as int));
    let m1 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 16) as int), spec_read_u64_le(data, (pos + 24) as int));
    let m2 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 32) as int), spec_read_u64_le(data, (pos + 40) as int));
    let m3 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 48) as int), spec_read_u64_le(data, (pos + 56) as int));
    let s96 = lemma_poly_avx2_lazy_carry(code, base, exts.subrange(76, 96), s76,
        spec_add_limb5(d0, m0), spec_add_limb5(d1, m1), spec_add_limb5(d2, m2), spec_add_limb5(d3, m3));
    lemma_chain_sub(code, base, exts, s, s76, s96, 76, 20);
    let n0 = spec_lazy_carry5(spec_add_limb5(d0, m0)); let n1 = spec_lazy_carry5(spec_add_limb5(d1, m1));
    let n2 = spec_lazy_carry5(spec_add_limb5(d2, m2)); let n3 = spec_lazy_carry5(spec_add_limb5(d3, m3));
    let s100 = step_advance64_jcc(code, base, exts.subrange(96, 100), s96, true);
    lemma_chain_sub(code, base, exts, s, s96, s100, 96, 4);
    lemma_ymm_q_same_ymm(s96, s100);
    let pos_u = pos as u64;
    let pos64_u = (pos + 64) as u64;
    assert(ptr.wrapping_add(64u64) == (data_ptr + pos64_u) as u64) by (bit_vector)
        requires ptr == (data_ptr + pos_u) as u64, pos64_u == (pos_u + 64u64) as u64;
    (s100, n0, n1, n2, n3)
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_loop_math(
    sched: Seq<u8>, data: Seq<u8>, pos: nat, h_in: Limb5,
    h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
)
    requires
        spec_poly1305_r4_sched_wf(sched),
        pos % 64 == 0, pos + 64 <= data.len(),
        spec_limb5_lt(h_in, 0x0800_0000u64),
        spec_limb5_lt(h0, 0x0800_0000u64) && spec_limb5_lt(h1, 0x0800_0000u64)
            && spec_limb5_lt(h2, 0x0800_0000u64) && spec_limb5_lt(h3, 0x0800_0000u64),
        ({
            let r1_l = spec_sched_lane_r(sched, 3);
            let acc_p = spec_poly1305_blocks_from(h_in, r1_l.0, r1_l.1, r1_l.2, r1_l.3, r1_l.4, data.subrange(0, pos as int), 0x0100_0000u64, 0);
            spec_limb5_lt(acc_p, 0x0800_0000u64)
                && spec_4lane_fold_val(h0, h1, h2, h3, spec_eval_limb5(r1_l)) % (spec_poly1305_p() as int)
                    == spec_eval_limb5(acc_p) % (spec_poly1305_p() as int)
        }),
    ensures ({
        let r4_l = spec_sched_lane_r(sched, 0); let r1_l = spec_sched_lane_r(sched, 3);
        let m0 = spec_unpack_16_limbs(spec_read_u64_le(data, pos as int), spec_read_u64_le(data, (pos + 8) as int));
        let m1 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 16) as int), spec_read_u64_le(data, (pos + 24) as int));
        let m2 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 32) as int), spec_read_u64_le(data, (pos + 40) as int));
        let m3 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 48) as int), spec_read_u64_le(data, (pos + 56) as int));
        let n0 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h0, r4_l), m0));
        let n1 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h1, r4_l), m1));
        let n2 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h2, r4_l), m2));
        let n3 = spec_lazy_carry5(spec_add_limb5(spec_mul5_lane(h3, r4_l), m3));
        let acc_next = spec_poly1305_blocks_from(h_in, r1_l.0, r1_l.1, r1_l.2, r1_l.3, r1_l.4, data.subrange(0, (pos + 64) as int), 0x0100_0000u64, 0);
        spec_limb5_lt(n0, 0x0800_0000u64) && spec_limb5_lt(n1, 0x0800_0000u64)
            && spec_limb5_lt(n2, 0x0800_0000u64) && spec_limb5_lt(n3, 0x0800_0000u64)
            && spec_limb5_lt(acc_next, 0x0800_0000u64)
            && spec_4lane_fold_val(n0, n1, n2, n3, spec_eval_limb5(r1_l)) % (spec_poly1305_p() as int)
                == spec_eval_limb5(acc_next) % (spec_poly1305_p() as int)
    }),
{
    hide(spec_mul5_lane);
    hide(spec_lazy_carry5);
    hide(spec_add_limb5);
    hide(spec_unpack_16_limbs);
    hide(spec_eval_limb5);
    hide(spec_4lane_fold_val);
    hide(spec_poly1305_p);
    hide(spec_poly1305_blocks_from);
    hide(spec_poly1305_r4_sched_wf);
    lemma_sched_wf_lanes(sched);
    let r4_l = spec_sched_lane_r(sched, 0); let r1_l = spec_sched_lane_r(sched, 3);
    let m0 = spec_unpack_16_limbs(spec_read_u64_le(data, pos as int), spec_read_u64_le(data, (pos + 8) as int));
    let m1 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 16) as int), spec_read_u64_le(data, (pos + 24) as int));
    let m2 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 32) as int), spec_read_u64_le(data, (pos + 40) as int));
    let m3 = spec_unpack_16_limbs(spec_read_u64_le(data, (pos + 48) as int), spec_read_u64_le(data, (pos + 56) as int));
    lemma_unpack_block_16_eq(spec_read_u64_le(data, pos as int), spec_read_u64_le(data, (pos + 8) as int));
    lemma_unpack_block_16_eq(spec_read_u64_le(data, (pos + 16) as int), spec_read_u64_le(data, (pos + 24) as int));
    lemma_unpack_block_16_eq(spec_read_u64_le(data, (pos + 32) as int), spec_read_u64_le(data, (pos + 40) as int));
    lemma_unpack_block_16_eq(spec_read_u64_le(data, (pos + 48) as int), spec_read_u64_le(data, (pos + 56) as int));
    let acc_p = spec_poly1305_blocks_from(h_in, r1_l.0, r1_l.1, r1_l.2, r1_l.3, r1_l.4, data.subrange(0, pos as int), 0x0100_0000u64, 0);
    lemma_4way_step_congruence(h0, h1, h2, h3, m0, m1, m2, m3, r4_l, spec_eval_limb5(r1_l), spec_eval_limb5(acc_p));
    lemma_blocks_from_prefix_concat(h_in, r1_l, data, pos, pos + 64);
    lemma_blocks_from_step_4(acc_p, r1_l, data, pos);
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_loop_ind(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    sched_ptr: u64, sched: Seq<u8>, data_ptr: u64, data: Seq<u8>, data_len: u64,
    pos: nat, h_in: Limb5, h0: Limb5, h1: Limb5, h2: Limb5, h3: Limb5,
) -> (res: (SpecConcreteState, Limb5, Limb5, Limb5, Limb5))
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, s.rip == (base + 266u64) as u64,
        spec_reg64(s, REG_RDX) == sched_ptr,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(s, sched_ptr, 288nat),
        sched == spec_mem_bytes(s.mem, sched_ptr, 288nat), spec_poly1305_r4_sched_wf(sched),
        (data_ptr as nat) + (data_len as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_mem_range_readable(s, data_ptr, data_len as nat), data == spec_mem_bytes(s.mem, data_ptr, data_len as nat),
        pos % 64 == 0, pos >= 64, pos + 64 <= (data_len as nat),
        spec_reg64(s, REG_R8) == (data_ptr + pos as u64) as u64,
        spec_reg64(s, REG_R9) == ((data_len as nat) - pos) as u64,
        exts.len() >= (100 * (((data_len as nat) - pos) / 64)) as nat,
        spec_limb5_lt(h_in, 0x0800_0000u64),
        spec_limb5_lt(h0, 0x0800_0000u64) && spec_limb5_lt(h1, 0x0800_0000u64)
            && spec_limb5_lt(h2, 0x0800_0000u64) && spec_limb5_lt(h3, 0x0800_0000u64),
        spec_ymms_5_v(s, 0u8, h0, h1, h2, h3),
        spec_ymm_4q_v(s, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64),
        spec_ymm_4q_v(s, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64),
        ({
            let r1_l = spec_sched_lane_r(sched, 3);
            let acc_p = spec_poly1305_blocks_from(h_in, r1_l.0, r1_l.1, r1_l.2, r1_l.3, r1_l.4, data.subrange(0, pos as int), 0x0100_0000u64, 0);
            spec_limb5_lt(acc_p, 0x0800_0000u64)
                && spec_4lane_fold_val(h0, h1, h2, h3, spec_eval_limb5(r1_l)) % (spec_poly1305_p() as int)
                    == spec_eval_limb5(acc_p) % (spec_poly1305_p() as int)
        }),
    ensures
        ({
            let (sf, f0, f1, f2, f3) = res;
            let bulk: nat = ((data_len as nat) / 64) * 64;
            let r1_l = spec_sched_lane_r(sched, 3);
            let acc_b = spec_poly1305_blocks_from(h_in, r1_l.0, r1_l.1, r1_l.2, r1_l.3, r1_l.4, data.subrange(0, bulk as int), 0x0100_0000u64, 0);
            &&& spec_exec_n(code, base, exts, s, (100 * (((data_len as nat) - pos) / 64)) as nat) == Some(sf)
            &&& sf.regs.len() == 128 && sf.ymm.len() == 512 && sf.mem == s.mem && spec_perms_eq(s, sf)
            &&& sf.rip == (base + 750u64) as u64
            &&& (forall|r: u8| r < 16u8 && r != REG_R8 && r != REG_R9 ==> #[trigger] spec_reg64(sf, r) == spec_reg64(s, r))
            &&& spec_limb5_lt(f0, 0x0800_0000u64) && spec_limb5_lt(f1, 0x0800_0000u64)
                && spec_limb5_lt(f2, 0x0800_0000u64) && spec_limb5_lt(f3, 0x0800_0000u64)
            &&& spec_ymms_5_v(sf, 0u8, f0, f1, f2, f3)
            &&& spec_4lane_fold_val(f0, f1, f2, f3, spec_eval_limb5(r1_l)) % (spec_poly1305_p() as int)
                == spec_eval_limb5(acc_b) % (spec_poly1305_p() as int)
        }),
    decreases (data_len as nat) - pos,
{
    hide(spec_mul5_lane);
    hide(spec_lazy_carry5);
    hide(spec_add_limb5);
    hide(spec_unpack_16_limbs);
    hide(spec_eval_limb5);
    hide(spec_4lane_fold_val);
    hide(spec_poly1305_p);
    hide(spec_poly1305_blocks_from);
    hide(spec_poly1305_r4_sched_wf);
    let (s100, n0, n1, n2, n3) = lemma_poly_avx2_loop_step(
        code, base, exts.subrange(0, 100), s, sched_ptr, sched, data_ptr, data, data_len, pos, h0, h1, h2, h3,
    );
    lemma_exec_from_subrange(code, base, exts, 0, 100, s, 100);
    lemma_poly_avx2_loop_math(sched, data, pos, h_in, h0, h1, h2, h3);
    let rem1 = (((data_len as nat) - pos) as u64 - 64u64) as u64;
    if rem1 >= 64u64 {
        let rest_q: nat = (((data_len as nat) - (pos + 64)) / 64) as nat;
        assert(1 + rest_q == ((data_len as nat) - pos) / 64);
        assert(100 + 100 * rest_q == 100 * (((data_len as nat) - pos) / 64));
        let (sf, f0, f1, f2, f3) = lemma_poly_avx2_loop_ind(
            code, base, exts.subrange(100, (100 + 100 * rest_q) as int), s100,
            sched_ptr, sched, data_ptr, data, data_len, pos + 64, h_in, n0, n1, n2, n3,
        );
        lemma_chain_sub(code, base, exts, s, s100, sf, 100, (100 * rest_q) as nat);
        (sf, f0, f1, f2, f3)
    } else {
        let bulk: nat = ((data_len as nat) / 64) * 64;
        assert(bulk == pos + 64);
        assert((((data_len as nat) - pos) / 64) == 1);
        assert(data.subrange(0, (pos + 64) as int) =~= data.subrange(0, bulk as int));
        (s100, n0, n1, n2, n3)
    }
}

// =========================================================================
// Phase 8: 5x HSUM (off 997..1117, 25 steps) + Scalar Carry & Store (53 steps)
// =========================================================================

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_hsum_one(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState, src_y: u8, dst_g: u8,
) -> (s1: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 5, 5u8 <= src_y && src_y <= 9u8,
        (src_y == 5u8 && dst_g == REG_R8 && s.rip == (base + 997u64) as u64)
            || (src_y == 6u8 && dst_g == REG_R9 && s.rip == (base + 1021u64) as u64)
            || (src_y == 7u8 && dst_g == REG_R10 && s.rip == (base + 1045u64) as u64)
            || (src_y == 8u8 && dst_g == REG_R11 && s.rip == (base + 1069u64) as u64)
            || (src_y == 9u8 && dst_g == REG_RSI && s.rip == (base + 1093u64) as u64),
    ensures
        spec_exec_n(code, base, exts, s, 5) == Some(s1),
        s1.regs.len() == 128, s1.ymm.len() == 512, s1.mem == s.mem, spec_perms_eq(s, s1),
        s1.rip == s.rip.wrapping_add(24u64),
        forall|r: u8| r < 16u8 && r != dst_g ==> spec_reg64(s1, r) == spec_reg64(s, r),
        forall|r: u8| 5u8 <= r && r <= 9u8 ==> spec_ymm(s1, r) == spec_ymm(s, r),
        spec_reg64(s1, dst_g) == (spec_ymm_q64(s, src_y, 0).wrapping_add(spec_ymm_q64(s, src_y, 2)))
            .wrapping_add(spec_ymm_q64(s, src_y, 1).wrapping_add(spec_ymm_q64(s, src_y, 3))),
{
    let off = (s.rip as int) - (base as int);
    assert(((if src_y < 8u8 { 0x80u8 } else { 0u8 }) | 0x63u8) == (if src_y < 8u8 { 0xe3u8 } else { 0x63u8 })) by (bit_vector);
    lemma_decode_vex3_vextracti128_any_src(code, off, s.rip, 0u8, src_y, 1u8);
    let t1 = lemma_step_vextracti128_rr(code, base, exts[0], s, 6, 0u8, src_y, 1u8);
    lemma_exec_one(code, base, exts, 0, s, t1);
    assert((1u8 & 1u8) == 1u8) by (bit_vector);
    let raw_ex = Seq::new(32, |i: int| if i < 16 { spec_read_ymm_concrete(s.ymm, src_y)[(if (1u8 & 1u8) != 0u8 { 16int } else { 0int }) + i] } else { 0u8 });
    let ex1 = spec_zero_upper_32(Seq::new(32, |i: int| if i < 16 { spec_ymm(s, src_y)[16 + i] } else { 0u8 }), false);
    assert(raw_ex =~= ex1);
    lemma_read_write_ymm_same(s.ymm, 0u8, raw_ex);
    lemma_vextracti128_1_q64_lanes(spec_ymm(s, src_y));
    assert forall|r: u8| 5u8 <= r && r <= 9u8 implies spec_ymm(t1, r) == spec_ymm(s, r) by { lemma_read_write_ymm_diff(s.ymm, 0u8, r, raw_ex); };
    let t2 = step_alu_rr(code, base, exts[1], t1, SimdAluOp::Vpaddq, 0xd4u8, false, 0u8, src_y, 0u8);
    lemma_chain1(code, base, exts, s, t1, t2, 1);
    assert((0xf9u8 | 0u8) == 0xf9u8) by (bit_vector);
    lemma_decode_vex2_vpshufd_rr(code, off + 10, t2.rip, false, 1u8, 0u8, 0x4eu8);
    let t3 = lemma_step_simd_shuffle_imm_rr(code, base, exts[2], t2, 5, SimdShuffleImmOp::Vpshufd, false, 1u8, 0u8, 0x4eu8);
    let sh = spec_zero_upper_32(spec_eval_simd_shuffle_imm(SimdShuffleImmOp::Vpshufd, spec_ymm(t2, 0u8), 0x4eu8), false);
    lemma_read_write_ymm_same(t2.ymm, 1u8, sh); lemma_vpshufd_4e_q64_lanes(spec_ymm(t2, 0u8));
    lemma_read_write_ymm_diff(t2.ymm, 1u8, 0u8, sh);
    assert forall|r: u8| 5u8 <= r && r <= 9u8 implies spec_ymm(t3, r) == spec_ymm(s, r) by {
        assert(spec_ymm(t2, r) == spec_ymm(t1, r));
        lemma_read_write_ymm_diff(t2.ymm, 1u8, r, sh);
    };
    lemma_chain1(code, base, exts, s, t2, t3, 2);
    let t4 = step_alu_rr(code, base, exts[3], t3, SimdAluOp::Vpaddq, 0xd4u8, false, 0u8, 0u8, 1u8);
    assert forall|r: u8| 5u8 <= r && r <= 9u8 implies spec_ymm(t4, r) == spec_ymm(s, r) by {
        assert(spec_ymm(t4, r) == spec_ymm(t3, r));
    };
    lemma_chain1(code, base, exts, s, t3, t4, 3);
    let t5 = lemma_decode_step_vmovq_from_xmm_reg(code, base, exts[4], t4, dst_g, 0u8);
    lemma_chain1(code, base, exts, s, t4, t5, 4);
    t5
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_scalar_carry_one(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState, reg: u8, next_reg: u8, is_l4: bool,
) -> (s1: SpecConcreteState)
    requires
        code.len() <= usize::MAX as int,
        (base as nat) + (code.len() as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= (if is_l4 { 5int } else { 4int }),
        reg < 16u8 && next_reg < 16u8 && reg != next_reg && reg != REG_RAX && reg != REG_RDX && next_reg != REG_RAX && next_reg != REG_RDX,
        spec_reg64(s, REG_RDX) == 0x03ff_ffffu64,
        (s.rip as int) >= (base as int), (s.rip as int) - (base as int) + (if is_l4 { 17int } else { 13int }) <= code.len(),
        ({
            let o = (s.rip as int) - (base as int);
            code[o] == (if reg < 8u8 { 0x48u8 } else { 0x4cu8 }) && code[o + 1] == 0x89u8 && code[o + 2] == spec_modrm_byte(3u8, reg, REG_RAX)
            && code[o + 3] == 0x48u8 && code[o + 4] == 0xc1u8 && code[o + 5] == 0xe8u8 && code[o + 6] == 0x1au8
            && code[o + 7] == (if reg < 8u8 { 0x48u8 } else { 0x49u8 }) && code[o + 8] == 0x21u8 && code[o + 9] == spec_modrm_byte(3u8, REG_RDX, reg)
            && if is_l4 {
                code[o + 10] == 0x48u8 && code[o + 11] == 0x8du8 && code[o + 12] == 0x04u8 && code[o + 13] == 0x80u8
                && code[o + 14] == (if next_reg < 8u8 { 0x48u8 } else { 0x49u8 }) && code[o + 15] == 0x01u8 && code[o + 16] == spec_modrm_byte(3u8, REG_RAX, next_reg)
            } else {
                code[o + 10] == (if next_reg < 8u8 { 0x48u8 } else { 0x49u8 }) && code[o + 11] == 0x01u8 && code[o + 12] == spec_modrm_byte(3u8, REG_RAX, next_reg)
            }
        }),
    ensures
        spec_exec_n(code, base, exts, s, if is_l4 { 5nat } else { 4nat }) == Some(s1),
        s1.regs.len() == 128, s1.ymm == s.ymm, s1.mem == s.mem, spec_perms_eq(s, s1),
        s1.rip == s.rip.wrapping_add(if is_l4 { 17u64 } else { 13u64 }),
        spec_reg64(s1, reg) == (spec_reg64(s, reg) & 0x03ff_ffffu64),
        spec_reg64(s1, next_reg) == spec_reg64(s, next_reg).wrapping_add(
            if is_l4 { (spec_reg64(s, reg) >> 26u64).wrapping_mul(5u64) } else { spec_reg64(s, reg) >> 26u64 }),
        forall|r: u8| r < 16u8 && r != REG_RAX && r != reg && r != next_reg ==> spec_reg64(s1, r) == spec_reg64(s, r),
{
    let o = (s.rip as int) - (base as int);
    let v = spec_reg64(s, reg); let nv = spec_reg64(s, next_reg);
    lemma_decode_mov_rr64(code, o, s.rip, REG_RAX, reg);
    let t1 = lemma_step_mov_rr64(code, base, exts[0], s, 3usize, REG_RAX, reg);
    lemma_exec_one(code, base, exts, 0, s, t1);
    lemma_decode_shift_ri64(code, o + 3, t1.rip, ShiftOp::Shr, 5u8, REG_RAX, 26u8, false);
    let t2 = lemma_step_shift_imm64(code, base, exts[1], t1, 4usize, ShiftOp::Shr, REG_RAX, 26u8);
    lemma_chain1(code, base, exts, s, t1, t2, 1);
    lemma_decode_alu_rr64(code, o + 7, t2.rip, 0x21u8, AluOp::And, reg, REG_RDX);
    let t3 = lemma_step_alu_reg_dst(code, base, exts[2], t2, 3, AluOp::And, Width::W64, true, reg, Operand::Reg(REG_RDX), 0x03ff_ffffu64, None);
    lemma_chain1(code, base, exts, s, t2, t3, 2);
    assert(spec_reg64(t3, reg) == (v & 0x03ff_ffffu64)) by {
        reveal(spec_compute_alu);
        assert(((v & 0xffff_ffff_ffff_ffffu64) & (0x03ff_ffffu64 & 0xffff_ffff_ffff_ffffu64)) == (v & 0x03ff_ffffu64)) by (bit_vector);
    };
    let c = v >> 26u64;
    if is_l4 {
        assert((REG_RAX & 7u8) == 0u8) by (bit_vector);
        lemma_decode_lea_r64_sib_x4(code, o + 10, t3.rip, REG_RAX, REG_RAX, REG_RAX);
        let addr = MemAddr { base: Some(REG_RAX), index: Some((REG_RAX, 4u8)), disp: 0i64, rip_rel: false };
        let c5 = c.wrapping_mul(5u64);
        assert(c.wrapping_add(c.wrapping_mul(4u64)).wrapping_add(0u64) == c.wrapping_mul(5u64)) by (bit_vector);
        let t4 = lemma_step_lea64(code, base, exts[3], t3, 4usize, REG_RAX, addr, c5);
        lemma_chain1(code, base, exts, s, t3, t4, 3);
        lemma_decode_alu_rr64(code, o + 14, t4.rip, 0x01u8, AluOp::Add, next_reg, REG_RAX);
        let t5 = lemma_step_alu_reg_dst(code, base, exts[4], t4, 3, AluOp::Add, Width::W64, true, next_reg, Operand::Reg(REG_RAX), c5, None);
        lemma_chain1(code, base, exts, s, t4, t5, 4);
        assert(spec_reg64(t5, next_reg) == nv.wrapping_add(c5)) by {
            reveal(spec_compute_alu);
            assert(((nv & 0xffff_ffff_ffff_ffffu64).wrapping_add(c5 & 0xffff_ffff_ffff_ffffu64) & 0xffff_ffff_ffff_ffffu64) == nv.wrapping_add(c5)) by (bit_vector);
        };
        t5
    } else {
        lemma_decode_alu_rr64(code, o + 10, t3.rip, 0x01u8, AluOp::Add, next_reg, REG_RAX);
        let t4 = lemma_step_alu_reg_dst(code, base, exts[3], t3, 3, AluOp::Add, Width::W64, true, next_reg, Operand::Reg(REG_RAX), c, None);
        lemma_chain1(code, base, exts, s, t3, t4, 3);
        assert(spec_reg64(t4, next_reg) == nv.wrapping_add(c)) by {
            reveal(spec_compute_alu);
            assert(((nv & 0xffff_ffff_ffff_ffffu64).wrapping_add(c & 0xffff_ffff_ffff_ffffu64) & 0xffff_ffff_ffff_ffffu64) == nv.wrapping_add(c)) by (bit_vector);
        };
        t4
    }
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_hsum_5limbs(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    d0: Limb5, d1: Limb5, d2: Limb5, d3: Limb5,
) -> (h5: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 25, s.rip == (base + 997u64) as u64,
        spec_ymms_5_lanes(s, 5u8, d0, d1, d2, d3),
    ensures
        spec_exec_n(code, base, exts, s, 25) == Some(h5),
        h5.regs.len() == 128, h5.ymm.len() == 512, h5.mem == s.mem, spec_perms_eq(s, h5),
        h5.rip == (base + 1117u64) as u64,
        forall|r: u8| r < 16u8 && r != REG_R8 && r != REG_R9 && r != REG_R10 && r != REG_R11 && r != REG_RSI ==> spec_reg64(h5, r) == spec_reg64(s, r),
        spec_reg64(h5, REG_R8) == (d0.0.wrapping_add(d2.0)).wrapping_add(d1.0.wrapping_add(d3.0)),
        spec_reg64(h5, REG_R9) == (d0.1.wrapping_add(d2.1)).wrapping_add(d1.1.wrapping_add(d3.1)),
        spec_reg64(h5, REG_R10) == (d0.2.wrapping_add(d2.2)).wrapping_add(d1.2.wrapping_add(d3.2)),
        spec_reg64(h5, REG_R11) == (d0.3.wrapping_add(d2.3)).wrapping_add(d1.3.wrapping_add(d3.3)),
        spec_reg64(h5, REG_RSI) == (d0.4.wrapping_add(d2.4)).wrapping_add(d1.4.wrapping_add(d3.4)),
{
    let h1 = step_hsum_one(code, base, exts.subrange(0, 5), s, 5u8, REG_R8);
    lemma_exec_from_subrange(code, base, exts, 0, 5, s, 5);
    let h2 = step_hsum_one(code, base, exts.subrange(5, 10), h1, 6u8, REG_R9);
    lemma_chain_sub(code, base, exts, s, h1, h2, 5, 5);
    let h3 = step_hsum_one(code, base, exts.subrange(10, 15), h2, 7u8, REG_R10);
    lemma_chain_sub(code, base, exts, s, h2, h3, 10, 5);
    let h4 = step_hsum_one(code, base, exts.subrange(15, 20), h3, 8u8, REG_R11);
    lemma_chain_sub(code, base, exts, s, h3, h4, 15, 5);
    let h5 = step_hsum_one(code, base, exts.subrange(20, 25), h4, 9u8, REG_RSI);
    lemma_chain_sub(code, base, exts, s, h4, h5, 20, 5);
    h5
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn step_scalar_carry_pass1(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, h5: SpecConcreteState,
) -> (c6: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        h5.regs.len() == 128, h5.ymm.len() == 512, exts.len() >= 27, h5.rip == (base + 1117u64) as u64,
        spec_reg64(h5, REG_R8) < 0x1000_0000_0000_0000u64, spec_reg64(h5, REG_R9) < 0x1000_0000_0000_0000u64,
        spec_reg64(h5, REG_R10) < 0x1000_0000_0000_0000u64, spec_reg64(h5, REG_R11) < 0x1000_0000_0000_0000u64,
        spec_reg64(h5, REG_RSI) < 0x1000_0000_0000_0000u64,
    ensures
        spec_exec_n(code, base, exts, h5, 27) == Some(c6),
        c6.regs.len() == 128, c6.ymm == h5.ymm, c6.mem == h5.mem, spec_perms_eq(h5, c6),
        c6.rip == (base + 1208u64) as u64, spec_reg64(c6, REG_RDX) == 0x03ff_ffffu64,
        forall|r: u8| (r == REG_RCX || r == REG_RSP || r == 3u8 || r == 5u8 || r == 7u8 || r == 12u8 || r == 13u8 || r == 14u8 || r == 15u8)
            ==> spec_reg64(c6, r) == spec_reg64(h5, r),
        ({
            let d0 = spec_reg64(h5, REG_R8); let d1 = spec_reg64(h5, REG_R9);
            let d2 = spec_reg64(h5, REG_R10); let d3 = spec_reg64(h5, REG_R11); let d4 = spec_reg64(h5, REG_RSI);
            let c4_a = d4 >> 26u64; let l4_a = d4 & 0x03ff_ffffu64;
            let t0_a = (d0 as int) + (c4_a as int) * 5;
            let c0_a = t0_a / 0x0400_0000; let l0_a = t0_a % 0x0400_0000;
            let t1_a = (d1 as int) + c0_a;
            let c1_a = t1_a / 0x0400_0000; let l1_a = t1_a % 0x0400_0000;
            let t2_a = (d2 as int) + c1_a;
            let c2_a = t2_a / 0x0400_0000; let l2_a = t2_a % 0x0400_0000;
            let t3_a = (d3 as int) + c2_a;
            let c3_a = t3_a / 0x0400_0000; let l3_a = t3_a % 0x0400_0000;
            let t4_a = (l4_a as int) + c3_a;
            let c4_b = t4_a / 0x0400_0000; let l4_b = t4_a % 0x0400_0000;
            let t0_b = l0_a + c4_b * 5;
            spec_reg64(c6, REG_R8) as int == t0_b && spec_reg64(c6, REG_R9) as int == l1_a
                && spec_reg64(c6, REG_R10) as int == l2_a && spec_reg64(c6, REG_R11) as int == l3_a
                && spec_reg64(c6, REG_RSI) as int == l4_b
        }),
{
    assert(0x03ff_ffffu32 == ((0xffu8 as u32) | ((0xffu8 as u32) << 8u32) | ((0xffu8 as u32) << 16u32) | ((0x03u8 as u32) << 24u32))) by (bit_vector);
    lemma_read_u32_le_4bytes(code, 1118, 0xffu8, 0xffu8, 0xffu8, 0x03u8, 0x03ff_ffffu32);
    lemma_decode_mov_ri32(code, 1117, h5.rip, REG_RDX, 0x03ff_ffffu32);
    let m0 = lemma_step_mov_ri(code, base, exts[0], h5, 5, Width::W32, true, REG_RDX, 0x03ff_ffffu64);
    lemma_exec_one(code, base, exts, 0, h5, m0);
    crate::exec_proof::lemma_read_write_reg64_w32_same(h5.regs, REG_RDX, 0x03ff_ffffu64);
    assert((0x03ff_ffffu64 & 0xffff_ffffu64) == 0x03ff_ffffu64) by (bit_vector);
    assert forall|r: u8| r < 16u8 && r != REG_RDX implies spec_reg64(m0, r) == spec_reg64(h5, r) by {
        lemma_read_write_reg64_diff(h5.regs, REG_RDX, r, Width::W32, true, 0x03ff_ffffu64);
    };
    lemma_u64_shr26_and26(spec_reg64(m0, REG_RSI));
    let c1 = step_scalar_carry_one(code, base, exts.subrange(1, 6), m0, REG_RSI, REG_R8, true);
    lemma_chain_sub(code, base, exts, h5, m0, c1, 1, 5);
    assert(spec_reg64(c1, REG_R8) as int == (spec_reg64(h5, REG_R8) as int) + ((spec_reg64(h5, REG_RSI) >> 26u64) as int) * 5) by {
        let a = spec_reg64(h5, REG_R8); let v4 = spec_reg64(h5, REG_RSI); let c = v4 >> 26u64;
        assert(spec_reg64(m0, REG_R8) == a && spec_reg64(m0, REG_RSI) == v4);
        assert(spec_reg64(c1, REG_R8) == a.wrapping_add(c.wrapping_mul(5u64)));
        assert(c < 0x100_0000_0000u64) by (bit_vector) requires v4 < 0x1000_0000_0000_0000u64, c == v4 >> 26u64;
        let c5 = c.wrapping_mul(5u64);
        let sum = a.wrapping_add(c5);
        assert(c5 == (c * 5u64) as u64 && sum == (a + c5) as u64 && (c as int) * 5 < 0x500_0000_0000int) by (bit_vector)
            requires a < 0x1000_0000_0000_0000u64, c < 0x100_0000_0000u64, c5 == c.wrapping_mul(5u64), sum == a.wrapping_add(c5);
        assert((c5 as int) == (c as int) * 5);
        assert((sum as int) == (a as int) + (c5 as int));
    };
    lemma_u64_shr26_and26(spec_reg64(c1, REG_R8));
    let c2 = step_scalar_carry_one(code, base, exts.subrange(6, 10), c1, REG_R8, REG_R9, false);
    lemma_chain_sub(code, base, exts, h5, c1, c2, 6, 4);
    assert(spec_reg64(c2, REG_R9) as int == (spec_reg64(h5, REG_R9) as int) + ((spec_reg64(c1, REG_R8) >> 26u64) as int)) by {
        let a = spec_reg64(h5, REG_R9); let c = spec_reg64(c1, REG_R8) >> 26u64;
        assert(c < 0x100_0000_0000u64);
        assert(a.wrapping_add(c) == (a + c) as u64) by (bit_vector) requires a < 0x1000_0000_0000_0000u64, c < 0x100_0000_0000u64;
    };
    lemma_u64_shr26_and26(spec_reg64(c2, REG_R9));
    let c3 = step_scalar_carry_one(code, base, exts.subrange(10, 14), c2, REG_R9, REG_R10, false);
    lemma_chain_sub(code, base, exts, h5, c2, c3, 10, 4);
    assert(spec_reg64(c3, REG_R10) as int == (spec_reg64(h5, REG_R10) as int) + ((spec_reg64(c2, REG_R9) >> 26u64) as int)) by {
        let a = spec_reg64(h5, REG_R10); let c = spec_reg64(c2, REG_R9) >> 26u64;
        assert(c < 0x100_0000_0000u64);
        assert(a.wrapping_add(c) == (a + c) as u64) by (bit_vector) requires a < 0x1000_0000_0000_0000u64, c < 0x100_0000_0000u64;
    };
    lemma_u64_shr26_and26(spec_reg64(c3, REG_R10));
    let c4 = step_scalar_carry_one(code, base, exts.subrange(14, 18), c3, REG_R10, REG_R11, false);
    lemma_chain_sub(code, base, exts, h5, c3, c4, 14, 4);
    assert(spec_reg64(c4, REG_R11) as int == (spec_reg64(h5, REG_R11) as int) + ((spec_reg64(c3, REG_R10) >> 26u64) as int)) by {
        let a = spec_reg64(h5, REG_R11); let c = spec_reg64(c3, REG_R10) >> 26u64;
        assert(c < 0x100_0000_0000u64);
        assert(a.wrapping_add(c) == (a + c) as u64) by (bit_vector) requires a < 0x1000_0000_0000_0000u64, c < 0x100_0000_0000u64;
    };
    lemma_u64_shr26_and26(spec_reg64(c4, REG_R11));
    let c5 = step_scalar_carry_one(code, base, exts.subrange(18, 22), c4, REG_R11, REG_RSI, false);
    lemma_chain_sub(code, base, exts, h5, c4, c5, 18, 4);
    assert(spec_reg64(c5, REG_RSI) as int == ((spec_reg64(h5, REG_RSI) & 0x03ff_ffffu64) as int) + ((spec_reg64(c4, REG_R11) >> 26u64) as int)) by {
        let a = spec_reg64(h5, REG_RSI) & 0x03ff_ffffu64; let c = spec_reg64(c4, REG_R11) >> 26u64;
        assert(a < 0x0400_0000u64 && c < 0x100_0000_0000u64);
        assert(a.wrapping_add(c) == (a + c) as u64) by (bit_vector) requires a < 0x0400_0000u64, c < 0x100_0000_0000u64;
    };
    lemma_u64_shr26_and26(spec_reg64(c5, REG_RSI));
    let c6 = step_scalar_carry_one(code, base, exts.subrange(22, 27), c5, REG_RSI, REG_R8, true);
    lemma_chain_sub(code, base, exts, h5, c5, c6, 22, 5);
    assert(spec_reg64(c6, REG_R8) as int == (spec_reg64(c2, REG_R8) as int) + ((spec_reg64(c5, REG_RSI) >> 26u64) as int) * 5) by {
        let a = spec_reg64(c2, REG_R8); let c = spec_reg64(c5, REG_RSI) >> 26u64;
        assert(a < 0x0400_0000u64 && c < 0x100_0000_0000u64);
        assert(c.wrapping_mul(5u64) == (c * 5u64) as u64 && a.wrapping_add((c * 5u64) as u64) == (a + c * 5u64) as u64) by (bit_vector)
            requires a < 0x0400_0000u64, c < 0x100_0000_0000u64;
    };
    c6
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn step_scalar_carry_pass2(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, c6: SpecConcreteState,
) -> (c11: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        c6.regs.len() == 128, c6.ymm.len() == 512, exts.len() >= 21,
        c6.rip == (base + 1208u64) as u64, spec_reg64(c6, REG_RDX) == 0x03ff_ffffu64,
        spec_reg64(c6, REG_R8) < 0x1000_0000_0000_0000u64, spec_reg64(c6, REG_R9) < 0x0400_0000u64,
        spec_reg64(c6, REG_R10) < 0x0400_0000u64, spec_reg64(c6, REG_R11) < 0x0400_0000u64,
        spec_reg64(c6, REG_RSI) < 0x0400_0000u64,
    ensures
        spec_exec_n(code, base, exts, c6, 21) == Some(c11),
        c11.regs.len() == 128, c11.ymm == c6.ymm, c11.mem == c6.mem, spec_perms_eq(c6, c11),
        c11.rip == (base + 1277u64) as u64,
        forall|r: u8| (r == REG_RCX || r == REG_RSP || r == 3u8 || r == 5u8 || r == 7u8 || r == 12u8 || r == 13u8 || r == 14u8 || r == 15u8)
            ==> spec_reg64(c11, r) == spec_reg64(c6, r),
        ({
            let t0_b = spec_reg64(c6, REG_R8) as int;
            let l1_a = spec_reg64(c6, REG_R9) as int; let l2_a = spec_reg64(c6, REG_R10) as int;
            let l3_a = spec_reg64(c6, REG_R11) as int; let l4_b = spec_reg64(c6, REG_RSI) as int;
            let c0_b = t0_b / 0x0400_0000; let l0_b = t0_b % 0x0400_0000;
            let t1_b = l1_a + c0_b; let c1_b = t1_b / 0x0400_0000; let l1_b = t1_b % 0x0400_0000;
            let t2_b = l2_a + c1_b; let c2_b = t2_b / 0x0400_0000; let l2_b = t2_b % 0x0400_0000;
            let t3_b = l3_a + c2_b; let c3_b = t3_b / 0x0400_0000; let l3_b = t3_b % 0x0400_0000;
            let t4_b = l4_b + c3_b; let c4_c = t4_b / 0x0400_0000; let l4_c = t4_b % 0x0400_0000;
            let l0_c = l0_b + c4_c * 5;
            spec_reg64(c11, REG_R8) as int == l0_c && spec_reg64(c11, REG_R9) as int == l1_b
                && spec_reg64(c11, REG_R10) as int == l2_b && spec_reg64(c11, REG_R11) as int == l3_b
                && spec_reg64(c11, REG_RSI) as int == l4_c
        }),
{
    lemma_u64_shr26_and26(spec_reg64(c6, REG_R8));
    let c7 = step_scalar_carry_one(code, base, exts.subrange(0, 4), c6, REG_R8, REG_R9, false);
    lemma_exec_from_subrange(code, base, exts, 0, 4, c6, 4);
    lemma_u64_shr26_and26(spec_reg64(c7, REG_R9));
    let c8 = step_scalar_carry_one(code, base, exts.subrange(4, 8), c7, REG_R9, REG_R10, false);
    lemma_chain_sub(code, base, exts, c6, c7, c8, 4, 4);
    lemma_u64_shr26_and26(spec_reg64(c8, REG_R10));
    let c9 = step_scalar_carry_one(code, base, exts.subrange(8, 12), c8, REG_R10, REG_R11, false);
    lemma_chain_sub(code, base, exts, c6, c8, c9, 8, 4);
    lemma_u64_shr26_and26(spec_reg64(c9, REG_R11));
    let c10 = step_scalar_carry_one(code, base, exts.subrange(12, 16), c9, REG_R11, REG_RSI, false);
    lemma_chain_sub(code, base, exts, c6, c9, c10, 12, 4);
    lemma_u64_shr26_and26(spec_reg64(c10, REG_RSI));
    let c11 = step_scalar_carry_one(code, base, exts.subrange(16, 21), c10, REG_RSI, REG_R8, true);
    lemma_chain_sub(code, base, exts, c6, c10, c11, 16, 5);
    c11
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_scalar_carry_11(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, h5: SpecConcreteState,
) -> (c11: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        h5.regs.len() == 128, h5.ymm.len() == 512, exts.len() >= 48, h5.rip == (base + 1117u64) as u64,
        spec_reg64(h5, REG_R8) < 0x1000_0000_0000_0000u64, spec_reg64(h5, REG_R9) < 0x1000_0000_0000_0000u64,
        spec_reg64(h5, REG_R10) < 0x1000_0000_0000_0000u64, spec_reg64(h5, REG_R11) < 0x1000_0000_0000_0000u64,
        spec_reg64(h5, REG_RSI) < 0x1000_0000_0000_0000u64,
    ensures
        spec_exec_n(code, base, exts, h5, 48) == Some(c11),
        c11.regs.len() == 128, c11.ymm == h5.ymm, c11.mem == h5.mem, spec_perms_eq(h5, c11),
        c11.rip == (base + 1277u64) as u64,
        forall|r: u8| (r == REG_RCX || r == REG_RSP || r == 3u8 || r == 5u8 || r == 7u8 || r == 12u8 || r == 13u8 || r == 14u8 || r == 15u8)
            ==> spec_reg64(c11, r) == spec_reg64(h5, r),
        ({
            let sv: Limb5 = (spec_reg64(h5, REG_R8), spec_reg64(h5, REG_R9), spec_reg64(h5, REG_R10), spec_reg64(h5, REG_R11), spec_reg64(h5, REG_RSI));
            let out: Limb5 = (spec_reg64(c11, REG_R8), spec_reg64(c11, REG_R9), spec_reg64(c11, REG_R10), spec_reg64(c11, REG_R11), spec_reg64(c11, REG_RSI));
            spec_limb5_lt(out, 0x0400_0000u64)
                && spec_eval_limb5(out) % (spec_poly1305_p() as int) == spec_eval_limb5(sv) % (spec_poly1305_p() as int)
        }),
{
    let s0_v = spec_reg64(h5, REG_R8); let s1_v = spec_reg64(h5, REG_R9);
    let s2_v = spec_reg64(h5, REG_R10); let s3_v = spec_reg64(h5, REG_R11); let s4_v = spec_reg64(h5, REG_RSI);
    lemma_poly1305_carry_4_04_04_0(s0_v, s1_v, s2_v, s3_v, s4_v);
    let c6 = step_scalar_carry_pass1(code, base, exts.subrange(0, 27), h5);
    lemma_exec_from_subrange(code, base, exts, 0, 27, h5, 27);
    let c11 = step_scalar_carry_pass2(code, base, exts.subrange(27, 48), c6);
    lemma_chain_sub(code, base, exts, h5, c6, c11, 27, 21);
    c11
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn step_store_5limbs(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, c11: SpecConcreteState, h_ptr: u64,
) -> (st5: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        c11.regs.len() == 128, c11.ymm.len() == 512, exts.len() >= 5,
        c11.rip == (base + 1277u64) as u64, spec_reg64(c11, REG_RCX) == h_ptr,
        (h_ptr as nat) + 40nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_writable(c11, h_ptr, 40nat),
    ensures
        spec_exec_n(code, base, exts, c11, 5) == Some(st5),
        st5.regs == c11.regs, st5.ymm == c11.ymm, spec_perms_eq(c11, st5),
        st5.rip == (base + 1296u64) as u64,
        spec_mem_eq_outside(c11.mem, st5.mem, h_ptr, 40nat),
        spec_read_h5_mem(st5.mem, h_ptr) == (spec_reg64(c11, REG_R8), spec_reg64(c11, REG_R9), spec_reg64(c11, REG_R10), spec_reg64(c11, REG_R11), spec_reg64(c11, REG_RSI)),
{
    let ea0 = h_ptr; let ea1 = (h_ptr + 8u64) as u64; let ea2 = (h_ptr + 16u64) as u64;
    let ea3 = (h_ptr + 24u64) as u64; let ea4 = (h_ptr + 32u64) as u64;
    lemma_mem_range_writable_subrange(c11, h_ptr, 40, ea0, 8);
    lemma_decode_mov_mr64_base_disp(code, 1277, c11.rip, REG_RCX, 0i8, REG_R8, false);
    lemma_eval_addr_base_disp(c11, REG_RCX, 0i64, c11.rip.wrapping_add(3u64));
    let st1 = lemma_step_mov_mr64(code, base, exts[0], c11, 3usize, MemAddr { base: Some(REG_RCX), index: None, disp: 0i64, rip_rel: false }, ea0, REG_R8);
    lemma_exec_one(code, base, exts, 0, c11, st1);
    lemma_mem_eq_outside_write_u64(c11.mem, ea0, spec_reg64(c11, REG_R8), h_ptr, 40);
    lemma_read_write_mem64_same(c11.mem, ea0, spec_reg64(c11, REG_R8));

    lemma_mem_range_writable_subrange(st1, h_ptr, 40, ea1, 8);
    lemma_decode_mov_mr64_base_disp(code, 1280, st1.rip, REG_RCX, 8i8, REG_R9, true);
    lemma_eval_addr_base_disp(st1, REG_RCX, 8i64, st1.rip.wrapping_add(4u64));
    let st2 = lemma_step_mov_mr64(code, base, exts[1], st1, 4usize, MemAddr { base: Some(REG_RCX), index: None, disp: 8i64, rip_rel: false }, ea1, REG_R9);
    lemma_chain1(code, base, exts, c11, st1, st2, 1);
    lemma_mem_eq_outside_write_u64(st1.mem, ea1, spec_reg64(c11, REG_R9), h_ptr, 40);
    lemma_mem_eq_outside_trans(c11.mem, st1.mem, st2.mem, h_ptr, 40);
    lemma_read_write_mem64_same(st1.mem, ea1, spec_reg64(c11, REG_R9));
    lemma_read_write_mem64_disjoint(st1.mem, ea1, ea0, spec_reg64(c11, REG_R9));

    lemma_mem_range_writable_subrange(st2, h_ptr, 40, ea2, 8);
    lemma_decode_mov_mr64_base_disp(code, 1284, st2.rip, REG_RCX, 16i8, REG_R10, true);
    lemma_eval_addr_base_disp(st2, REG_RCX, 16i64, st2.rip.wrapping_add(4u64));
    let st3 = lemma_step_mov_mr64(code, base, exts[2], st2, 4usize, MemAddr { base: Some(REG_RCX), index: None, disp: 16i64, rip_rel: false }, ea2, REG_R10);
    lemma_chain1(code, base, exts, c11, st2, st3, 2);
    lemma_mem_eq_outside_write_u64(st2.mem, ea2, spec_reg64(c11, REG_R10), h_ptr, 40);
    lemma_mem_eq_outside_trans(c11.mem, st2.mem, st3.mem, h_ptr, 40);
    lemma_read_write_mem64_same(st2.mem, ea2, spec_reg64(c11, REG_R10));
    lemma_read_write_mem64_disjoint(st2.mem, ea2, ea0, spec_reg64(c11, REG_R10));
    lemma_read_write_mem64_disjoint(st2.mem, ea2, ea1, spec_reg64(c11, REG_R10));

    lemma_mem_range_writable_subrange(st3, h_ptr, 40, ea3, 8);
    lemma_decode_mov_mr64_base_disp(code, 1288, st3.rip, REG_RCX, 24i8, REG_R11, true);
    lemma_eval_addr_base_disp(st3, REG_RCX, 24i64, st3.rip.wrapping_add(4u64));
    let st4 = lemma_step_mov_mr64(code, base, exts[3], st3, 4usize, MemAddr { base: Some(REG_RCX), index: None, disp: 24i64, rip_rel: false }, ea3, REG_R11);
    lemma_chain1(code, base, exts, c11, st3, st4, 3);
    lemma_mem_eq_outside_write_u64(st3.mem, ea3, spec_reg64(c11, REG_R11), h_ptr, 40);
    lemma_mem_eq_outside_trans(c11.mem, st3.mem, st4.mem, h_ptr, 40);
    lemma_read_write_mem64_same(st3.mem, ea3, spec_reg64(c11, REG_R11));
    lemma_read_write_mem64_disjoint(st3.mem, ea3, ea0, spec_reg64(c11, REG_R11));
    lemma_read_write_mem64_disjoint(st3.mem, ea3, ea1, spec_reg64(c11, REG_R11));
    lemma_read_write_mem64_disjoint(st3.mem, ea3, ea2, spec_reg64(c11, REG_R11));

    lemma_mem_range_writable_subrange(st4, h_ptr, 40, ea4, 8);
    lemma_decode_mov_mr64_base_disp(code, 1292, st4.rip, REG_RCX, 32i8, REG_RSI, true);
    lemma_eval_addr_base_disp(st4, REG_RCX, 32i64, st4.rip.wrapping_add(4u64));
    let st5 = lemma_step_mov_mr64(code, base, exts[4], st4, 4usize, MemAddr { base: Some(REG_RCX), index: None, disp: 32i64, rip_rel: false }, ea4, REG_RSI);
    lemma_chain1(code, base, exts, c11, st4, st5, 4);
    lemma_mem_eq_outside_write_u64(st4.mem, ea4, spec_reg64(c11, REG_RSI), h_ptr, 40);
    lemma_mem_eq_outside_trans(c11.mem, st4.mem, st5.mem, h_ptr, 40);
    lemma_read_write_mem64_same(st4.mem, ea4, spec_reg64(c11, REG_RSI));
    lemma_read_write_mem64_disjoint(st4.mem, ea4, ea0, spec_reg64(c11, REG_RSI));
    lemma_read_write_mem64_disjoint(st4.mem, ea4, ea1, spec_reg64(c11, REG_RSI));
    lemma_read_write_mem64_disjoint(st4.mem, ea4, ea2, spec_reg64(c11, REG_RSI));
    lemma_read_write_mem64_disjoint(st4.mem, ea4, ea3, spec_reg64(c11, REG_RSI));
    st5
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_hsum_carry_store(
    code: Seq<u8>, base: u64, exts: Seq<ExtStepInput>, s: SpecConcreteState,
    h_ptr: u64, d0: Limb5, d1: Limb5, d2: Limb5, d3: Limb5,
) -> (s1: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s.regs.len() == 128, s.ymm.len() == 512, exts.len() >= 78,
        s.rip == (base + 997u64) as u64, spec_reg64(s, REG_RCX) == h_ptr,
        (h_ptr as nat) + 40nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_writable(s, h_ptr, 40nat),
        spec_ymms_5_v(s, 5u8, d0, d1, d2, d3),
        ({
            let sv: Limb5 = (
                (d0.0.wrapping_add(d2.0)).wrapping_add(d1.0.wrapping_add(d3.0)),
                (d0.1.wrapping_add(d2.1)).wrapping_add(d1.1.wrapping_add(d3.1)),
                (d0.2.wrapping_add(d2.2)).wrapping_add(d1.2.wrapping_add(d3.2)),
                (d0.3.wrapping_add(d2.3)).wrapping_add(d1.3.wrapping_add(d3.3)),
                (d0.4.wrapping_add(d2.4)).wrapping_add(d1.4.wrapping_add(d3.4)),
            );
            spec_limb5_lt(sv, 0x1000_0000_0000_0000u64)
        }),
    ensures
        spec_exec_n(code, base, exts, s, 78) == Some(s1),
        s1.regs.len() == 128, s1.ymm.len() == 512, spec_perms_eq(s, s1),
        s1.rip == (base + 1296u64) as u64,
        forall|r: u8| (r == REG_RSP || r == 3u8 || r == 5u8 || r == 7u8 || r == 12u8 || r == 13u8 || r == 14u8 || r == 15u8)
            ==> spec_reg64(s1, r) == spec_reg64(s, r),
        spec_mem_eq_outside(s.mem, s1.mem, h_ptr, 40nat),
        ({
            let sv: Limb5 = (
                (d0.0.wrapping_add(d2.0)).wrapping_add(d1.0.wrapping_add(d3.0)),
                (d0.1.wrapping_add(d2.1)).wrapping_add(d1.1.wrapping_add(d3.1)),
                (d0.2.wrapping_add(d2.2)).wrapping_add(d1.2.wrapping_add(d3.2)),
                (d0.3.wrapping_add(d2.3)).wrapping_add(d1.3.wrapping_add(d3.3)),
                (d0.4.wrapping_add(d2.4)).wrapping_add(d1.4.wrapping_add(d3.4)),
            );
            let out = spec_read_h5_mem(s1.mem, h_ptr);
            spec_limb5_lt(out, 0x0400_0000u64)
                && spec_eval_limb5(out) % (spec_poly1305_p() as int) == spec_eval_limb5(sv) % (spec_poly1305_p() as int)
        }),
{
    lemma_reveal_poly_avx2_code(code);
    lemma_ymms_5_from_v(s, 5u8, d0, d1, d2, d3);
    let h5 = step_hsum_5limbs(code, base, exts.subrange(0, 25), s, d0, d1, d2, d3);
    lemma_exec_from_subrange(code, base, exts, 0, 25, s, 25);
    let c11 = step_scalar_carry_11(code, base, exts.subrange(25, 73), h5);
    lemma_chain_sub(code, base, exts, s, h5, c11, 25, 48);
    let st5 = step_store_5limbs(code, base, exts.subrange(73, 78), c11, h_ptr);
    lemma_chain_sub(code, base, exts, s, c11, st5, 73, 5);
    st5
}

// =========================================================================
// Phase 9: Top-Level Functional Equivalence Theorem
// =========================================================================

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_prime_step(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, sp: SpecConcreteState,
    h_ptr: u64, sched_ptr: u64, data_ptr: u64, data_len: u64,
) -> (res: (SpecConcreteState, Limb5, Limb5, Limb5, Limb5))
    requires
        spec_is_poly1305_avx2_code(code),
        (code_base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        s0.regs.len() == 128, s0.ymm.len() == 512, exts.len() >= 37,
        spec_poly_avx2_frame_ok(sp, s0, h_ptr, sched_ptr),
        sp.rip == (code_base + 83u64) as u64, data_len >= 64u64,
        spec_reg64(sp, REG_R8) == data_ptr, spec_reg64(sp, REG_R9) == data_len,
        (h_ptr as nat) + 40nat <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(sp, h_ptr, 40nat),
        (data_ptr as nat) + (data_len as nat) <= 0x1_0000_0000_0000_0000nat, spec_mem_range_readable(sp, data_ptr, data_len as nat),
        spec_read_h5_mem(sp.mem, h_ptr) == spec_read_h5_mem(s0.mem, h_ptr),
        spec_mem_bytes(sp.mem, data_ptr, data_len as nat) == spec_mem_bytes(s0.mem, data_ptr, data_len as nat),
    ensures ({
        let (s51, p0, m1, m2, m3) = res;
        let data = spec_mem_bytes(s0.mem, data_ptr, data_len as nat);
        let h_in = spec_read_h5_mem(s0.mem, h_ptr);
        let m0 = spec_unpack_16_limbs(spec_read_u64_le(data, 0), spec_read_u64_le(data, 8));
        let rem0 = (data_len - 64u64) as u64;
        &&& spec_exec_n(code, code_base, exts, sp, 37) == Some(s51)
        &&& s51.mem == sp.mem && spec_poly_avx2_frame_ok(s51, s0, h_ptr, sched_ptr)
        &&& s51.rip == (code_base + (if rem0 >= 64u64 { 266u64 } else { 750u64 })) as u64
        &&& spec_reg64(s51, REG_R8) == (data_ptr + 64u64) as u64
        &&& spec_reg64(s51, REG_R9) == rem0
        &&& spec_ymm_4q_v(s51, 14u8, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64, 0x03ff_ffffu64)
        &&& spec_ymm_4q_v(s51, 15u8, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64, 0x0100_0000u64)
        &&& p0 == spec_add_limb5(h_in, m0)
        &&& m1 == spec_unpack_16_limbs(spec_read_u64_le(data, 16), spec_read_u64_le(data, 24))
        &&& m2 == spec_unpack_16_limbs(spec_read_u64_le(data, 32), spec_read_u64_le(data, 40))
        &&& m3 == spec_unpack_16_limbs(spec_read_u64_le(data, 48), spec_read_u64_le(data, 56))
        &&& spec_ymms_5_v(s51, 0u8, p0, m1, m2, m3)
    }),
{
    let h_in = spec_read_h5_mem(s0.mem, h_ptr);
    let data = spec_mem_bytes(s0.mem, data_ptr, data_len as nat);
    let s25 = lemma_poly_avx2_init_h(code, code_base, exts.subrange(0, 11), sp, h_ptr);
    lemma_exec_from_subrange(code, code_base, exts, 0, 11, sp, 11);
    let rsp0 = spec_reg64(s0, REG_RSP); let sb = (rsp0 - 168u64) as u64;
    assert(spec_reg64(s25, REG_RCX) == h_ptr && spec_reg64(s25, REG_RDX) == sched_ptr
        && spec_reg64(s25, REG_R8) == data_ptr && spec_reg64(s25, REG_R9) == data_len && spec_reg64(s25, REG_RSP) == sb
        && spec_reg64(s25, 3u8) == spec_reg64(s0, 3u8) && spec_reg64(s25, 5u8) == spec_reg64(s0, 5u8)
        && spec_reg64(s25, 7u8) == spec_reg64(s0, 7u8) && spec_reg64(s25, 12u8) == spec_reg64(s0, 12u8)
        && spec_reg64(s25, 13u8) == spec_reg64(s0, 13u8) && spec_reg64(s25, 14u8) == spec_reg64(s0, 14u8)
        && spec_reg64(s25, 15u8) == spec_reg64(s0, 15u8));
    lemma_mem_range_readable_subrange(s25, data_ptr, data_len as nat, data_ptr, 64);
    let s47 = lemma_poly_avx2_unpack_add(code, code_base, exts.subrange(11, 33), s25, 135, 0u8, data_ptr, h_in, (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0));
    lemma_chain_sub(code, code_base, exts, sp, s25, s47, 11, 22);
    lemma_mem_bytes_read_u64_eq(sp.mem, data_ptr, data_len as nat, data, 0);
    lemma_mem_bytes_read_u64_eq(sp.mem, data_ptr, data_len as nat, data, 8);
    lemma_mem_bytes_read_u64_eq(sp.mem, data_ptr, data_len as nat, data, 16);
    lemma_mem_bytes_read_u64_eq(sp.mem, data_ptr, data_len as nat, data, 24);
    lemma_mem_bytes_read_u64_eq(sp.mem, data_ptr, data_len as nat, data, 32);
    lemma_mem_bytes_read_u64_eq(sp.mem, data_ptr, data_len as nat, data, 40);
    lemma_mem_bytes_read_u64_eq(sp.mem, data_ptr, data_len as nat, data, 48);
    lemma_mem_bytes_read_u64_eq(sp.mem, data_ptr, data_len as nat, data, 56);
    let m0 = spec_unpack_16_limbs(spec_read_u64_le(data, 0), spec_read_u64_le(data, 8));
    let m1 = spec_unpack_16_limbs(spec_read_u64_le(data, 16), spec_read_u64_le(data, 24));
    let m2 = spec_unpack_16_limbs(spec_read_u64_le(data, 32), spec_read_u64_le(data, 40));
    let m3 = spec_unpack_16_limbs(spec_read_u64_le(data, 48), spec_read_u64_le(data, 56));
    let p0 = spec_add_limb5(h_in, m0);
    assert(spec_add_limb5((0, 0, 0, 0, 0), m1) == m1 && spec_add_limb5((0, 0, 0, 0, 0), m2) == m2 && spec_add_limb5((0, 0, 0, 0, 0), m3) == m3);
    let s51 = step_advance64_jcc(code, code_base, exts.subrange(33, 37), s47, false);
    lemma_chain_sub(code, code_base, exts, sp, s47, s51, 33, 4);
    lemma_ymm_q_same_ymm(s47, s51);
    assert(data_ptr.wrapping_add(64u64) == (data_ptr + 64u64) as u64) by (bit_vector);
    assert(spec_reg64(s51, REG_RCX) == h_ptr && spec_reg64(s51, REG_RDX) == sched_ptr && spec_reg64(s51, REG_RSP) == sb
        && spec_reg64(s51, 3u8) == spec_reg64(s0, 3u8) && spec_reg64(s51, 5u8) == spec_reg64(s0, 5u8)
        && spec_reg64(s51, 7u8) == spec_reg64(s0, 7u8) && spec_reg64(s51, 12u8) == spec_reg64(s0, 12u8)
        && spec_reg64(s51, 13u8) == spec_reg64(s0, 13u8) && spec_reg64(s51, 14u8) == spec_reg64(s0, 14u8)
        && spec_reg64(s51, 15u8) == spec_reg64(s0, 15u8));
    (s51, p0, m1, m2, m3)
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_prime_math(h_in: Limb5, r1_l: Limb5, data: Seq<u8>)
    requires
        spec_limb5_lt(h_in, 0x0400_0000u64), spec_limb5_lt(r1_l, 0x0400_0000u64), data.len() >= 64,
    ensures ({
        let m0 = spec_unpack_16_limbs(spec_read_u64_le(data, 0), spec_read_u64_le(data, 8));
        let m1 = spec_unpack_16_limbs(spec_read_u64_le(data, 16), spec_read_u64_le(data, 24));
        let m2 = spec_unpack_16_limbs(spec_read_u64_le(data, 32), spec_read_u64_le(data, 40));
        let m3 = spec_unpack_16_limbs(spec_read_u64_le(data, 48), spec_read_u64_le(data, 56));
        let p0 = spec_add_limb5(h_in, m0);
        let acc_64 = spec_poly1305_blocks_from(h_in, r1_l.0, r1_l.1, r1_l.2, r1_l.3, r1_l.4, data.subrange(0, 64), 0x0100_0000u64, 0);
        spec_limb5_lt(p0, 0x0800_0000u64) && spec_limb5_lt(m1, 0x0800_0000u64)
            && spec_limb5_lt(m2, 0x0800_0000u64) && spec_limb5_lt(m3, 0x0800_0000u64)
            && spec_limb5_lt(acc_64, 0x0800_0000u64)
            && spec_4lane_fold_val(p0, m1, m2, m3, spec_eval_limb5(r1_l)) % (spec_poly1305_p() as int)
                == spec_eval_limb5(acc_64) % (spec_poly1305_p() as int)
    }),
{
    lemma_unpack_block_16_eq(spec_read_u64_le(data, 0), spec_read_u64_le(data, 8));
    lemma_unpack_block_16_eq(spec_read_u64_le(data, 16), spec_read_u64_le(data, 24));
    lemma_unpack_block_16_eq(spec_read_u64_le(data, 32), spec_read_u64_le(data, 40));
    lemma_unpack_block_16_eq(spec_read_u64_le(data, 48), spec_read_u64_le(data, 56));
    lemma_blocks_from_step_4(h_in, r1_l, data, 0);
    let m0 = spec_unpack_16_limbs(spec_read_u64_le(data, 0), spec_read_u64_le(data, 8));
    let p0 = spec_add_limb5(h_in, m0);
    assert(spec_eval_limb5(p0) == spec_eval_limb5(h_in) + spec_eval_limb5(m0));
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn lemma_poly_avx2_finish_step(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, s_fin: SpecConcreteState,
    h_ptr: u64, sched_ptr: u64, sched: Seq<u8>, ret_addr: u64,
    f0: Limb5, f1: Limb5, f2: Limb5, f3: Limb5,
) -> (sf: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (code_base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_win64_entry(s0, code_base, ret_addr, 168nat), exts.len() >= 159,
        spec_poly_avx2_frame_ok(s_fin, s0, h_ptr, sched_ptr),
        s_fin.rip == (code_base + 750u64) as u64,
        (h_ptr as nat) + 40nat <= 0x1_0000_0000_0000_0000nat,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat,
        spec_mem_range_writable(s_fin, h_ptr, 40nat), spec_mem_range_readable(s_fin, sched_ptr, 288nat),
        sched == spec_mem_bytes(s_fin.mem, sched_ptr, 288nat), spec_poly1305_r4_sched_wf(sched),
        spec_ranges_disjoint(h_ptr, 40nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 176nat),
        spec_read_u64_mem(s_fin.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        spec_limb5_lt(f0, 0x0800_0000u64) && spec_limb5_lt(f1, 0x0800_0000u64)
            && spec_limb5_lt(f2, 0x0800_0000u64) && spec_limb5_lt(f3, 0x0800_0000u64),
        spec_ymms_5_v(s_fin, 0u8, f0, f1, f2, f3),
    ensures
        spec_exec_n(code, code_base, exts, s_fin, 159) == Some(sf),
        sf.rip == ret_addr, sf.regs.len() == 128, sf.ymm.len() == 512,
        spec_reg64(sf, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_add(8u64),
        win64_callee_saved_gprs_eq(s0, sf), win64_callee_saved_xmm_eq(s0, sf),
        ymm_volatile_zeroed(sf), ymm_upper_zeroed(sf),
        spec_mem_eq_outside2(s0.mem, sf.mem, h_ptr, 40nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        ({
            let h_out = spec_read_h5_mem(sf.mem, h_ptr);
            let r1_l = spec_sched_lane_r(sched, 3);
            spec_limb5_lt(h_out, 0x0400_0000u64)
                && spec_eval_limb5(h_out) % (spec_poly1305_p() as int)
                    == spec_4lane_fold_val(f0, f1, f2, f3, spec_eval_limb5(r1_l)) % (spec_poly1305_p() as int)
        }),
{
    lemma_sched_wf_lanes(sched);
    let rsp0 = spec_reg64(s0, REG_RSP); let sb = (rsp0 - 168u64) as u64;
    let r4_l = spec_sched_lane_r(sched, 0); let r3_l = spec_sched_lane_r(sched, 1);
    let r2_l = spec_sched_lane_r(sched, 2); let r1_l = spec_sched_lane_r(sched, 3);
    let s_mul = lemma_poly_avx2_mul5(code, code_base, exts.subrange(0, 54), s_fin, false, sched_ptr, sched, f0, f1, f2, f3);
    lemma_exec_from_subrange(code, code_base, exts, 0, 54, s_fin, 54);
    lemma_4way_final_fold_congruence(f0, f1, f2, f3, r4_l, r3_l, r2_l, r1_l);
    let d0 = spec_mul5_lane(f0, r4_l); let d1 = spec_mul5_lane(f1, r3_l);
    let d2 = spec_mul5_lane(f2, r2_l); let d3 = spec_mul5_lane(f3, r1_l);
    let s_st = lemma_poly_avx2_hsum_carry_store(code, code_base, exts.subrange(54, 132), s_mul, h_ptr, d0, d1, d2, d3);
    lemma_chain_sub(code, code_base, exts, s_fin, s_mul, s_st, 54, 78);
    lemma_mem_read_u64_frame(s_mul.mem, s_st.mem, h_ptr, 40, (rsp0 - 8u64) as u64);
    lemma_mem_read_u64_frame(s_mul.mem, s_st.mem, h_ptr, 40, rsp0);
    assert forall|i: int| 0 <= i < 10 implies #[trigger] spec_mem_16(s_st.mem, (sb + (i * 16) as u64) as u64) == spec_xmm(s0, (6 + i) as u8) by {
        lemma_mem_bytes_eq_of_outside(s_mul.mem, s_st.mem, h_ptr, 40, (sb + (i * 16) as u64) as u64, 16);
        assert(spec_mem_16(s_st.mem, (sb + (i * 16) as u64) as u64) =~= spec_mem_16(s_mul.mem, (sb + (i * 16) as u64) as u64));
    };
    let sf = lemma_poly_avx2_epilogue(code, code_base, exts.subrange(132, 159), s0, s_st, ret_addr);
    lemma_chain_sub(code, code_base, exts, s_fin, s_st, sf, 132, 27);
    assert(spec_mem_eq_outside2(s0.mem, sf.mem, h_ptr, 40nat, sb, 168nat));
    sf
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn theorem_poly1305_blocks_avx2_equiv_inner(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
    h_ptr: u64, sched_ptr: u64, data_ptr: u64, data_len: u64, ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        spec_is_poly1305_avx2_code(code),
        (code_base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_win64_entry(s0, code_base, ret_addr, 168nat),
        exts.len() >= spec_poly1305_avx2_steps(data_len as nat),
        spec_reg64(s0, REG_RCX) == h_ptr, spec_reg64(s0, REG_RDX) == sched_ptr,
        spec_reg64(s0, REG_R8) == data_ptr, spec_reg64(s0, REG_R9) == data_len,
        (h_ptr as nat) + 40nat <= 0x1_0000_0000_0000_0000nat,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat,
        (data_ptr as nat) + (data_len as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_mem_range_writable(s0, h_ptr, 40nat), spec_mem_range_readable(s0, h_ptr, 40nat),
        spec_mem_range_readable(s0, sched_ptr, 288nat), spec_mem_range_readable(s0, data_ptr, data_len as nat),
        spec_mem_range_writable_ns(s0, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        spec_ranges_disjoint(h_ptr, 40nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 176nat),
        spec_ranges_disjoint(sched_ptr, 288nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        spec_ranges_disjoint(data_ptr, data_len as nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        spec_ranges_disjoint(h_ptr, 40nat, sched_ptr, 288nat),
        spec_ranges_disjoint(h_ptr, 40nat, data_ptr, data_len as nat),
        spec_limb5_lt(spec_read_h5_mem(s0.mem, h_ptr), 0x0400_0000u64),
        spec_poly1305_r4_sched_wf(spec_mem_bytes(s0.mem, sched_ptr, 288nat)),
    ensures
        spec_exec_n(code, code_base, exts, s0, spec_poly1305_avx2_steps(data_len as nat)) == Some(sf),
        sf.rip == ret_addr, sf.regs.len() == 128, sf.ymm.len() == 512,
        spec_reg64(sf, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_add(8u64),
        win64_callee_saved_gprs_eq(s0, sf), win64_callee_saved_xmm_eq(s0, sf),
        ymm_volatile_zeroed(sf), ymm_upper_zeroed(sf),
        spec_mem_eq_outside2(s0.mem, sf.mem, h_ptr, 40nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        ({
            let h_in = spec_read_h5_mem(s0.mem, h_ptr);
            let h_out = spec_read_h5_mem(sf.mem, h_ptr);
            let sched = spec_mem_bytes(s0.mem, sched_ptr, 288nat);
            let data = spec_mem_bytes(s0.mem, data_ptr, data_len as nat);
            let bulk: nat = ((data_len as nat) / 64) * 64;
            let spec_h = spec_poly1305_blocks(
                seq![h_in.0, h_in.1, h_in.2, h_in.3, h_in.4],
                spec_poly1305_r_from_sched(sched), data.subrange(0, bulk as int), 0x0100_0000u64,
            );
            &&& spec_limb5_lt(h_out, 0x0400_0000u64)
            &&& spec_eval_limb5(h_out) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int)
                    % (spec_poly1305_p() as int)
        }),
{
    let rsp0 = spec_reg64(s0, REG_RSP); let sb = (rsp0 - 168u64) as u64;
    let h_in = spec_read_h5_mem(s0.mem, h_ptr);
    let sched = spec_mem_bytes(s0.mem, sched_ptr, 288nat);
    let data = spec_mem_bytes(s0.mem, data_ptr, data_len as nat);
    lemma_sched_wf_lanes(sched);
    let r1_l = spec_sched_lane_r(sched, 3);
    assert(spec_poly1305_r_from_sched(sched) =~= seq![r1_l.0, r1_l.1, r1_l.2, r1_l.3, r1_l.4]);

    let sp = lemma_poly_avx2_prologue(code, code_base, exts.subrange(0, 14), s0, h_ptr, sched_ptr, data_ptr, data_len);
    lemma_exec_from_subrange(code, code_base, exts, 0, 14, s0, 14);
    lemma_mem_read_u64_frame(s0.mem, sp.mem, sb, 168, rsp0);
    if data_len < 64u64 {
        let sf = lemma_poly_avx2_epilogue(code, code_base, exts.subrange(14, 41), s0, sp, ret_addr);
        lemma_chain_sub(code, code_base, exts, s0, sp, sf, 14, 27);
        lemma_poly1305_blocks_eq_from(h_in, r1_l, data.subrange(0, 0));
        assert(((data_len as nat) / 64) * 64 == 0);
        assert(spec_read_h5_mem(sf.mem, h_ptr) == h_in) by {
            lemma_mem_read_u64_frame(s0.mem, sf.mem, sb, 168, h_ptr);
            lemma_mem_read_u64_frame(s0.mem, sf.mem, sb, 168, (h_ptr + 8u64) as u64);
            lemma_mem_read_u64_frame(s0.mem, sf.mem, sb, 168, (h_ptr + 16u64) as u64);
            lemma_mem_read_u64_frame(s0.mem, sf.mem, sb, 168, (h_ptr + 24u64) as u64);
            lemma_mem_read_u64_frame(s0.mem, sf.mem, sb, 168, (h_ptr + 32u64) as u64);
        };
        return sf;
    }
    let bulk: nat = ((data_len as nat) / 64) * 64;
    assert(spec_read_h5_mem(sp.mem, h_ptr) == h_in) by {
        lemma_mem_read_u64_frame(s0.mem, sp.mem, sb, 168, h_ptr);
        lemma_mem_read_u64_frame(s0.mem, sp.mem, sb, 168, (h_ptr + 8u64) as u64);
        lemma_mem_read_u64_frame(s0.mem, sp.mem, sb, 168, (h_ptr + 16u64) as u64);
        lemma_mem_read_u64_frame(s0.mem, sp.mem, sb, 168, (h_ptr + 24u64) as u64);
        lemma_mem_read_u64_frame(s0.mem, sp.mem, sb, 168, (h_ptr + 32u64) as u64);
    };
    lemma_mem_bytes_eq_of_outside(s0.mem, sp.mem, sb, 168, sched_ptr, 288);
    lemma_mem_bytes_eq_of_outside(s0.mem, sp.mem, sb, 168, data_ptr, data_len as nat);
    let (s51, p0, m1, m2, m3) = lemma_poly_avx2_prime_step(code, code_base, exts.subrange(14, 51), s0, sp, h_ptr, sched_ptr, data_ptr, data_len);
    lemma_chain_sub(code, code_base, exts, s0, sp, s51, 14, 37);
    lemma_poly_avx2_prime_math(h_in, r1_l, data);

    let rem0 = (data_len - 64u64) as u64;
    let q_loop: nat = (((data_len as nat) / 64) - 1) as nat;
    let (s_fin, f0, f1, f2, f3) = if rem0 >= 64u64 {
        assert(q_loop == (((data_len as nat) - 64) / 64));
        let (sl, f0, f1, f2, f3) = lemma_poly_avx2_loop_ind(
            code, code_base, exts.subrange(51, (51 + 100 * q_loop) as int), s51,
            sched_ptr, sched, data_ptr, data, data_len, 64, h_in, p0, m1, m2, m3,
        );
        lemma_chain_sub(code, code_base, exts, s0, s51, sl, 51, (100 * q_loop) as nat);
        assert(spec_reg64(sl, REG_RCX) == h_ptr && spec_reg64(sl, REG_RDX) == sched_ptr && spec_reg64(sl, REG_RSP) == sb
            && spec_reg64(sl, 3u8) == spec_reg64(s0, 3u8) && spec_reg64(sl, 5u8) == spec_reg64(s0, 5u8)
            && spec_reg64(sl, 7u8) == spec_reg64(s0, 7u8) && spec_reg64(sl, 12u8) == spec_reg64(s0, 12u8)
            && spec_reg64(sl, 13u8) == spec_reg64(s0, 13u8) && spec_reg64(sl, 14u8) == spec_reg64(s0, 14u8)
            && spec_reg64(sl, 15u8) == spec_reg64(s0, 15u8));
        (sl, f0, f1, f2, f3)
    } else {
        assert(bulk == 64 && q_loop == 0);
        assert(data.subrange(0, 64) =~= data.subrange(0, bulk as int));
        (s51, p0, m1, m2, m3)
    };
    let n_pre: nat = (51 + 100 * q_loop) as nat;
    assert(n_pre + 159 == spec_poly1305_avx2_steps(data_len as nat));
    let sf = lemma_poly_avx2_finish_step(code, code_base, exts.subrange(n_pre as int, (n_pre + 159) as int), s0, s_fin, h_ptr, sched_ptr, sched, ret_addr, f0, f1, f2, f3);
    lemma_chain_sub(code, code_base, exts, s0, s_fin, sf, n_pre, 159);
    lemma_poly1305_blocks_eq_from(h_in, r1_l, data.subrange(0, bulk as int));
    sf
}

#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub proof fn theorem_poly1305_blocks_avx2_equiv(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState,
    h_ptr: u64, sched_ptr: u64, data_ptr: u64, data_len: u64, ret_addr: u64,
) -> (sf: SpecConcreteState)
    requires
        code == UWS_POLY1305_BLOCKS_AVX2_BYTES@,
        (code_base as nat) + (POLY1305_AVX2_LEN as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_win64_entry(s0, code_base, ret_addr, 168nat),
        exts.len() >= spec_poly1305_avx2_steps(data_len as nat),
        spec_reg64(s0, REG_RCX) == h_ptr, spec_reg64(s0, REG_RDX) == sched_ptr,
        spec_reg64(s0, REG_R8) == data_ptr, spec_reg64(s0, REG_R9) == data_len,
        (h_ptr as nat) + 40nat <= 0x1_0000_0000_0000_0000nat,
        (sched_ptr as nat) + 288nat <= 0x1_0000_0000_0000_0000nat,
        (data_ptr as nat) + (data_len as nat) <= 0x1_0000_0000_0000_0000nat,
        spec_mem_range_writable(s0, h_ptr, 40nat), spec_mem_range_readable(s0, h_ptr, 40nat),
        spec_mem_range_readable(s0, sched_ptr, 288nat), spec_mem_range_readable(s0, data_ptr, data_len as nat),
        spec_mem_range_writable_ns(s0, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        spec_ranges_disjoint(h_ptr, 40nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 176nat),
        spec_ranges_disjoint(sched_ptr, 288nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        spec_ranges_disjoint(data_ptr, data_len as nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        spec_ranges_disjoint(h_ptr, 40nat, sched_ptr, 288nat),
        spec_ranges_disjoint(h_ptr, 40nat, data_ptr, data_len as nat),
        spec_limb5_lt(spec_read_h5_mem(s0.mem, h_ptr), 0x0400_0000u64),
        spec_poly1305_r4_sched_wf(spec_mem_bytes(s0.mem, sched_ptr, 288nat)),
    ensures
        spec_exec_n(code, code_base, exts, s0, spec_poly1305_avx2_steps(data_len as nat)) == Some(sf),
        sf.rip == ret_addr, sf.regs.len() == 128, sf.ymm.len() == 512,
        spec_reg64(sf, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_add(8u64),
        win64_callee_saved_gprs_eq(s0, sf), win64_callee_saved_xmm_eq(s0, sf),
        ymm_volatile_zeroed(sf), ymm_upper_zeroed(sf),
        spec_mem_eq_outside2(s0.mem, sf.mem, h_ptr, 40nat, (spec_reg64(s0, REG_RSP) - 168u64) as u64, 168nat),
        ({
            let h_in = spec_read_h5_mem(s0.mem, h_ptr);
            let h_out = spec_read_h5_mem(sf.mem, h_ptr);
            let sched = spec_mem_bytes(s0.mem, sched_ptr, 288nat);
            let data = spec_mem_bytes(s0.mem, data_ptr, data_len as nat);
            let bulk: nat = ((data_len as nat) / 64) * 64;
            let spec_h = spec_poly1305_blocks(
                seq![h_in.0, h_in.1, h_in.2, h_in.3, h_in.4],
                spec_poly1305_r_from_sched(sched), data.subrange(0, bulk as int), 0x0100_0000u64,
            );
            &&& spec_limb5_lt(h_out, 0x0400_0000u64)
            &&& spec_eval_limb5(h_out) % (spec_poly1305_p() as int)
                == spec_poly1305_eval5(spec_h[0] as int, spec_h[1] as int, spec_h[2] as int, spec_h[3] as int, spec_h[4] as int)
                    % (spec_poly1305_p() as int)
        }),
{
    lemma_intro_poly_avx2_code(code);
    theorem_poly1305_blocks_avx2_equiv_inner(code, code_base, exts, s0, h_ptr, sched_ptr, data_ptr, data_len, ret_addr)
}

} // verus!
