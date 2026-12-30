//! Verus machine-code functional-equivalence proof for `uws_keccak_f1600_x4_avx2`
//! (`3,417` bytes, `562` instructions, `7,335` dynamic execution steps).
//!
//! Directly executes `UWS_KECCAK_F1600_X4_AVX2_BYTES` over `uws_x86_ct`'s concrete
//! `spec_decode_x86_64`, `eval_inst_ext_spec`, and `eval_simd_inst_spec` semantics.

use vstd::prelude::*;

verus! {

use crate::decode_lemmas::*;
use crate::exec_proof::*;
use crate::exec_proof::spec_ranges_disjoint;
use crate::kernel_bytes::UWS_KECCAK_F1600_X4_AVX2_BYTES;
use crate::simd_exec_hs::*;
use crate::simd_exec_hs::{lemma_decode_inc_r64, lemma_step_inc_r64};
use uws_tls::keccak::{
    KECCAK_RC, spec_keccak_chi, spec_keccak_f1600, spec_keccak_iota, spec_keccak_pi,
    spec_keccak_rho, spec_keccak_rho_offset, spec_keccak_round, spec_keccak_rounds,
    spec_keccak_theta, spec_rotl64, spec_theta_c, spec_theta_d,
};
use uws_x86_ct::isa::decoder::{spec_alu_op_from_code, spec_decode_x86_64, spec_dummy_mem, spec_sext_u32_to_i64, spec_sext_u32_to_u64, spec_sext_u8_to_u64};
use uws_x86_ct::isa::model::*;
use uws_x86_ct::isa::simd::*;

#[verifier::opaque]
spec fn spec_keccak_code() -> Seq<u8> {
    UWS_KECCAK_F1600_X4_AVX2_BYTES@
}

#[verifier::spinoff_prover]
proof fn lemma_rotl64_xor_comm(a: u64, b: u64, n: u64)
    requires 1 <= n <= 63,
    ensures ((a << n) | (a >> sub(64u64, n))) ^ b == b ^ spec_rotl64(a, n),
{
    assert(((a << n) | (a >> sub(64u64, n))) ^ b == b ^ ((a << n) | (a >> sub(64u64, n)))) by (bit_vector)
        requires 1 <= n <= 63;
}

#[verifier::spinoff_prover]
proof fn lemma_ymm_u64_load_lane(mem: Map<u64, u8>, ea: u64, lane: int)
    requires 0 <= lane < 4, (ea as nat) + 32 <= (u64::MAX as nat) + 1,
    ensures spec_ymm_u64(Seq::new(32, |i: int| mem[((ea as int) + i) as u64]), lane)
        == spec_read_u64_mem(mem, ((ea as int) + lane * 8) as u64),
{
}

#[verifier::spinoff_prover]
proof fn lemma_ymm_u64_mem_lane(mem: Map<u64, u8>, ea: u64, lane: int)
    requires 0 <= lane < 4, (ea as nat) + 32 <= (u64::MAX as nat) + 1,
    ensures spec_ymm_u64(Seq::new(32, |i: int| mem[((ea as int) + i) as u64]), lane)
        == spec_read_u64_mem(mem, ((ea as int) + lane * 8) as u64),
{
}

#[verifier::spinoff_prover]
proof fn lemma_ymm_u64_store_lane(mem: Map<u64, u8>, ea: u64, val: Seq<u8>, lane: int)
    requires
        val.len() == 32,
        0 <= lane < 4,
        (ea as nat) + 32 <= (u64::MAX as nat) + 1,
        forall|i: int| 0 <= i < 32 ==> #[trigger] mem[((ea as int) + i) as u64] == val[i],
    ensures
        spec_read_u64_mem(mem, ((ea as int) + lane * 8) as u64) == spec_ymm_u64(val, lane),
{
    let a = ((ea as int) + lane * 8) as u64;
    let o = lane * 8;
    assert(mem[((ea as int) + (o + 0)) as u64] == val[o + 0] && ((ea as int) + (o + 0)) as u64 == (a + 0u64) as u64);
    assert(mem[((ea as int) + (o + 1)) as u64] == val[o + 1] && ((ea as int) + (o + 1)) as u64 == (a + 1u64) as u64);
    assert(mem[((ea as int) + (o + 2)) as u64] == val[o + 2] && ((ea as int) + (o + 2)) as u64 == (a + 2u64) as u64);
    assert(mem[((ea as int) + (o + 3)) as u64] == val[o + 3] && ((ea as int) + (o + 3)) as u64 == (a + 3u64) as u64);
    assert(mem[((ea as int) + (o + 4)) as u64] == val[o + 4] && ((ea as int) + (o + 4)) as u64 == (a + 4u64) as u64);
    assert(mem[((ea as int) + (o + 5)) as u64] == val[o + 5] && ((ea as int) + (o + 5)) as u64 == (a + 5u64) as u64);
    assert(mem[((ea as int) + (o + 6)) as u64] == val[o + 6] && ((ea as int) + (o + 6)) as u64 == (a + 6u64) as u64);
    assert(mem[((ea as int) + (o + 7)) as u64] == val[o + 7] && ((ea as int) + (o + 7)) as u64 == (a + 7u64) as u64);
}

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_r8_disp(s: SpecConcreteState, disp: i64, ft: u64)
    requires s.regs.len() == 128, 0 <= disp && disp <= 1600,
    ensures spec_eval_addr_concrete(s, MemAddr { base: Some(REG_R8), index: None, disp, rip_rel: false }, ft)
        == Some(((spec_reg64(s, REG_R8) as int) + disp as int) as u64),
{
    let bv = spec_reg64(s, REG_R8);
    assert(bv.wrapping_add(disp as u64) == ((bv as int) + (disp as int)) as u64) by (bit_vector)
        requires 0 <= disp && disp <= 1600;
}

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_rdx_r12_8(s: SpecConcreteState, disp: i64, ft: u64)
    requires
        s.regs.len() == 128,
        0 <= disp && disp <= 8,
        spec_reg64(s, REG_R12) <= 22,
        (spec_reg64(s, REG_RDX) as nat) + 192 <= (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(REG_RDX), index: Some((REG_R12, 8u8)), disp, rip_rel: false }, ft)
            == Some((spec_reg64(s, REG_RDX) + spec_reg64(s, REG_R12) * 8 + (disp as u64)) as u64),
{
}

#[verifier::spinoff_prover]
proof fn lemma_mem_bytes_readable_sub(s: SpecConcreteState, base: u64, len: nat, sub: u64, sub_len: nat)
    requires
        spec_mem_range_readable(s, base, len),
        (base as nat) <= (sub as nat),
        (sub as nat) + sub_len <= (base as nat) + len,
    ensures
        spec_mem_bytes_readable(s.mem_readable, sub, sub_len),
{
    lemma_mem_range_readable_subrange(s, base, len, sub, sub_len);
    assert forall|k: int| 0 <= k < (sub_len as int)
        implies #[trigger] s.mem_readable[((sub as int) + k) as u64] by {
        assert(((sub as nat) + (k as nat)) as u64 == ((sub as int) + k) as u64);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_rounds_len(a: Seq<u64>, n: nat)
    requires a.len() == 25,
    ensures spec_keccak_rounds(a, n).len() == 25,
    decreases n,
{
    if n == 0 {
        assert(spec_keccak_rounds(a, 0) == a) by { reveal(spec_keccak_rounds); };
    } else {
        lemma_keccak_rounds_len(a, (n - 1) as nat);
        assert(spec_keccak_rounds(a, n).len() == 25) by {
            reveal(spec_keccak_rounds);
            reveal(spec_keccak_round);
            reveal(spec_keccak_theta);
            reveal(spec_keccak_rho);
            reveal(spec_keccak_pi);
            reveal(spec_keccak_chi);
            reveal(spec_keccak_iota);
        };
    }
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_rounds_step(a: Seq<u64>, r: nat)
    requires r < 24,
    ensures spec_keccak_rounds(a, r + 1) == spec_keccak_round(spec_keccak_rounds(a, r), r as int),
{
    assert(spec_keccak_rounds(a, r + 1) == spec_keccak_round(spec_keccak_rounds(a, r), r as int)) by {
        reveal(spec_keccak_rounds);
    };
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_rounds_zero_eq(a: Seq<u64>)
    ensures spec_keccak_rounds(a, 0) == a,
{
    assert(spec_keccak_rounds(a, 0) == a) by { reveal(spec_keccak_rounds); };
}



/// 5-step Keccak θ+ρ+π lane: load `[r8 + src_disp]`, xor `ymm(d_reg)`, rotate left by `shl` (`shr = 64 - shl`) into `ymm(dst)`.
#[verifier::spinoff_prover]
proof fn lemma_keccak_rho_pi5(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, off: nat, r8_ptr: u64, src_disp: i64, disp_kind: u8, vpxor_len: usize,
    d_reg: u8, dst: u8, shl: u8, shr: u8, in_vals: [u64; 4], d_vals: [u64; 4],
) -> (s_out: SpecConcreteState)
    requires
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        vpxor_len == 4usize || vpxor_len == 5usize,
        off + (if disp_kind == 0u8 { 5nat } else if disp_kind == 1u8 { 6nat } else { 9nat }) + (vpxor_len as nat) + 17 <= code.len(),
        code.len() == 3417,
        idx + 5 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        0 <= src_disp && src_disp <= 1568,
        disp_kind <= 2u8,
        5u8 <= d_reg && d_reg < 10u8,
        10u8 <= dst && dst < 15u8,
        1u8 <= shl && shl < 64u8,
        shr == (64u8 - shl) as u8,
        spec_decode_x86_64(code, off as int, s0.rip) == Some((X86Inst::Simd(SimdInst::VmovdquLoad {
            is_256: true, dst: 15u8, src: MemAddr { base: Some(REG_R8), index: None, disp: src_disp, rip_rel: false },
        }), if disp_kind == 0u8 { 5usize } else if disp_kind == 1u8 { 6usize } else { 9usize })),
        ({
            let o1 = off + (if disp_kind == 0u8 { 5nat } else if disp_kind == 1u8 { 6nat } else { 9nat });
            let vl = vpxor_len as nat;
            let s1r = s0.rip.wrapping_add(if disp_kind == 0u8 { 5u64 } else if disp_kind == 1u8 { 6u64 } else { 9u64 });
            spec_decode_x86_64(code, o1 as int, s1r) == Some((X86Inst::Simd(SimdInst::SimdBin {
                op: SimdAluOp::Vpxor, is_256: true, dst: 15u8, src1: 15u8, src2_is_mem: false, src2_reg: d_reg, src2_mem: spec_dummy_mem(),
            }), vpxor_len))
            && spec_decode_x86_64(code, (o1 + vl) as int, s1r.wrapping_add(vpxor_len as u64)) == Some((X86Inst::Simd(SimdInst::SimdShiftImm {
                op: SimdShiftImmOp::Vpsllq, is_256: true, dst: dst, src: 15u8, imm: shl,
            }), 6usize))
            && spec_decode_x86_64(code, (o1 + vl + 6) as int, s1r.wrapping_add((vl + 6) as u64)) == Some((X86Inst::Simd(SimdInst::SimdShiftImm {
                op: SimdShiftImmOp::Vpsrlq, is_256: true, dst: 15u8, src: 15u8, imm: shr,
            }), 6usize))
            && spec_decode_x86_64(code, (o1 + vl + 12) as int, s1r.wrapping_add((vl + 12) as u64)) == Some((X86Inst::Simd(SimdInst::SimdBin {
                op: SimdAluOp::Vpor, is_256: true, dst: dst, src1: dst, src2_is_mem: false, src2_reg: 15u8, src2_mem: spec_dummy_mem(),
            }), 5usize))
        }),
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + src_disp + l * 8) as u64) == in_vals[l],
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, d_reg), l) == d_vals[l],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 5) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add((off + (if disp_kind == 0u8 { 5nat } else if disp_kind == 1u8 { 6nat } else { 9nat }) + (vpxor_len as nat) + 17) as u64),
        forall|r: u8| r < 16u8 && r != dst && r != 15u8 ==> #[trigger] spec_read_ymm_concrete(s_out.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, dst), l) == spec_rotl64(in_vals[l] ^ d_vals[l], shl as u64),
{
    let l0: usize = if disp_kind == 0u8 { 5usize } else if disp_kind == 1u8 { 6usize } else { 9usize };
    assert((s0.rip as int) == (code_base as int) + (off as int));
    let ea = ((r8_ptr as int) + src_disp) as u64;
    lemma_eval_addr_r8_disp(s0, src_disp, s0.rip.wrapping_add(l0 as u64));
    lemma_mem_bytes_readable_sub(s0, r8_ptr, 1600, ea, 32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 0) as int], s0, l0, true, 15u8, MemAddr { base: Some(REG_R8), index: None, disp: src_disp, rip_rel: false }, ea);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, vpxor_len, SimdAluOp::Vpxor, true, 15u8, 15u8, d_reg);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    let s3 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 2) as int], s2, 6usize, SimdShiftImmOp::Vpsllq, dst, 15u8, shl);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    let s4 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 3) as int], s3, 6usize, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, shr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    let s5 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 4) as int], s4, 5usize, SimdAluOp::Vpor, true, dst, dst, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, dst), l) == spec_rotl64(in_vals[l] ^ d_vals[l], shl as u64) by {
        lemma_ymm_u64_load_lane(s0.mem, ea, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s1.ymm, 15u8), spec_read_ymm_concrete(s1.ymm, d_reg), l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s2.ymm, 15u8), shl, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s3.ymm, 15u8), shr, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s4.ymm, dst), spec_read_ymm_concrete(s4.ymm, 15u8), l);
        assert(sub(64u64, shl as u64) == shr as u64);
    }
    s5
}

/// 3-step Keccak χ + store lane: `vpandn ymm15, ymm(a), ymm(b); vpxor ymm15, ymm(c), ymm15; vmovdqu [r8 + dst_disp], ymm15`.
#[verifier::spinoff_prover]
proof fn lemma_keccak_chi_store3(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, off: nat, r8_ptr: u64, dst_disp: i64, disp_kind: u8,
    c_reg: u8, a_reg: u8, b_reg: u8,
    c_vals: [u64; 4], a_vals: [u64; 4], b_vals: [u64; 4],
) -> (s_out: SpecConcreteState)
    requires
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        off + 10 + (if disp_kind == 0u8 { 5nat } else if disp_kind == 1u8 { 6nat } else { 9nat }) <= code.len(),
        code.len() == 3417,
        idx + 3 <= exts.len(),
        disp_kind <= 2u8,
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(off as u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        0 <= dst_disp && dst_disp <= 1568,
        10u8 <= c_reg && c_reg < 15u8,
        10u8 <= a_reg && a_reg < 15u8,
        10u8 <= b_reg && b_reg < 15u8,
        spec_decode_x86_64(code, off as int, s0.rip) == Some((X86Inst::Simd(SimdInst::SimdBin {
            op: SimdAluOp::Vpandn, is_256: true, dst: 15u8, src1: a_reg, src2_is_mem: false, src2_reg: b_reg, src2_mem: spec_dummy_mem(),
        }), 5usize)),
        spec_decode_x86_64(code, (off + 5) as int, s0.rip.wrapping_add(5u64)) == Some((X86Inst::Simd(SimdInst::SimdBin {
            op: SimdAluOp::Vpxor, is_256: true, dst: 15u8, src1: c_reg, src2_is_mem: false, src2_reg: 15u8, src2_mem: spec_dummy_mem(),
        }), 5usize)),
        spec_decode_x86_64(code, (off + 10) as int, s0.rip.wrapping_add(10u64)) == Some((X86Inst::Simd(SimdInst::VmovdquStore {
            is_256: true, dst: MemAddr { base: Some(REG_R8), index: None, disp: dst_disp, rip_rel: false }, src: 15u8,
        }), if disp_kind == 0u8 { 5usize } else if disp_kind == 1u8 { 6usize } else { 9usize })),
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, c_reg), l) == c_vals[l],
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, a_reg), l) == a_vals[l],
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, b_reg), l) == b_vals[l],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 3) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add((off + 10 + (if disp_kind == 0u8 { 5nat } else if disp_kind == 1u8 { 6nat } else { 9nat })) as u64),
        forall|r: u8| r < 16u8 && r != 15u8 ==> #[trigger] spec_read_ymm_concrete(s_out.ymm, r) == spec_read_ymm_concrete(s0.ymm, r),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + dst_disp) as u64, 32),
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + dst_disp + l * 8) as u64) == (c_vals[l] ^ (!a_vals[l] & b_vals[l])),
{
    let l2: usize = if disp_kind == 0u8 { 5usize } else if disp_kind == 1u8 { 6usize } else { 9usize };
    assert((s0.rip as int) == (code_base as int) + (off as int));
    let ea = ((r8_ptr as int) + dst_disp) as u64;
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s0, 5usize, SimdAluOp::Vpandn, true, 15u8, a_reg, b_reg);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdAluOp::Vpxor, true, 15u8, c_reg, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_eval_addr_r8_disp(s2, dst_disp, s2.rip.wrapping_add(l2 as u64));
    lemma_mem_range_rws_subrange(s2, r8_ptr, 1600, ea, 32);
    let s3 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 2) as int], s2, l2, true, MemAddr { base: Some(REG_R8), index: None, disp: dst_disp, rip_rel: false }, 15u8, ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s3.mem, ((r8_ptr as int) + dst_disp + l * 8) as u64) == (c_vals[l] ^ (!a_vals[l] & b_vals[l])) by {
        lemma_ymm_u64_bin_op(SimdAluOp::Vpandn, spec_read_ymm_concrete(s0.ymm, a_reg), spec_read_ymm_concrete(s0.ymm, b_reg), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s1.ymm, c_reg), spec_read_ymm_concrete(s1.ymm, 15u8), l);
        lemma_ymm_u64_store_lane(s3.mem, ea, spec_read_ymm_concrete(s2.ymm, 15u8), l);
    }
    s3
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_theta_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x0095] == 0xc4u8 && code[0x0096] == 0xc1u8 && code[0x0097] == 0x7eu8 && code[0x0098] == 0x6fu8 && code[0x0099] == 0x00u8,
        code[0x009a] == 0xc4u8 && code[0x009b] == 0xc1u8 && code[0x009c] == 0x7du8 && code[0x009d] == 0xefu8 && code[0x009e] == 0x80u8 && code[0x009f] == 0xa0u8 && code[0x00a0] == 0x00u8 && code[0x00a1] == 0x00u8 && code[0x00a2] == 0x00u8,
        code[0x00a3] == 0xc4u8 && code[0x00a4] == 0xc1u8 && code[0x00a5] == 0x7du8 && code[0x00a6] == 0xefu8 && code[0x00a7] == 0x80u8 && code[0x00a8] == 0x40u8 && code[0x00a9] == 0x01u8 && code[0x00aa] == 0x00u8 && code[0x00ab] == 0x00u8,
        code[0x00ac] == 0xc4u8 && code[0x00ad] == 0xc1u8 && code[0x00ae] == 0x7du8 && code[0x00af] == 0xefu8 && code[0x00b0] == 0x80u8 && code[0x00b1] == 0xe0u8 && code[0x00b2] == 0x01u8 && code[0x00b3] == 0x00u8 && code[0x00b4] == 0x00u8,
        code[0x00b5] == 0xc4u8 && code[0x00b6] == 0xc1u8 && code[0x00b7] == 0x7du8 && code[0x00b8] == 0xefu8 && code[0x00b9] == 0x80u8 && code[0x00ba] == 0x80u8 && code[0x00bb] == 0x02u8 && code[0x00bc] == 0x00u8 && code[0x00bd] == 0x00u8,
        code[0x00be] == 0xc4u8 && code[0x00bf] == 0xc1u8 && code[0x00c0] == 0x7eu8 && code[0x00c1] == 0x6fu8 && code[0x00c2] == 0x48u8 && code[0x00c3] == 0x20u8,
        code[0x00c4] == 0xc4u8 && code[0x00c5] == 0xc1u8 && code[0x00c6] == 0x75u8 && code[0x00c7] == 0xefu8 && code[0x00c8] == 0x88u8 && code[0x00c9] == 0xc0u8 && code[0x00ca] == 0x00u8 && code[0x00cb] == 0x00u8 && code[0x00cc] == 0x00u8,
        code[0x00cd] == 0xc4u8 && code[0x00ce] == 0xc1u8 && code[0x00cf] == 0x75u8 && code[0x00d0] == 0xefu8 && code[0x00d1] == 0x88u8 && code[0x00d2] == 0x60u8 && code[0x00d3] == 0x01u8 && code[0x00d4] == 0x00u8 && code[0x00d5] == 0x00u8,
        code[0x00d6] == 0xc4u8 && code[0x00d7] == 0xc1u8 && code[0x00d8] == 0x75u8 && code[0x00d9] == 0xefu8 && code[0x00da] == 0x88u8 && code[0x00db] == 0x00u8 && code[0x00dc] == 0x02u8 && code[0x00dd] == 0x00u8 && code[0x00de] == 0x00u8,
        code[0x00df] == 0xc4u8 && code[0x00e0] == 0xc1u8 && code[0x00e1] == 0x75u8 && code[0x00e2] == 0xefu8 && code[0x00e3] == 0x88u8 && code[0x00e4] == 0xa0u8 && code[0x00e5] == 0x02u8 && code[0x00e6] == 0x00u8 && code[0x00e7] == 0x00u8,
        code[0x00e8] == 0xc4u8 && code[0x00e9] == 0xc1u8 && code[0x00ea] == 0x7eu8 && code[0x00eb] == 0x6fu8 && code[0x00ec] == 0x50u8 && code[0x00ed] == 0x40u8,
        code[0x00ee] == 0xc4u8 && code[0x00ef] == 0xc1u8 && code[0x00f0] == 0x6du8 && code[0x00f1] == 0xefu8 && code[0x00f2] == 0x90u8 && code[0x00f3] == 0xe0u8 && code[0x00f4] == 0x00u8 && code[0x00f5] == 0x00u8 && code[0x00f6] == 0x00u8,
        code[0x00f7] == 0xc4u8 && code[0x00f8] == 0xc1u8 && code[0x00f9] == 0x6du8 && code[0x00fa] == 0xefu8 && code[0x00fb] == 0x90u8 && code[0x00fc] == 0x80u8 && code[0x00fd] == 0x01u8 && code[0x00fe] == 0x00u8 && code[0x00ff] == 0x00u8,
        code[0x0100] == 0xc4u8 && code[0x0101] == 0xc1u8 && code[0x0102] == 0x6du8 && code[0x0103] == 0xefu8 && code[0x0104] == 0x90u8 && code[0x0105] == 0x20u8 && code[0x0106] == 0x02u8 && code[0x0107] == 0x00u8 && code[0x0108] == 0x00u8,
        code[0x0109] == 0xc4u8 && code[0x010a] == 0xc1u8 && code[0x010b] == 0x6du8 && code[0x010c] == 0xefu8 && code[0x010d] == 0x90u8 && code[0x010e] == 0xc0u8 && code[0x010f] == 0x02u8 && code[0x0110] == 0x00u8 && code[0x0111] == 0x00u8,
        code[0x0112] == 0xc4u8 && code[0x0113] == 0xc1u8 && code[0x0114] == 0x7eu8 && code[0x0115] == 0x6fu8 && code[0x0116] == 0x58u8 && code[0x0117] == 0x60u8,
        code[0x0118] == 0xc4u8 && code[0x0119] == 0xc1u8 && code[0x011a] == 0x65u8 && code[0x011b] == 0xefu8 && code[0x011c] == 0x98u8 && code[0x011d] == 0x00u8 && code[0x011e] == 0x01u8 && code[0x011f] == 0x00u8 && code[0x0120] == 0x00u8,
        code[0x0121] == 0xc4u8 && code[0x0122] == 0xc1u8 && code[0x0123] == 0x65u8 && code[0x0124] == 0xefu8 && code[0x0125] == 0x98u8 && code[0x0126] == 0xa0u8 && code[0x0127] == 0x01u8 && code[0x0128] == 0x00u8 && code[0x0129] == 0x00u8,
        code[0x012a] == 0xc4u8 && code[0x012b] == 0xc1u8 && code[0x012c] == 0x65u8 && code[0x012d] == 0xefu8 && code[0x012e] == 0x98u8 && code[0x012f] == 0x40u8 && code[0x0130] == 0x02u8 && code[0x0131] == 0x00u8 && code[0x0132] == 0x00u8,
        code[0x0133] == 0xc4u8 && code[0x0134] == 0xc1u8 && code[0x0135] == 0x65u8 && code[0x0136] == 0xefu8 && code[0x0137] == 0x98u8 && code[0x0138] == 0xe0u8 && code[0x0139] == 0x02u8 && code[0x013a] == 0x00u8 && code[0x013b] == 0x00u8,
        code[0x013c] == 0xc4u8 && code[0x013d] == 0xc1u8 && code[0x013e] == 0x7eu8 && code[0x013f] == 0x6fu8 && code[0x0140] == 0xa0u8 && code[0x0141] == 0x80u8 && code[0x0142] == 0x00u8 && code[0x0143] == 0x00u8 && code[0x0144] == 0x00u8,
        code[0x0145] == 0xc4u8 && code[0x0146] == 0xc1u8 && code[0x0147] == 0x5du8 && code[0x0148] == 0xefu8 && code[0x0149] == 0xa0u8 && code[0x014a] == 0x20u8 && code[0x014b] == 0x01u8 && code[0x014c] == 0x00u8 && code[0x014d] == 0x00u8,
        code[0x014e] == 0xc4u8 && code[0x014f] == 0xc1u8 && code[0x0150] == 0x5du8 && code[0x0151] == 0xefu8 && code[0x0152] == 0xa0u8 && code[0x0153] == 0xc0u8 && code[0x0154] == 0x01u8 && code[0x0155] == 0x00u8 && code[0x0156] == 0x00u8,
        code[0x0157] == 0xc4u8 && code[0x0158] == 0xc1u8 && code[0x0159] == 0x5du8 && code[0x015a] == 0xefu8 && code[0x015b] == 0xa0u8 && code[0x015c] == 0x60u8 && code[0x015d] == 0x02u8 && code[0x015e] == 0x00u8 && code[0x015f] == 0x00u8,
        code[0x0160] == 0xc4u8 && code[0x0161] == 0xc1u8 && code[0x0162] == 0x5du8 && code[0x0163] == 0xefu8 && code[0x0164] == 0xa0u8 && code[0x0165] == 0x00u8 && code[0x0166] == 0x03u8 && code[0x0167] == 0x00u8 && code[0x0168] == 0x00u8,
        code[0x0169] == 0xc5u8 && code[0x016a] == 0x8du8 && code[0x016b] == 0x73u8 && code[0x016c] == 0xf1u8 && code[0x016d] == 0x01u8,
        code[0x016e] == 0xc5u8 && code[0x016f] == 0x85u8 && code[0x0170] == 0x73u8 && code[0x0171] == 0xd1u8 && code[0x0172] == 0x3fu8,
        code[0x0173] == 0xc4u8 && code[0x0174] == 0x41u8 && code[0x0175] == 0x0du8 && code[0x0176] == 0xebu8 && code[0x0177] == 0xf7u8,
        code[0x0178] == 0xc5u8 && code[0x0179] == 0x8du8 && code[0x017a] == 0xefu8 && code[0x017b] == 0xecu8,
        code[0x017c] == 0xc5u8 && code[0x017d] == 0x8du8 && code[0x017e] == 0x73u8 && code[0x017f] == 0xf2u8 && code[0x0180] == 0x01u8,
        code[0x0181] == 0xc5u8 && code[0x0182] == 0x85u8 && code[0x0183] == 0x73u8 && code[0x0184] == 0xd2u8 && code[0x0185] == 0x3fu8,
        code[0x0186] == 0xc4u8 && code[0x0187] == 0x41u8 && code[0x0188] == 0x0du8 && code[0x0189] == 0xebu8 && code[0x018a] == 0xf7u8,
        code[0x018b] == 0xc5u8 && code[0x018c] == 0x8du8 && code[0x018d] == 0xefu8 && code[0x018e] == 0xf0u8,
        code[0x018f] == 0xc5u8 && code[0x0190] == 0x8du8 && code[0x0191] == 0x73u8 && code[0x0192] == 0xf3u8 && code[0x0193] == 0x01u8,
        code[0x0194] == 0xc5u8 && code[0x0195] == 0x85u8 && code[0x0196] == 0x73u8 && code[0x0197] == 0xd3u8 && code[0x0198] == 0x3fu8,
        code[0x0199] == 0xc4u8 && code[0x019a] == 0x41u8 && code[0x019b] == 0x0du8 && code[0x019c] == 0xebu8 && code[0x019d] == 0xf7u8,
        code[0x019e] == 0xc5u8 && code[0x019f] == 0x8du8 && code[0x01a0] == 0xefu8 && code[0x01a1] == 0xf9u8,
        code[0x01a2] == 0xc5u8 && code[0x01a3] == 0x8du8 && code[0x01a4] == 0x73u8 && code[0x01a5] == 0xf4u8 && code[0x01a6] == 0x01u8,
        code[0x01a7] == 0xc5u8 && code[0x01a8] == 0x85u8 && code[0x01a9] == 0x73u8 && code[0x01aa] == 0xd4u8 && code[0x01ab] == 0x3fu8,
        code[0x01ac] == 0xc4u8 && code[0x01ad] == 0x41u8 && code[0x01ae] == 0x0du8 && code[0x01af] == 0xebu8 && code[0x01b0] == 0xf7u8,
        code[0x01b1] == 0xc5u8 && code[0x01b2] == 0x0du8 && code[0x01b3] == 0xefu8 && code[0x01b4] == 0xc2u8,
        code[0x01b5] == 0xc5u8 && code[0x01b6] == 0x8du8 && code[0x01b7] == 0x73u8 && code[0x01b8] == 0xf0u8 && code[0x01b9] == 0x01u8,
        code[0x01ba] == 0xc5u8 && code[0x01bb] == 0x85u8 && code[0x01bc] == 0x73u8 && code[0x01bd] == 0xd0u8 && code[0x01be] == 0x3fu8,
        code[0x01bf] == 0xc4u8 && code[0x01c0] == 0x41u8 && code[0x01c1] == 0x0du8 && code[0x01c2] == 0xebu8 && code[0x01c3] == 0xf7u8,
        code[0x01c4] == 0xc5u8 && code[0x01c5] == 0x0du8 && code[0x01c6] == 0xefu8 && code[0x01c7] == 0xcbu8,
{
    assert(code.len() == 3417 && code.subrange(0x0095, 0x01c8) =~= seq![
        0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x00u8, 0xc4u8, 0xc1u8, 0x7du8, 0xefu8, 0x80u8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8,
        0x7du8, 0xefu8, 0x80u8, 0x40u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7du8, 0xefu8, 0x80u8, 0xe0u8, 0x01u8, 0x00u8, 0x00u8,
        0xc4u8, 0xc1u8, 0x7du8, 0xefu8, 0x80u8, 0x80u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x48u8, 0x20u8, 0xc4u8,
        0xc1u8, 0x75u8, 0xefu8, 0x88u8, 0xc0u8, 0x00u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x75u8, 0xefu8, 0x88u8, 0x60u8, 0x01u8, 0x00u8,
        0x00u8, 0xc4u8, 0xc1u8, 0x75u8, 0xefu8, 0x88u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x75u8, 0xefu8, 0x88u8, 0xa0u8,
        0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x50u8, 0x40u8, 0xc4u8, 0xc1u8, 0x6du8, 0xefu8, 0x90u8, 0xe0u8, 0x00u8,
        0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x6du8, 0xefu8, 0x90u8, 0x80u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x6du8, 0xefu8, 0x90u8,
        0x20u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x6du8, 0xefu8, 0x90u8, 0xc0u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7eu8,
        0x6fu8, 0x58u8, 0x60u8, 0xc4u8, 0xc1u8, 0x65u8, 0xefu8, 0x98u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x65u8, 0xefu8,
        0x98u8, 0xa0u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x65u8, 0xefu8, 0x98u8, 0x40u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8,
        0x65u8, 0xefu8, 0x98u8, 0xe0u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0xa0u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
        0xc4u8, 0xc1u8, 0x5du8, 0xefu8, 0xa0u8, 0x20u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x5du8, 0xefu8, 0xa0u8, 0xc0u8, 0x01u8,
        0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x5du8, 0xefu8, 0xa0u8, 0x60u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x5du8, 0xefu8, 0xa0u8,
        0x00u8, 0x03u8, 0x00u8, 0x00u8, 0xc5u8, 0x8du8, 0x73u8, 0xf1u8, 0x01u8, 0xc5u8, 0x85u8, 0x73u8, 0xd1u8, 0x3fu8, 0xc4u8, 0x41u8,
        0x0du8, 0xebu8, 0xf7u8, 0xc5u8, 0x8du8, 0xefu8, 0xecu8, 0xc5u8, 0x8du8, 0x73u8, 0xf2u8, 0x01u8, 0xc5u8, 0x85u8, 0x73u8, 0xd2u8,
        0x3fu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc5u8, 0x8du8, 0xefu8, 0xf0u8, 0xc5u8, 0x8du8, 0x73u8, 0xf3u8, 0x01u8, 0xc5u8,
        0x85u8, 0x73u8, 0xd3u8, 0x3fu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc5u8, 0x8du8, 0xefu8, 0xf9u8, 0xc5u8, 0x8du8, 0x73u8,
        0xf4u8, 0x01u8, 0xc5u8, 0x85u8, 0x73u8, 0xd4u8, 0x3fu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc5u8, 0x0du8, 0xefu8, 0xc2u8,
        0xc5u8, 0x8du8, 0x73u8, 0xf0u8, 0x01u8, 0xc5u8, 0x85u8, 0x73u8, 0xd0u8, 0x3fu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc5u8,
        0x0du8, 0xefu8, 0xcbu8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak θ step (`45` instructions, computing `D[0..4]` in `ymm5..ymm9`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_theta_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0095u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0169u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, x as u8), l) == spec_theta_c(in_state[l], x),
{
    lemma_keccak_even_theta_code(code);
    assert(0xc1u8 == (((if false { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0095, s0.rip, false, 0u8, REG_R8, 0i64, 0u8);
    lemma_eval_addr_r8_disp(s0, 0i64, s0.rip.wrapping_add(5u64));
    lemma_mem_bytes_readable_sub(s0, r8_ptr, 1600, ((r8_ptr as int) + 0) as u64, 32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 0) as int], s0, 5usize, true, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 0i64, rip_rel: false }, ((r8_ptr as int) + 0) as u64);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    assert(spec_sext_u32_to_i64(160u32) == 160i64) by (bit_vector);
    assert(0xa0u8 == ((160u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x7du8 == (((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x009a, s1.rip, 0u8, 0u8, REG_R8, 160u32);
    lemma_eval_addr_r8_disp(s1, 160i64, s1.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s1, r8_ptr, 1600, ((r8_ptr as int) + 160) as u64, 32);
    let s2 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 1) as int], s1, 9usize, SimdAluOp::Vpxor, 0u8, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 160i64, rip_rel: false }, ((r8_ptr as int) + 160) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(spec_sext_u32_to_i64(320u32) == 320i64) by (bit_vector);
    assert(0x40u8 == ((320u32) & 0xffu32) as u8 && 0x01u8 == (((320u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((320u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((320u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00a3, s2.rip, 0u8, 0u8, REG_R8, 320u32);
    lemma_eval_addr_r8_disp(s2, 320i64, s2.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s2, r8_ptr, 1600, ((r8_ptr as int) + 320) as u64, 32);
    let s3 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 2) as int], s2, 9usize, SimdAluOp::Vpxor, 0u8, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 320i64, rip_rel: false }, ((r8_ptr as int) + 320) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert(spec_sext_u32_to_i64(480u32) == 480i64) by (bit_vector);
    assert(0xe0u8 == ((480u32) & 0xffu32) as u8 && 0x01u8 == (((480u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((480u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((480u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00ac, s3.rip, 0u8, 0u8, REG_R8, 480u32);
    lemma_eval_addr_r8_disp(s3, 480i64, s3.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s3, r8_ptr, 1600, ((r8_ptr as int) + 480) as u64, 32);
    let s4 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 3) as int], s3, 9usize, SimdAluOp::Vpxor, 0u8, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 480i64, rip_rel: false }, ((r8_ptr as int) + 480) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    assert(spec_sext_u32_to_i64(640u32) == 640i64) by (bit_vector);
    assert(0x80u8 == ((640u32) & 0xffu32) as u8 && 0x02u8 == (((640u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((640u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((640u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00b5, s4.rip, 0u8, 0u8, REG_R8, 640u32);
    lemma_eval_addr_r8_disp(s4, 640i64, s4.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s4, r8_ptr, 1600, ((r8_ptr as int) + 640) as u64, 32);
    let s5 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 4) as int], s4, 9usize, SimdAluOp::Vpxor, 0u8, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 640i64, rip_rel: false }, ((r8_ptr as int) + 640) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x00be, s5.rip, false, 1u8, REG_R8, 32i64, 1u8);
    lemma_eval_addr_r8_disp(s5, 32i64, s5.rip.wrapping_add(6u64));
    lemma_mem_bytes_readable_sub(s5, r8_ptr, 1600, ((r8_ptr as int) + 32) as u64, 32);
    let s6 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 5) as int], s5, 6usize, true, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 32i64, rip_rel: false }, ((r8_ptr as int) + 32) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(spec_sext_u32_to_i64(192u32) == 192i64) by (bit_vector);
    assert(0xc0u8 == ((192u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x75u8 == (((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00c4, s6.rip, 1u8, 1u8, REG_R8, 192u32);
    lemma_eval_addr_r8_disp(s6, 192i64, s6.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s6, r8_ptr, 1600, ((r8_ptr as int) + 192) as u64, 32);
    let s7 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 6) as int], s6, 9usize, SimdAluOp::Vpxor, 1u8, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 192i64, rip_rel: false }, ((r8_ptr as int) + 192) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    assert(spec_sext_u32_to_i64(352u32) == 352i64) by (bit_vector);
    assert(0x60u8 == ((352u32) & 0xffu32) as u8 && 0x01u8 == (((352u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((352u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((352u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00cd, s7.rip, 1u8, 1u8, REG_R8, 352u32);
    lemma_eval_addr_r8_disp(s7, 352i64, s7.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s7, r8_ptr, 1600, ((r8_ptr as int) + 352) as u64, 32);
    let s8 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 7) as int], s7, 9usize, SimdAluOp::Vpxor, 1u8, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 352i64, rip_rel: false }, ((r8_ptr as int) + 352) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    assert(spec_sext_u32_to_i64(512u32) == 512i64) by (bit_vector);
    assert(0x00u8 == ((512u32) & 0xffu32) as u8 && 0x02u8 == (((512u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((512u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((512u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00d6, s8.rip, 1u8, 1u8, REG_R8, 512u32);
    lemma_eval_addr_r8_disp(s8, 512i64, s8.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s8, r8_ptr, 1600, ((r8_ptr as int) + 512) as u64, 32);
    let s9 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 8) as int], s8, 9usize, SimdAluOp::Vpxor, 1u8, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 512i64, rip_rel: false }, ((r8_ptr as int) + 512) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    assert(spec_sext_u32_to_i64(672u32) == 672i64) by (bit_vector);
    assert(0xa0u8 == ((672u32) & 0xffu32) as u8 && 0x02u8 == (((672u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((672u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((672u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00df, s9.rip, 1u8, 1u8, REG_R8, 672u32);
    lemma_eval_addr_r8_disp(s9, 672i64, s9.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s9, r8_ptr, 1600, ((r8_ptr as int) + 672) as u64, 32);
    let s10 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 9) as int], s9, 9usize, SimdAluOp::Vpxor, 1u8, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 672i64, rip_rel: false }, ((r8_ptr as int) + 672) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x00e8, s10.rip, false, 2u8, REG_R8, 64i64, 1u8);
    lemma_eval_addr_r8_disp(s10, 64i64, s10.rip.wrapping_add(6u64));
    lemma_mem_bytes_readable_sub(s10, r8_ptr, 1600, ((r8_ptr as int) + 64) as u64, 32);
    let s11 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 10) as int], s10, 6usize, true, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 64i64, rip_rel: false }, ((r8_ptr as int) + 64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    assert(spec_sext_u32_to_i64(224u32) == 224i64) by (bit_vector);
    assert(0xe0u8 == ((224u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x6du8 == (((2u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00ee, s11.rip, 2u8, 2u8, REG_R8, 224u32);
    lemma_eval_addr_r8_disp(s11, 224i64, s11.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s11, r8_ptr, 1600, ((r8_ptr as int) + 224) as u64, 32);
    let s12 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 11) as int], s11, 9usize, SimdAluOp::Vpxor, 2u8, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 224i64, rip_rel: false }, ((r8_ptr as int) + 224) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);
    assert(spec_sext_u32_to_i64(384u32) == 384i64) by (bit_vector);
    assert(0x80u8 == ((384u32) & 0xffu32) as u8 && 0x01u8 == (((384u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((384u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((384u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x00f7, s12.rip, 2u8, 2u8, REG_R8, 384u32);
    lemma_eval_addr_r8_disp(s12, 384i64, s12.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s12, r8_ptr, 1600, ((r8_ptr as int) + 384) as u64, 32);
    let s13 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 12) as int], s12, 9usize, SimdAluOp::Vpxor, 2u8, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 384i64, rip_rel: false }, ((r8_ptr as int) + 384) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s12, s13, 12);
    assert(spec_sext_u32_to_i64(544u32) == 544i64) by (bit_vector);
    assert(0x20u8 == ((544u32) & 0xffu32) as u8 && 0x02u8 == (((544u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((544u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((544u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0100, s13.rip, 2u8, 2u8, REG_R8, 544u32);
    lemma_eval_addr_r8_disp(s13, 544i64, s13.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s13, r8_ptr, 1600, ((r8_ptr as int) + 544) as u64, 32);
    let s14 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 13) as int], s13, 9usize, SimdAluOp::Vpxor, 2u8, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 544i64, rip_rel: false }, ((r8_ptr as int) + 544) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s13, s14, 13);
    assert(spec_sext_u32_to_i64(704u32) == 704i64) by (bit_vector);
    assert(0xc0u8 == ((704u32) & 0xffu32) as u8 && 0x02u8 == (((704u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((704u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((704u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0109, s14.rip, 2u8, 2u8, REG_R8, 704u32);
    lemma_eval_addr_r8_disp(s14, 704i64, s14.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s14, r8_ptr, 1600, ((r8_ptr as int) + 704) as u64, 32);
    let s15 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 14) as int], s14, 9usize, SimdAluOp::Vpxor, 2u8, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 704i64, rip_rel: false }, ((r8_ptr as int) + 704) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s14, s15, 14);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0112, s15.rip, false, 3u8, REG_R8, 96i64, 1u8);
    lemma_eval_addr_r8_disp(s15, 96i64, s15.rip.wrapping_add(6u64));
    lemma_mem_bytes_readable_sub(s15, r8_ptr, 1600, ((r8_ptr as int) + 96) as u64, 32);
    let s16 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 15) as int], s15, 6usize, true, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 96i64, rip_rel: false }, ((r8_ptr as int) + 96) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s15, s16, 15);
    assert(spec_sext_u32_to_i64(256u32) == 256i64) by (bit_vector);
    assert(0x00u8 == ((256u32) & 0xffu32) as u8 && 0x01u8 == (((256u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((256u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((256u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x65u8 == (((3u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0118, s16.rip, 3u8, 3u8, REG_R8, 256u32);
    lemma_eval_addr_r8_disp(s16, 256i64, s16.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s16, r8_ptr, 1600, ((r8_ptr as int) + 256) as u64, 32);
    let s17 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 16) as int], s16, 9usize, SimdAluOp::Vpxor, 3u8, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 256i64, rip_rel: false }, ((r8_ptr as int) + 256) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s16, s17, 16);
    assert(spec_sext_u32_to_i64(416u32) == 416i64) by (bit_vector);
    assert(0xa0u8 == ((416u32) & 0xffu32) as u8 && 0x01u8 == (((416u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((416u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((416u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0121, s17.rip, 3u8, 3u8, REG_R8, 416u32);
    lemma_eval_addr_r8_disp(s17, 416i64, s17.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s17, r8_ptr, 1600, ((r8_ptr as int) + 416) as u64, 32);
    let s18 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 17) as int], s17, 9usize, SimdAluOp::Vpxor, 3u8, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 416i64, rip_rel: false }, ((r8_ptr as int) + 416) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s17, s18, 17);
    assert(spec_sext_u32_to_i64(576u32) == 576i64) by (bit_vector);
    assert(0x40u8 == ((576u32) & 0xffu32) as u8 && 0x02u8 == (((576u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((576u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((576u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x012a, s18.rip, 3u8, 3u8, REG_R8, 576u32);
    lemma_eval_addr_r8_disp(s18, 576i64, s18.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s18, r8_ptr, 1600, ((r8_ptr as int) + 576) as u64, 32);
    let s19 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 18) as int], s18, 9usize, SimdAluOp::Vpxor, 3u8, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 576i64, rip_rel: false }, ((r8_ptr as int) + 576) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s18, s19, 18);
    assert(spec_sext_u32_to_i64(736u32) == 736i64) by (bit_vector);
    assert(0xe0u8 == ((736u32) & 0xffu32) as u8 && 0x02u8 == (((736u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((736u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((736u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0133, s19.rip, 3u8, 3u8, REG_R8, 736u32);
    lemma_eval_addr_r8_disp(s19, 736i64, s19.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s19, r8_ptr, 1600, ((r8_ptr as int) + 736) as u64, 32);
    let s20 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 19) as int], s19, 9usize, SimdAluOp::Vpxor, 3u8, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 736i64, rip_rel: false }, ((r8_ptr as int) + 736) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s19, s20, 19);
    assert(spec_sext_u32_to_i64(128u32) == 128i64) by (bit_vector);
    assert(0x80u8 == ((128u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x013c, s20.rip, false, 4u8, REG_R8, 128i64, 2u8);
    lemma_eval_addr_r8_disp(s20, 128i64, s20.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s20, r8_ptr, 1600, ((r8_ptr as int) + 128) as u64, 32);
    let s21 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 20) as int], s20, 9usize, true, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 128i64, rip_rel: false }, ((r8_ptr as int) + 128) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s20, s21, 20);
    assert(spec_sext_u32_to_i64(288u32) == 288i64) by (bit_vector);
    assert(0x20u8 == ((288u32) & 0xffu32) as u8 && 0x01u8 == (((288u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((288u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((288u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x5du8 == (((4u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0145, s21.rip, 4u8, 4u8, REG_R8, 288u32);
    lemma_eval_addr_r8_disp(s21, 288i64, s21.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s21, r8_ptr, 1600, ((r8_ptr as int) + 288) as u64, 32);
    let s22 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 21) as int], s21, 9usize, SimdAluOp::Vpxor, 4u8, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 288i64, rip_rel: false }, ((r8_ptr as int) + 288) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s21, s22, 21);
    assert(spec_sext_u32_to_i64(448u32) == 448i64) by (bit_vector);
    assert(0xc0u8 == ((448u32) & 0xffu32) as u8 && 0x01u8 == (((448u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((448u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((448u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x014e, s22.rip, 4u8, 4u8, REG_R8, 448u32);
    lemma_eval_addr_r8_disp(s22, 448i64, s22.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s22, r8_ptr, 1600, ((r8_ptr as int) + 448) as u64, 32);
    let s23 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 22) as int], s22, 9usize, SimdAluOp::Vpxor, 4u8, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 448i64, rip_rel: false }, ((r8_ptr as int) + 448) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s22, s23, 22);
    assert(spec_sext_u32_to_i64(608u32) == 608i64) by (bit_vector);
    assert(0x60u8 == ((608u32) & 0xffu32) as u8 && 0x02u8 == (((608u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((608u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((608u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0157, s23.rip, 4u8, 4u8, REG_R8, 608u32);
    lemma_eval_addr_r8_disp(s23, 608i64, s23.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s23, r8_ptr, 1600, ((r8_ptr as int) + 608) as u64, 32);
    let s24 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 23) as int], s23, 9usize, SimdAluOp::Vpxor, 4u8, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 608i64, rip_rel: false }, ((r8_ptr as int) + 608) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s23, s24, 23);
    assert(spec_sext_u32_to_i64(768u32) == 768i64) by (bit_vector);
    assert(0x00u8 == ((768u32) & 0xffu32) as u8 && 0x03u8 == (((768u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((768u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((768u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0160, s24.rip, 4u8, 4u8, REG_R8, 768u32);
    lemma_eval_addr_r8_disp(s24, 768i64, s24.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s24, r8_ptr, 1600, ((r8_ptr as int) + 768) as u64, 32);
    let s25 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 24) as int], s24, 9usize, SimdAluOp::Vpxor, 4u8, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 768i64, rip_rel: false }, ((r8_ptr as int) + 768) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s24, s25, 24);
    assert forall|l: int| 0 <= l < 4 implies (
        spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 0u8), l) == spec_theta_c(in_state[l], 0)
        && spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 1u8), l) == spec_theta_c(in_state[l], 1)
        && spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 2u8), l) == spec_theta_c(in_state[l], 2)
        && spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 3u8), l) == spec_theta_c(in_state[l], 3)
        && spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 4u8), l) == spec_theta_c(in_state[l], 4)
    ) by {
        lemma_ymm_u64_load_lane(s1.mem, ((r8_ptr as int) + 0) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + l * 8) as u64) == in_state[l][0]) by { assert(((r8_ptr as int) + 0 + l * 8) as u64 == ((r8_ptr as int) + 0 + 0 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s1.ymm, 0u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 160 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 160) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 160 + l * 8) as u64) == in_state[l][5]) by { assert(((r8_ptr as int) + 160 + l * 8) as u64 == ((r8_ptr as int) + 0 + 5 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s2.ymm, 0u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 320 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 320) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 320 + l * 8) as u64) == in_state[l][10]) by { assert(((r8_ptr as int) + 320 + l * 8) as u64 == ((r8_ptr as int) + 0 + 10 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s3.ymm, 0u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 480 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 480) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 480 + l * 8) as u64) == in_state[l][15]) by { assert(((r8_ptr as int) + 480 + l * 8) as u64 == ((r8_ptr as int) + 0 + 15 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s4.ymm, 0u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 640 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 640) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 640 + l * 8) as u64) == in_state[l][20]) by { assert(((r8_ptr as int) + 640 + l * 8) as u64 == ((r8_ptr as int) + 0 + 20 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 0u8), l) == spec_theta_c(in_state[l], 0));
        lemma_ymm_u64_load_lane(s6.mem, ((r8_ptr as int) + 32) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 32 + l * 8) as u64) == in_state[l][1]) by { assert(((r8_ptr as int) + 32 + l * 8) as u64 == ((r8_ptr as int) + 0 + 1 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s6.ymm, 1u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 192 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 192) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 192 + l * 8) as u64) == in_state[l][6]) by { assert(((r8_ptr as int) + 192 + l * 8) as u64 == ((r8_ptr as int) + 0 + 6 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s7.ymm, 1u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 352 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 352) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 352 + l * 8) as u64) == in_state[l][11]) by { assert(((r8_ptr as int) + 352 + l * 8) as u64 == ((r8_ptr as int) + 0 + 11 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s8.ymm, 1u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 512 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 512) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 512 + l * 8) as u64) == in_state[l][16]) by { assert(((r8_ptr as int) + 512 + l * 8) as u64 == ((r8_ptr as int) + 0 + 16 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s9.ymm, 1u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 672 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 672) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 672 + l * 8) as u64) == in_state[l][21]) by { assert(((r8_ptr as int) + 672 + l * 8) as u64 == ((r8_ptr as int) + 0 + 21 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 1u8), l) == spec_theta_c(in_state[l], 1));
        lemma_ymm_u64_load_lane(s11.mem, ((r8_ptr as int) + 64) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 64 + l * 8) as u64) == in_state[l][2]) by { assert(((r8_ptr as int) + 64 + l * 8) as u64 == ((r8_ptr as int) + 0 + 2 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s11.ymm, 2u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 224 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 224) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 224 + l * 8) as u64) == in_state[l][7]) by { assert(((r8_ptr as int) + 224 + l * 8) as u64 == ((r8_ptr as int) + 0 + 7 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s12.ymm, 2u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 384 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 384) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 384 + l * 8) as u64) == in_state[l][12]) by { assert(((r8_ptr as int) + 384 + l * 8) as u64 == ((r8_ptr as int) + 0 + 12 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s13.ymm, 2u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 544 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 544) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 544 + l * 8) as u64) == in_state[l][17]) by { assert(((r8_ptr as int) + 544 + l * 8) as u64 == ((r8_ptr as int) + 0 + 17 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s14.ymm, 2u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 704 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 704) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 704 + l * 8) as u64) == in_state[l][22]) by { assert(((r8_ptr as int) + 704 + l * 8) as u64 == ((r8_ptr as int) + 0 + 22 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 2u8), l) == spec_theta_c(in_state[l], 2));
        lemma_ymm_u64_load_lane(s16.mem, ((r8_ptr as int) + 96) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 96 + l * 8) as u64) == in_state[l][3]) by { assert(((r8_ptr as int) + 96 + l * 8) as u64 == ((r8_ptr as int) + 0 + 3 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s16.ymm, 3u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 256 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 256) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 256 + l * 8) as u64) == in_state[l][8]) by { assert(((r8_ptr as int) + 256 + l * 8) as u64 == ((r8_ptr as int) + 0 + 8 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s17.ymm, 3u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 416 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 416) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 416 + l * 8) as u64) == in_state[l][13]) by { assert(((r8_ptr as int) + 416 + l * 8) as u64 == ((r8_ptr as int) + 0 + 13 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s18.ymm, 3u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 576 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 576) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 576 + l * 8) as u64) == in_state[l][18]) by { assert(((r8_ptr as int) + 576 + l * 8) as u64 == ((r8_ptr as int) + 0 + 18 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s19.ymm, 3u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 736 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 736) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 736 + l * 8) as u64) == in_state[l][23]) by { assert(((r8_ptr as int) + 736 + l * 8) as u64 == ((r8_ptr as int) + 0 + 23 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 3u8), l) == spec_theta_c(in_state[l], 3));
        lemma_ymm_u64_load_lane(s21.mem, ((r8_ptr as int) + 128) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 128 + l * 8) as u64) == in_state[l][4]) by { assert(((r8_ptr as int) + 128 + l * 8) as u64 == ((r8_ptr as int) + 0 + 4 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s21.ymm, 4u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 288 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 288) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 288 + l * 8) as u64) == in_state[l][9]) by { assert(((r8_ptr as int) + 288 + l * 8) as u64 == ((r8_ptr as int) + 0 + 9 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s22.ymm, 4u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 448 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 448) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 448 + l * 8) as u64) == in_state[l][14]) by { assert(((r8_ptr as int) + 448 + l * 8) as u64 == ((r8_ptr as int) + 0 + 14 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s23.ymm, 4u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 608 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 608) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 608 + l * 8) as u64) == in_state[l][19]) by { assert(((r8_ptr as int) + 608 + l * 8) as u64 == ((r8_ptr as int) + 0 + 19 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s24.ymm, 4u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 768 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 768) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 768 + l * 8) as u64) == in_state[l][24]) by { assert(((r8_ptr as int) + 768 + l * 8) as u64 == ((r8_ptr as int) + 0 + 24 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 4u8), l) == spec_theta_c(in_state[l], 4));
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_theta_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 20 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0169u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, x as u8), l) == spec_theta_c(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 20) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x01c8u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
{
    lemma_keccak_even_theta_code(code);
    assert(0xc1u8 == (((if false { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x7du8 == (((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x75u8 == (((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x6du8 == (((2u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x65u8 == (((3u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x5du8 == (((4u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x8du8 == (0x80u8 | ((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, 0x0169, s0.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 1u8, 1u8);
    let s1 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 0) as int], s0, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 1u8, 1u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    assert(0x85u8 == (0x80u8 | ((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, 0x016e, s1.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 1u8, 63u8);
    let s2 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 1u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_bin_rr(code, 0x0173, s2.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert(0x8du8 == (((if false { 0u8 } else { 0x80u8 }) | ((14u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x0178, s3.rip, true, 0xefu8, SimdAluOp::Vpxor, 5u8, 14u8, 4u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, true, 5u8, 14u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex2_shift_imm(code, 0x017c, s4.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 2u8, 1u8);
    let s5 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 4) as int], s4, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 2u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_decode_vex2_shift_imm(code, 0x0181, s5.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 2u8, 63u8);
    let s6 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 5) as int], s5, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 2u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    lemma_decode_vex3_bin_rr(code, 0x0186, s6.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    lemma_decode_vex2_bin_rr(code, 0x018b, s7.rip, true, 0xefu8, SimdAluOp::Vpxor, 6u8, 14u8, 0u8);
    let s8 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7) as int], s7, 4usize, SimdAluOp::Vpxor, true, 6u8, 14u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    lemma_decode_vex2_shift_imm(code, 0x018f, s8.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 3u8, 1u8);
    let s9 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 8) as int], s8, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 3u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_decode_vex2_shift_imm(code, 0x0194, s9.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 3u8, 63u8);
    let s10 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 9) as int], s9, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 3u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_decode_vex3_bin_rr(code, 0x0199, s10.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s11 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 10) as int], s10, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    lemma_decode_vex2_bin_rr(code, 0x019e, s11.rip, true, 0xefu8, SimdAluOp::Vpxor, 7u8, 14u8, 1u8);
    let s12 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 11) as int], s11, 4usize, SimdAluOp::Vpxor, true, 7u8, 14u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);
    lemma_decode_vex2_shift_imm(code, 0x01a2, s12.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 4u8, 1u8);
    let s13 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 12) as int], s12, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 4u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s12, s13, 12);
    lemma_decode_vex2_shift_imm(code, 0x01a7, s13.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 4u8, 63u8);
    let s14 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 13) as int], s13, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 4u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s13, s14, 13);
    lemma_decode_vex3_bin_rr(code, 0x01ac, s14.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s15 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 14) as int], s14, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s14, s15, 14);
    assert(0x0du8 == (((if true { 0u8 } else { 0x80u8 }) | ((14u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x01b1, s15.rip, true, 0xefu8, SimdAluOp::Vpxor, 8u8, 14u8, 2u8);
    let s16 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 15) as int], s15, 4usize, SimdAluOp::Vpxor, true, 8u8, 14u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s15, s16, 15);
    lemma_decode_vex2_shift_imm(code, 0x01b5, s16.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 0u8, 1u8);
    let s17 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 16) as int], s16, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s16, s17, 16);
    lemma_decode_vex2_shift_imm(code, 0x01ba, s17.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 0u8, 63u8);
    let s18 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 17) as int], s17, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 0u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s17, s18, 17);
    lemma_decode_vex3_bin_rr(code, 0x01bf, s18.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s19 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 18) as int], s18, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s18, s19, 18);
    lemma_decode_vex2_bin_rr(code, 0x01c4, s19.rip, true, 0xefu8, SimdAluOp::Vpxor, 9u8, 14u8, 3u8);
    let s20 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 19) as int], s19, 4usize, SimdAluOp::Vpxor, true, 9u8, 14u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s19, s20, 19);
    assert forall|l: int| 0 <= l < 4 implies (
        spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 5u8), l) == spec_theta_d(in_state[l], 0)
        && spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 6u8), l) == spec_theta_d(in_state[l], 1)
        && spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 7u8), l) == spec_theta_d(in_state[l], 2)
        && spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 8u8), l) == spec_theta_d(in_state[l], 3)
        && spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 9u8), l) == spec_theta_d(in_state[l], 4)
    ) by {
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 0u8), l) == spec_theta_c(in_state[l], 0)) by { assert((0int) as u8 == 0u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 1u8), l) == spec_theta_c(in_state[l], 1)) by { assert((1int) as u8 == 1u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 2u8), l) == spec_theta_c(in_state[l], 2)) by { assert((2int) as u8 == 2u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 3u8), l) == spec_theta_c(in_state[l], 3)) by { assert((3int) as u8 == 3u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 4u8), l) == spec_theta_c(in_state[l], 4)) by { assert((4int) as u8 == 4u8); };
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 1u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 1u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s1.ymm, 14u8), spec_read_ymm_concrete(s2.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s3.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 4u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 1), spec_theta_c(in_state[l], 4), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s4.ymm, 5u8), l) == spec_theta_d(in_state[l], 0));
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 2u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 2u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s5.ymm, 14u8), spec_read_ymm_concrete(s6.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s7.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 0u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 2), spec_theta_c(in_state[l], 0), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s8.ymm, 6u8), l) == spec_theta_d(in_state[l], 1));
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 3u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 3u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s9.ymm, 14u8), spec_read_ymm_concrete(s10.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s11.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 1u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 3), spec_theta_c(in_state[l], 1), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 7u8), l) == spec_theta_d(in_state[l], 2));
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 4u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 4u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s13.ymm, 14u8), spec_read_ymm_concrete(s14.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s15.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 2u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 4), spec_theta_c(in_state[l], 2), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s16.ymm, 8u8), l) == spec_theta_d(in_state[l], 3));
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 0u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 0u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s17.ymm, 14u8), spec_read_ymm_concrete(s18.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s19.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 3u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 0), spec_theta_c(in_state[l], 3), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 9u8), l) == spec_theta_d(in_state[l], 4));
    }
    s20
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_even_theta(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 45 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0095u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 45) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x01c8u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
{
    let s25 = lemma_keccak_even_theta_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s45 = lemma_keccak_even_theta_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s45, 25, 20);
    s45
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row0_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x01c8] == 0xc4u8 && code[0x01c9] == 0x41u8 && code[0x01ca] == 0x7eu8 && code[0x01cb] == 0x6fu8 && code[0x01cc] == 0x10u8,
        code[0x01cd] == 0xc5u8 && code[0x01ce] == 0x2du8 && code[0x01cf] == 0xefu8 && code[0x01d0] == 0xd5u8,
        code[0x01d1] == 0xc4u8 && code[0x01d2] == 0x41u8 && code[0x01d3] == 0x7eu8 && code[0x01d4] == 0x6fu8 && code[0x01d5] == 0xb8u8 && code[0x01d6] == 0xc0u8 && code[0x01d7] == 0x00u8 && code[0x01d8] == 0x00u8 && code[0x01d9] == 0x00u8,
        code[0x01da] == 0xc5u8 && code[0x01db] == 0x05u8 && code[0x01dc] == 0xefu8 && code[0x01dd] == 0xfeu8,
        code[0x01de] == 0xc4u8 && code[0x01df] == 0xc1u8 && code[0x01e0] == 0x25u8 && code[0x01e1] == 0x73u8 && code[0x01e2] == 0xf7u8 && code[0x01e3] == 0x2cu8,
        code[0x01e4] == 0xc4u8 && code[0x01e5] == 0xc1u8 && code[0x01e6] == 0x05u8 && code[0x01e7] == 0x73u8 && code[0x01e8] == 0xd7u8 && code[0x01e9] == 0x14u8,
        code[0x01ea] == 0xc4u8 && code[0x01eb] == 0x41u8 && code[0x01ec] == 0x25u8 && code[0x01ed] == 0xebu8 && code[0x01ee] == 0xdfu8,
        code[0x01ef] == 0xc4u8 && code[0x01f0] == 0x41u8 && code[0x01f1] == 0x7eu8 && code[0x01f2] == 0x6fu8 && code[0x01f3] == 0xb8u8 && code[0x01f4] == 0x80u8 && code[0x01f5] == 0x01u8 && code[0x01f6] == 0x00u8 && code[0x01f7] == 0x00u8,
        code[0x01f8] == 0xc5u8 && code[0x01f9] == 0x05u8 && code[0x01fa] == 0xefu8 && code[0x01fb] == 0xffu8,
        code[0x01fc] == 0xc4u8 && code[0x01fd] == 0xc1u8 && code[0x01fe] == 0x1du8 && code[0x01ff] == 0x73u8 && code[0x0200] == 0xf7u8 && code[0x0201] == 0x2bu8,
        code[0x0202] == 0xc4u8 && code[0x0203] == 0xc1u8 && code[0x0204] == 0x05u8 && code[0x0205] == 0x73u8 && code[0x0206] == 0xd7u8 && code[0x0207] == 0x15u8,
        code[0x0208] == 0xc4u8 && code[0x0209] == 0x41u8 && code[0x020a] == 0x1du8 && code[0x020b] == 0xebu8 && code[0x020c] == 0xe7u8,
        code[0x020d] == 0xc4u8 && code[0x020e] == 0x41u8 && code[0x020f] == 0x7eu8 && code[0x0210] == 0x6fu8 && code[0x0211] == 0xb8u8 && code[0x0212] == 0x40u8 && code[0x0213] == 0x02u8 && code[0x0214] == 0x00u8 && code[0x0215] == 0x00u8,
        code[0x0216] == 0xc4u8 && code[0x0217] == 0x41u8 && code[0x0218] == 0x05u8 && code[0x0219] == 0xefu8 && code[0x021a] == 0xf8u8,
        code[0x021b] == 0xc4u8 && code[0x021c] == 0xc1u8 && code[0x021d] == 0x15u8 && code[0x021e] == 0x73u8 && code[0x021f] == 0xf7u8 && code[0x0220] == 0x15u8,
        code[0x0221] == 0xc4u8 && code[0x0222] == 0xc1u8 && code[0x0223] == 0x05u8 && code[0x0224] == 0x73u8 && code[0x0225] == 0xd7u8 && code[0x0226] == 0x2bu8,
        code[0x0227] == 0xc4u8 && code[0x0228] == 0x41u8 && code[0x0229] == 0x15u8 && code[0x022a] == 0xebu8 && code[0x022b] == 0xefu8,
        code[0x022c] == 0xc4u8 && code[0x022d] == 0x41u8 && code[0x022e] == 0x7eu8 && code[0x022f] == 0x6fu8 && code[0x0230] == 0xb8u8 && code[0x0231] == 0x00u8 && code[0x0232] == 0x03u8 && code[0x0233] == 0x00u8 && code[0x0234] == 0x00u8,
        code[0x0235] == 0xc4u8 && code[0x0236] == 0x41u8 && code[0x0237] == 0x05u8 && code[0x0238] == 0xefu8 && code[0x0239] == 0xf9u8,
        code[0x023a] == 0xc4u8 && code[0x023b] == 0xc1u8 && code[0x023c] == 0x0du8 && code[0x023d] == 0x73u8 && code[0x023e] == 0xf7u8 && code[0x023f] == 0x0eu8,
        code[0x0240] == 0xc4u8 && code[0x0241] == 0xc1u8 && code[0x0242] == 0x05u8 && code[0x0243] == 0x73u8 && code[0x0244] == 0xd7u8 && code[0x0245] == 0x32u8,
        code[0x0246] == 0xc4u8 && code[0x0247] == 0x41u8 && code[0x0248] == 0x0du8 && code[0x0249] == 0xebu8 && code[0x024a] == 0xf7u8,
        code[0x024b] == 0xc4u8 && code[0x024c] == 0x41u8 && code[0x024d] == 0x25u8 && code[0x024e] == 0xdfu8 && code[0x024f] == 0xfcu8,
        code[0x0250] == 0xc4u8 && code[0x0251] == 0x41u8 && code[0x0252] == 0x2du8 && code[0x0253] == 0xefu8 && code[0x0254] == 0xffu8,
        code[0x0255] == 0xc4u8 && code[0x0256] == 0xa2u8 && code[0x0257] == 0x7du8 && code[0x0258] == 0x59u8 && code[0x0259] == 0x04u8 && code[0x025a] == 0xe2u8,
        code[0x025b] == 0xc5u8 && code[0x025c] == 0x05u8 && code[0x025d] == 0xefu8 && code[0x025e] == 0xf8u8,
        code[0x025f] == 0xc4u8 && code[0x0260] == 0x41u8 && code[0x0261] == 0x7eu8 && code[0x0262] == 0x7fu8 && code[0x0263] == 0xb8u8 && code[0x0264] == 0x20u8 && code[0x0265] == 0x03u8 && code[0x0266] == 0x00u8 && code[0x0267] == 0x00u8,
        code[0x0268] == 0xc4u8 && code[0x0269] == 0x41u8 && code[0x026a] == 0x1du8 && code[0x026b] == 0xdfu8 && code[0x026c] == 0xfdu8,
        code[0x026d] == 0xc4u8 && code[0x026e] == 0x41u8 && code[0x026f] == 0x25u8 && code[0x0270] == 0xefu8 && code[0x0271] == 0xffu8,
        code[0x0272] == 0xc4u8 && code[0x0273] == 0x41u8 && code[0x0274] == 0x7eu8 && code[0x0275] == 0x7fu8 && code[0x0276] == 0xb8u8 && code[0x0277] == 0x40u8 && code[0x0278] == 0x03u8 && code[0x0279] == 0x00u8 && code[0x027a] == 0x00u8,
        code[0x027b] == 0xc4u8 && code[0x027c] == 0x41u8 && code[0x027d] == 0x15u8 && code[0x027e] == 0xdfu8 && code[0x027f] == 0xfeu8,
        code[0x0280] == 0xc4u8 && code[0x0281] == 0x41u8 && code[0x0282] == 0x1du8 && code[0x0283] == 0xefu8 && code[0x0284] == 0xffu8,
        code[0x0285] == 0xc4u8 && code[0x0286] == 0x41u8 && code[0x0287] == 0x7eu8 && code[0x0288] == 0x7fu8 && code[0x0289] == 0xb8u8 && code[0x028a] == 0x60u8 && code[0x028b] == 0x03u8 && code[0x028c] == 0x00u8 && code[0x028d] == 0x00u8,
        code[0x028e] == 0xc4u8 && code[0x028f] == 0x41u8 && code[0x0290] == 0x0du8 && code[0x0291] == 0xdfu8 && code[0x0292] == 0xfau8,
        code[0x0293] == 0xc4u8 && code[0x0294] == 0x41u8 && code[0x0295] == 0x15u8 && code[0x0296] == 0xefu8 && code[0x0297] == 0xffu8,
        code[0x0298] == 0xc4u8 && code[0x0299] == 0x41u8 && code[0x029a] == 0x7eu8 && code[0x029b] == 0x7fu8 && code[0x029c] == 0xb8u8 && code[0x029d] == 0x80u8 && code[0x029e] == 0x03u8 && code[0x029f] == 0x00u8 && code[0x02a0] == 0x00u8,
        code[0x02a1] == 0xc4u8 && code[0x02a2] == 0x41u8 && code[0x02a3] == 0x2du8 && code[0x02a4] == 0xdfu8 && code[0x02a5] == 0xfbu8,
        code[0x02a6] == 0xc4u8 && code[0x02a7] == 0x41u8 && code[0x02a8] == 0x0du8 && code[0x02a9] == 0xefu8 && code[0x02aa] == 0xffu8,
        code[0x02ab] == 0xc4u8 && code[0x02ac] == 0x41u8 && code[0x02ad] == 0x7eu8 && code[0x02ae] == 0x7fu8 && code[0x02af] == 0xb8u8 && code[0x02b0] == 0xa0u8 && code[0x02b1] == 0x03u8 && code[0x02b2] == 0x00u8 && code[0x02b3] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x01c8, 0x02b4) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0x10u8, 0xc5u8, 0x2du8, 0xefu8, 0xd5u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xc0u8, 0x00u8,
        0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8, 0xf7u8, 0x2cu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8,
        0xd7u8, 0x14u8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x80u8, 0x01u8, 0x00u8, 0x00u8,
        0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8, 0x2bu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x15u8,
        0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x40u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x15u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x2bu8, 0xc4u8,
        0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x00u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8,
        0xefu8, 0xf9u8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x0eu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x32u8, 0xc4u8, 0x41u8,
        0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8, 0xefu8, 0xffu8, 0xc4u8, 0xa2u8, 0x7du8,
        0x59u8, 0x04u8, 0xe2u8, 0xc5u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x20u8, 0x03u8, 0x00u8, 0x00u8,
        0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8, 0xc4u8, 0x41u8, 0x25u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x40u8,
        0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x15u8, 0xdfu8, 0xfeu8, 0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8,
        0x7fu8, 0xb8u8, 0x60u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8,
        0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x80u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8,
        0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xa0u8, 0x03u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ+ι row `y = 0` (`39` instructions, writing `out[0..5]`).
#[verifier::spinoff_prover]
proof fn lemma_keccak_even_row0_p1a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 12 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x01c8u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x020du64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|l: int| 0 <= l < 4 ==> (
            #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, 10u8), l) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64)
            && spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, 11u8), l) == spec_rotl64(in_state[l][6] ^ spec_theta_d(in_state[l], 1), 44u64)
            && spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, 12u8), l) == spec_rotl64(in_state[l][12] ^ spec_theta_d(in_state[l], 2), 43u64)
        ),
{
    lemma_keccak_even_row0_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x2du8 == (((if true { 0u8 } else { 0x80u8 }) | ((10u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(192u32) == 192i64) by (bit_vector);
    assert(0xc0u8 == ((192u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(384u32) == 384i64) by (bit_vector);
    assert(0x80u8 == ((384u32) & 0xffu32) as u8 && 0x01u8 == (((384u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((384u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((384u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(576u32) == 576i64) by (bit_vector);
    assert(0x40u8 == ((576u32) & 0xffu32) as u8 && 0x02u8 == (((576u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((576u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((576u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(768u32) == 768i64) by (bit_vector);
    assert(0x00u8 == ((768u32) & 0xffu32) as u8 && 0x03u8 == (((768u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((768u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((768u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x01c8, s0.rip, false, 10u8, REG_R8, 0i64, 0u8);
    lemma_eval_addr_r8_disp(s0, 0i64, s0.rip.wrapping_add(5u64));
    lemma_mem_bytes_readable_sub(s0, r8_ptr, 1600, ((r8_ptr as int) + 0) as u64, 32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 0) as int], s0, 5usize, true, 10u8, MemAddr { base: Some(REG_R8), index: None, disp: 0i64, rip_rel: false }, ((r8_ptr as int) + 0) as u64);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_bin_rr(code, 0x01cd, s1.rip, true, 0xefu8, SimdAluOp::Vpxor, 10u8, 10u8, 5u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpxor, true, 10u8, 10u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s2.ymm, 10u8), l) == (in_state[l][0] ^ spec_theta_d(in_state[l], 0)) by {
        lemma_ymm_u64_load_lane(s0.mem, ((r8_ptr as int) + 0) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + l * 8) as u64) == in_state[l][0]) by { assert(((r8_ptr as int) + 0 + l * 8) as u64 == ((r8_ptr as int) + 0 + 0 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 5u8), l) == spec_theta_d(in_state[l], 0)) by { assert((5 + 0int) as u8 == 5u8); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s1.ymm, 10u8), spec_read_ymm_concrete(s1.ymm, 5u8), l);
    };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s2.mem, ((r8_ptr as int) + 192 + l * 8) as u64) == in_state[l][6] by { assert(((r8_ptr as int) + 192 + l * 8) as u64 == ((r8_ptr as int) + 0 + 6 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s2.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x01d1, s2.rip, false, 15u8, REG_R8, 192i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x01da, s2.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x01de, s2.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 44u8);
    lemma_decode_vex3_shift_imm(code, 0x01e4, s2.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 20u8);
    lemma_decode_vex3_bin_rr(code, 0x01ea, s2.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s7 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 2, s2, 0x01d1, r8_ptr, 192i64, 2u8, 4usize, 6u8, 11u8, 44u8, 20u8, [in_state[0][6], in_state[1][6], in_state[2][6], in_state[3][6]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s7, 2, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s7.mem, ((r8_ptr as int) + 384 + l * 8) as u64) == in_state[l][12] by { assert(((r8_ptr as int) + 384 + l * 8) as u64 == ((r8_ptr as int) + 0 + 12 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s7.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x01ef, s7.rip, false, 15u8, REG_R8, 384i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x01f8, s7.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x01fc, s7.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 43u8);
    lemma_decode_vex3_shift_imm(code, 0x0202, s7.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 21u8);
    lemma_decode_vex3_bin_rr(code, 0x0208, s7.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s12 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 7, s7, 0x01ef, r8_ptr, 384i64, 2u8, 4usize, 7u8, 12u8, 43u8, 21u8, [in_state[0][12], in_state[1][12], in_state[2][12], in_state[3][12]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s12, 7, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64) by {
        assert((in_state[l][0] ^ spec_theta_d(in_state[l], 0)) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64)) by {
            let _v = in_state[l][0] ^ spec_theta_d(in_state[l], 0);
            assert((_v == ((_v << 0u64) | (_v >> 64u64)))) by (bit_vector);
        };
    };
    s12
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_even_row0_p1b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s12: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 10 <= exts.len(),
        s12.regs.len() == 128, s12.ymm.len() == 512,
        s12.rip == code_base.wrapping_add(0x020du64),
        spec_reg64(s12, REG_R8) == r8_ptr,
        spec_mem_range_rws(s12, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|l: int| 0 <= l < 4 ==> (
            #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64)
            && spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == spec_rotl64(in_state[l][6] ^ spec_theta_d(in_state[l], 1), 44u64)
            && spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 12u8), l) == spec_rotl64(in_state[l][12] ^ spec_theta_d(in_state[l], 2), 43u64)
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s12, 10) == Some(s_out),
        s_out.regs == s12.regs, s_out.mem == s12.mem, s_out.flags == s12.flags, spec_perms_eq(s12, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x024bu64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0 + x],
{
    lemma_keccak_even_row0_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x2du8 == (((if true { 0u8 } else { 0x80u8 }) | ((10u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(192u32) == 192i64) by (bit_vector);
    assert(0xc0u8 == ((192u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(384u32) == 384i64) by (bit_vector);
    assert(0x80u8 == ((384u32) & 0xffu32) as u8 && 0x01u8 == (((384u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((384u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((384u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(576u32) == 576i64) by (bit_vector);
    assert(0x40u8 == ((576u32) & 0xffu32) as u8 && 0x02u8 == (((576u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((576u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((576u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(768u32) == 768i64) by (bit_vector);
    assert(0x00u8 == ((768u32) & 0xffu32) as u8 && 0x03u8 == (((768u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((768u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((768u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 576 + l * 8) as u64) == in_state[l][18] by { assert(((r8_ptr as int) + 576 + l * 8) as u64 == ((r8_ptr as int) + 0 + 18 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x020d, s12.rip, false, 15u8, REG_R8, 576i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0216, s12.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x021b, s12.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 21u8);
    lemma_decode_vex3_shift_imm(code, 0x0221, s12.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 43u8);
    lemma_decode_vex3_bin_rr(code, 0x0227, s12.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s17 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s12, 0x020d, r8_ptr, 576i64, 2u8, 5usize, 8u8, 13u8, 21u8, 43u8, [in_state[0][18], in_state[1][18], in_state[2][18], in_state[3][18]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 768 + l * 8) as u64) == in_state[l][24] by { assert(((r8_ptr as int) + 768 + l * 8) as u64 == ((r8_ptr as int) + 0 + 24 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s17.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x022c, s17.rip, false, 15u8, REG_R8, 768i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0235, s17.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x023a, s17.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 14u8);
    lemma_decode_vex3_shift_imm(code, 0x0240, s17.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 50u8);
    lemma_decode_vex3_bin_rr(code, 0x0246, s17.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s22 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s17, 0x022c, r8_ptr, 768i64, 2u8, 5usize, 9u8, 14u8, 14u8, 50u8, [in_state[0][24], in_state[1][24], in_state[2][24], in_state[3][24]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s12, s17, s22, 5, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64));
        if x == 0 { assert(spec_keccak_rho_offset(0) == 0u64); assert(spec_read_ymm_concrete(s22.ymm, 10u8) == spec_read_ymm_concrete(s12.ymm, 10u8)); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0]); }
        if x == 1 { assert(spec_keccak_rho_offset(6) == 44u64); assert(spec_read_ymm_concrete(s22.ymm, 11u8) == spec_read_ymm_concrete(s12.ymm, 11u8)); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[1]); }
        if x == 2 { assert(spec_keccak_rho_offset(12) == 43u64); assert(spec_read_ymm_concrete(s22.ymm, 12u8) == spec_read_ymm_concrete(s12.ymm, 12u8)); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[2]); }
        if x == 3 { assert(spec_keccak_rho_offset(18) == 21u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[3]); }
        if x == 4 { assert(spec_keccak_rho_offset(24) == 14u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[4]); }
    }
    s22
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_even_row0_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 22 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x01c8u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 22) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x024bu64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0 + x],
{
    let s12 = lemma_keccak_even_row0_p1a(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s22 = lemma_keccak_even_row0_p1b(code, code_base, exts, idx + 12, s12, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s22, 12, 10);
    s22
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row0_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, rc_ptr: u64, ir: int, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 17 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x024bu64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == rc_ptr,
        0 <= spec_reg64(s0, REG_R12) && spec_reg64(s0, REG_R12) <= 22 && (spec_reg64(s0, REG_R12) as int) == ir - 0,
        spec_mem_range_readable(s0, rc_ptr, 192),
        spec_ranges_disjoint(r8_ptr, 1600, rc_ptr, 192),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s0.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j],
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 17) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x02b4u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 800) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 800 + x * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[0 + x],
{
    lemma_keccak_even_row0_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x2du8 == (((if true { 0u8 } else { 0x80u8 }) | ((10u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xa2u8 == (0x80u8 | (if true { 0u8 } else { 0x40u8 }) | 0x20u8 | 2u8) as u8) by (bit_vector);
    assert((1u8 << 3u8) == 8u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(800u32) == 800i64) by (bit_vector);
    assert(0x20u8 == ((800u32) & 0xffu32) as u8 && 0x03u8 == (((800u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((800u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((800u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(832u32) == 832i64) by (bit_vector);
    assert(0x40u8 == ((832u32) & 0xffu32) as u8 && 0x03u8 == (((832u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((832u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((832u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(864u32) == 864i64) by (bit_vector);
    assert(0x60u8 == ((864u32) & 0xffu32) as u8 && 0x03u8 == (((864u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((864u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((864u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(896u32) == 896i64) by (bit_vector);
    assert(0x80u8 == ((896u32) & 0xffu32) as u8 && 0x03u8 == (((896u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((896u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((896u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(928u32) == 928i64) by (bit_vector);
    assert(0xa0u8 == ((928u32) & 0xffu32) as u8 && 0x03u8 == (((928u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((928u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((928u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    lemma_decode_vex3_bin_rr(code, 0x024b, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s0, 5usize, SimdAluOp::Vpandn, true, 15u8, 11u8, 12u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex3_bin_rr(code, 0x0250, s1.rip, true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdAluOp::Vpxor, true, 15u8, 10u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vpbroadcast_mem_sib(code, 0x0255, s2.rip, SimdElemWidth::Q64, 0x59u8, 0u8, REG_RDX, REG_R12, 3u8, 0i8, false);
    lemma_eval_addr_rdx_r12_8(s2, 0i64, s2.rip.wrapping_add(6u64));
    lemma_mem_range_readable_subrange(s2, rc_ptr, 192, (rc_ptr + (ir * 8) as u64) as u64, 8);
    let s3 = lemma_step_vpbroadcastq_mem(code, code_base, exts[(idx + 2) as int], s2, 6usize, 0u8, MemAddr { base: Some(REG_RDX), index: Some((REG_R12, 8u8)), disp: 0i64, rip_rel: false }, (rc_ptr + (ir * 8) as u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vex2_bin_rr(code, 0x025b, s3.rip, true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 0u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, true, 15u8, 15u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x025f, s4.rip, true, 15u8, REG_R8, 800i64, 2u8);
    lemma_eval_addr_r8_disp(s4, 800i64, s4.rip.wrapping_add(9u64));
    lemma_mem_range_rws_subrange(s4, r8_ptr, 1600, ((r8_ptr as int) + 800) as u64, 32);
    let s5 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 4) as int], s4, 9usize, true, MemAddr { base: Some(REG_R8), index: None, disp: 800i64, rip_rel: false }, 15u8, ((r8_ptr as int) + 800) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 800 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[0] by {
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][0]) by { assert((10 + 0int) as u8 == 10u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][1]) by { assert((10 + 1int) as u8 == 11u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][2]) by { assert((10 + 2int) as u8 == 12u8); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpandn, spec_read_ymm_concrete(s0.ymm, 11u8), spec_read_ymm_concrete(s0.ymm, 12u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s1.ymm, 10u8), spec_read_ymm_concrete(s1.ymm, 15u8), l);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 0u8), l) == KECCAK_RC@[ir]);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s3.ymm, 15u8), spec_read_ymm_concrete(s3.ymm, 0u8), l);
        lemma_ymm_u64_store_lane(s5.mem, ((r8_ptr as int) + 800) as u64, spec_read_ymm_concrete(s4.ymm, 15u8), l);
        assert(spec_keccak_round(in_state[l], ir)[0] == (b_pi[l][0] ^ (!b_pi[l][1] & b_pi[l][2])) ^ KECCAK_RC@[ir]) by { reveal(spec_keccak_round); reveal(spec_keccak_chi); reveal(spec_keccak_iota); };
    };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 11u8), l) == b_pi[l][1] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 12u8), l) == b_pi[l][2] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 13u8), l) == b_pi[l][3] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x0268, s5.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x026d, s5.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0272, s5.rip.wrapping_add(10u64), true, 15u8, REG_R8, 832i64, 2u8);
    let s8 = lemma_keccak_chi_store3(code, code_base, exts, idx + 5, s5, 0x0268, r8_ptr, 832i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][1], b_pi[1][1], b_pi[2][1], b_pi[3][1]], [b_pi[0][2], b_pi[1][2], b_pi[2][2], b_pi[3][2]], [b_pi[0][3], b_pi[1][3], b_pi[2][3], b_pi[3][3]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s8, 5, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s8.ymm, 12u8), l) == b_pi[l][2] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s8.ymm, 13u8), l) == b_pi[l][3] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s8.ymm, 14u8), l) == b_pi[l][4] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x027b, s8.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x0280, s8.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0285, s8.rip.wrapping_add(10u64), true, 15u8, REG_R8, 864i64, 2u8);
    let s11 = lemma_keccak_chi_store3(code, code_base, exts, idx + 8, s8, 0x027b, r8_ptr, 864i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][2], b_pi[1][2], b_pi[2][2], b_pi[3][2]], [b_pi[0][3], b_pi[1][3], b_pi[2][3], b_pi[3][3]], [b_pi[0][4], b_pi[1][4], b_pi[2][4], b_pi[3][4]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s8, s11, 8, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s11.ymm, 13u8), l) == b_pi[l][3] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s11.ymm, 14u8), l) == b_pi[l][4] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s11.ymm, 10u8), l) == b_pi[l][0] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x028e, s11.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x0293, s11.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0298, s11.rip.wrapping_add(10u64), true, 15u8, REG_R8, 896i64, 2u8);
    let s14 = lemma_keccak_chi_store3(code, code_base, exts, idx + 11, s11, 0x028e, r8_ptr, 896i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][3], b_pi[1][3], b_pi[2][3], b_pi[3][3]], [b_pi[0][4], b_pi[1][4], b_pi[2][4], b_pi[3][4]], [b_pi[0][0], b_pi[1][0], b_pi[2][0], b_pi[3][0]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s11, s14, 11, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s14.ymm, 14u8), l) == b_pi[l][4] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s14.ymm, 10u8), l) == b_pi[l][0] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s14.ymm, 11u8), l) == b_pi[l][1] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x02a1, s14.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x02a6, s14.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x02ab, s14.rip.wrapping_add(10u64), true, 15u8, REG_R8, 928i64, 2u8);
    let s17 = lemma_keccak_chi_store3(code, code_base, exts, idx + 14, s14, 0x02a1, r8_ptr, 928i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][4], b_pi[1][4], b_pi[2][4], b_pi[3][4]], [b_pi[0][0], b_pi[1][0], b_pi[2][0], b_pi[3][0]], [b_pi[0][1], b_pi[1][1], b_pi[2][1], b_pi[3][1]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s14, s17, 14, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 800 + x * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[x] by {
        reveal(spec_keccak_round); reveal(spec_keccak_chi); reveal(spec_keccak_iota);
        if x == 0 { assert(800 + 0 * 32 == 800); assert(spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 800 + l * 8) as u64) == spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 800 + l * 8) as u64)); }
        else if x == 1 { assert(800 + 1 * 32 == 832); assert(spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 832 + l * 8) as u64) == spec_read_u64_mem(s8.mem, ((r8_ptr as int) + 832 + l * 8) as u64)); }
        else if x == 2 { assert(800 + 2 * 32 == 864); assert(spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 864 + l * 8) as u64) == spec_read_u64_mem(s11.mem, ((r8_ptr as int) + 864 + l * 8) as u64)); }
        else if x == 3 { assert(800 + 3 * 32 == 896); assert(spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 896 + l * 8) as u64) == spec_read_u64_mem(s14.mem, ((r8_ptr as int) + 896 + l * 8) as u64)); }
        else { assert(800 + 4 * 32 == 928); }
    };
    s17
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_even_row0(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, rc_ptr: u64, ir: int, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 39 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x01c8u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == rc_ptr,
        0 <= spec_reg64(s0, REG_R12) && spec_reg64(s0, REG_R12) <= 22 && (spec_reg64(s0, REG_R12) as int) == ir - 0,
        spec_mem_range_readable(s0, rc_ptr, 192),
        spec_ranges_disjoint(r8_ptr, 1600, rc_ptr, 192),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s0.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j],
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 39) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x02b4u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 800) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 800 + x * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[0 + x],
{
    let s22 = lemma_keccak_even_row0_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s39 = lemma_keccak_even_row0_p2(code, code_base, exts, idx + 22, s22, r8_ptr, rc_ptr, ir, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s22, s39, 22, 17);
    s39
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row1_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x02b4] == 0xc4u8 && code[0x02b5] == 0x41u8 && code[0x02b6] == 0x7eu8 && code[0x02b7] == 0x6fu8 && code[0x02b8] == 0x78u8 && code[0x02b9] == 0x60u8,
        code[0x02ba] == 0xc4u8 && code[0x02bb] == 0x41u8 && code[0x02bc] == 0x05u8 && code[0x02bd] == 0xefu8 && code[0x02be] == 0xf8u8,
        code[0x02bf] == 0xc4u8 && code[0x02c0] == 0xc1u8 && code[0x02c1] == 0x2du8 && code[0x02c2] == 0x73u8 && code[0x02c3] == 0xf7u8 && code[0x02c4] == 0x1cu8,
        code[0x02c5] == 0xc4u8 && code[0x02c6] == 0xc1u8 && code[0x02c7] == 0x05u8 && code[0x02c8] == 0x73u8 && code[0x02c9] == 0xd7u8 && code[0x02ca] == 0x24u8,
        code[0x02cb] == 0xc4u8 && code[0x02cc] == 0x41u8 && code[0x02cd] == 0x2du8 && code[0x02ce] == 0xebu8 && code[0x02cf] == 0xd7u8,
        code[0x02d0] == 0xc4u8 && code[0x02d1] == 0x41u8 && code[0x02d2] == 0x7eu8 && code[0x02d3] == 0x6fu8 && code[0x02d4] == 0xb8u8 && code[0x02d5] == 0x20u8 && code[0x02d6] == 0x01u8 && code[0x02d7] == 0x00u8 && code[0x02d8] == 0x00u8,
        code[0x02d9] == 0xc4u8 && code[0x02da] == 0x41u8 && code[0x02db] == 0x05u8 && code[0x02dc] == 0xefu8 && code[0x02dd] == 0xf9u8,
        code[0x02de] == 0xc4u8 && code[0x02df] == 0xc1u8 && code[0x02e0] == 0x25u8 && code[0x02e1] == 0x73u8 && code[0x02e2] == 0xf7u8 && code[0x02e3] == 0x14u8,
        code[0x02e4] == 0xc4u8 && code[0x02e5] == 0xc1u8 && code[0x02e6] == 0x05u8 && code[0x02e7] == 0x73u8 && code[0x02e8] == 0xd7u8 && code[0x02e9] == 0x2cu8,
        code[0x02ea] == 0xc4u8 && code[0x02eb] == 0x41u8 && code[0x02ec] == 0x25u8 && code[0x02ed] == 0xebu8 && code[0x02ee] == 0xdfu8,
        code[0x02ef] == 0xc4u8 && code[0x02f0] == 0x41u8 && code[0x02f1] == 0x7eu8 && code[0x02f2] == 0x6fu8 && code[0x02f3] == 0xb8u8 && code[0x02f4] == 0x40u8 && code[0x02f5] == 0x01u8 && code[0x02f6] == 0x00u8 && code[0x02f7] == 0x00u8,
        code[0x02f8] == 0xc5u8 && code[0x02f9] == 0x05u8 && code[0x02fa] == 0xefu8 && code[0x02fb] == 0xfdu8,
        code[0x02fc] == 0xc4u8 && code[0x02fd] == 0xc1u8 && code[0x02fe] == 0x1du8 && code[0x02ff] == 0x73u8 && code[0x0300] == 0xf7u8 && code[0x0301] == 0x03u8,
        code[0x0302] == 0xc4u8 && code[0x0303] == 0xc1u8 && code[0x0304] == 0x05u8 && code[0x0305] == 0x73u8 && code[0x0306] == 0xd7u8 && code[0x0307] == 0x3du8,
        code[0x0308] == 0xc4u8 && code[0x0309] == 0x41u8 && code[0x030a] == 0x1du8 && code[0x030b] == 0xebu8 && code[0x030c] == 0xe7u8,
        code[0x030d] == 0xc4u8 && code[0x030e] == 0x41u8 && code[0x030f] == 0x7eu8 && code[0x0310] == 0x6fu8 && code[0x0311] == 0xb8u8 && code[0x0312] == 0x00u8 && code[0x0313] == 0x02u8 && code[0x0314] == 0x00u8 && code[0x0315] == 0x00u8,
        code[0x0316] == 0xc5u8 && code[0x0317] == 0x05u8 && code[0x0318] == 0xefu8 && code[0x0319] == 0xfeu8,
        code[0x031a] == 0xc4u8 && code[0x031b] == 0xc1u8 && code[0x031c] == 0x15u8 && code[0x031d] == 0x73u8 && code[0x031e] == 0xf7u8 && code[0x031f] == 0x2du8,
        code[0x0320] == 0xc4u8 && code[0x0321] == 0xc1u8 && code[0x0322] == 0x05u8 && code[0x0323] == 0x73u8 && code[0x0324] == 0xd7u8 && code[0x0325] == 0x13u8,
        code[0x0326] == 0xc4u8 && code[0x0327] == 0x41u8 && code[0x0328] == 0x15u8 && code[0x0329] == 0xebu8 && code[0x032a] == 0xefu8,
        code[0x032b] == 0xc4u8 && code[0x032c] == 0x41u8 && code[0x032d] == 0x7eu8 && code[0x032e] == 0x6fu8 && code[0x032f] == 0xb8u8 && code[0x0330] == 0xc0u8 && code[0x0331] == 0x02u8 && code[0x0332] == 0x00u8 && code[0x0333] == 0x00u8,
        code[0x0334] == 0xc5u8 && code[0x0335] == 0x05u8 && code[0x0336] == 0xefu8 && code[0x0337] == 0xffu8,
        code[0x0338] == 0xc4u8 && code[0x0339] == 0xc1u8 && code[0x033a] == 0x0du8 && code[0x033b] == 0x73u8 && code[0x033c] == 0xf7u8 && code[0x033d] == 0x3du8,
        code[0x033e] == 0xc4u8 && code[0x033f] == 0xc1u8 && code[0x0340] == 0x05u8 && code[0x0341] == 0x73u8 && code[0x0342] == 0xd7u8 && code[0x0343] == 0x03u8,
        code[0x0344] == 0xc4u8 && code[0x0345] == 0x41u8 && code[0x0346] == 0x0du8 && code[0x0347] == 0xebu8 && code[0x0348] == 0xf7u8,
        code[0x0349] == 0xc4u8 && code[0x034a] == 0x41u8 && code[0x034b] == 0x25u8 && code[0x034c] == 0xdfu8 && code[0x034d] == 0xfcu8,
        code[0x034e] == 0xc4u8 && code[0x034f] == 0x41u8 && code[0x0350] == 0x2du8 && code[0x0351] == 0xefu8 && code[0x0352] == 0xffu8,
        code[0x0353] == 0xc4u8 && code[0x0354] == 0x41u8 && code[0x0355] == 0x7eu8 && code[0x0356] == 0x7fu8 && code[0x0357] == 0xb8u8 && code[0x0358] == 0xc0u8 && code[0x0359] == 0x03u8 && code[0x035a] == 0x00u8 && code[0x035b] == 0x00u8,
        code[0x035c] == 0xc4u8 && code[0x035d] == 0x41u8 && code[0x035e] == 0x1du8 && code[0x035f] == 0xdfu8 && code[0x0360] == 0xfdu8,
        code[0x0361] == 0xc4u8 && code[0x0362] == 0x41u8 && code[0x0363] == 0x25u8 && code[0x0364] == 0xefu8 && code[0x0365] == 0xffu8,
        code[0x0366] == 0xc4u8 && code[0x0367] == 0x41u8 && code[0x0368] == 0x7eu8 && code[0x0369] == 0x7fu8 && code[0x036a] == 0xb8u8 && code[0x036b] == 0xe0u8 && code[0x036c] == 0x03u8 && code[0x036d] == 0x00u8 && code[0x036e] == 0x00u8,
        code[0x036f] == 0xc4u8 && code[0x0370] == 0x41u8 && code[0x0371] == 0x15u8 && code[0x0372] == 0xdfu8 && code[0x0373] == 0xfeu8,
        code[0x0374] == 0xc4u8 && code[0x0375] == 0x41u8 && code[0x0376] == 0x1du8 && code[0x0377] == 0xefu8 && code[0x0378] == 0xffu8,
        code[0x0379] == 0xc4u8 && code[0x037a] == 0x41u8 && code[0x037b] == 0x7eu8 && code[0x037c] == 0x7fu8 && code[0x037d] == 0xb8u8 && code[0x037e] == 0x00u8 && code[0x037f] == 0x04u8 && code[0x0380] == 0x00u8 && code[0x0381] == 0x00u8,
        code[0x0382] == 0xc4u8 && code[0x0383] == 0x41u8 && code[0x0384] == 0x0du8 && code[0x0385] == 0xdfu8 && code[0x0386] == 0xfau8,
        code[0x0387] == 0xc4u8 && code[0x0388] == 0x41u8 && code[0x0389] == 0x15u8 && code[0x038a] == 0xefu8 && code[0x038b] == 0xffu8,
        code[0x038c] == 0xc4u8 && code[0x038d] == 0x41u8 && code[0x038e] == 0x7eu8 && code[0x038f] == 0x7fu8 && code[0x0390] == 0xb8u8 && code[0x0391] == 0x20u8 && code[0x0392] == 0x04u8 && code[0x0393] == 0x00u8 && code[0x0394] == 0x00u8,
        code[0x0395] == 0xc4u8 && code[0x0396] == 0x41u8 && code[0x0397] == 0x2du8 && code[0x0398] == 0xdfu8 && code[0x0399] == 0xfbu8,
        code[0x039a] == 0xc4u8 && code[0x039b] == 0x41u8 && code[0x039c] == 0x0du8 && code[0x039d] == 0xefu8 && code[0x039e] == 0xffu8,
        code[0x039f] == 0xc4u8 && code[0x03a0] == 0x41u8 && code[0x03a1] == 0x7eu8 && code[0x03a2] == 0x7fu8 && code[0x03a3] == 0xb8u8 && code[0x03a4] == 0x40u8 && code[0x03a5] == 0x04u8 && code[0x03a6] == 0x00u8 && code[0x03a7] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x02b4, 0x03a8) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0x78u8, 0x60u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x2du8, 0x73u8, 0xf7u8,
        0x1cu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x24u8, 0xc4u8, 0x41u8, 0x2du8, 0xebu8, 0xd7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8,
        0xb8u8, 0x20u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8, 0xf7u8, 0x14u8,
        0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x2cu8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8,
        0x40u8, 0x01u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfdu8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8, 0x03u8, 0xc4u8, 0xc1u8,
        0x05u8, 0x73u8, 0xd7u8, 0x3du8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x00u8, 0x02u8,
        0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x2du8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8,
        0xd7u8, 0x13u8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xc0u8, 0x02u8, 0x00u8, 0x00u8,
        0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x3du8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x03u8,
        0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8, 0xefu8, 0xffu8, 0xc4u8,
        0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xc0u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8, 0xc4u8, 0x41u8, 0x25u8,
        0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xe0u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x15u8, 0xdfu8, 0xfeu8,
        0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x00u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x20u8, 0x04u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0x40u8, 0x04u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ row `y = 1` (`40` instructions, writing `out[5..10]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row1_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x02b4u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0349u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[5 + x],
{
    lemma_keccak_even_row1_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(288u32) == 288i64) by (bit_vector);
    assert(0x20u8 == ((288u32) & 0xffu32) as u8 && 0x01u8 == (((288u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((288u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((288u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(320u32) == 320i64) by (bit_vector);
    assert(0x40u8 == ((320u32) & 0xffu32) as u8 && 0x01u8 == (((320u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((320u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((320u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(512u32) == 512i64) by (bit_vector);
    assert(0x00u8 == ((512u32) & 0xffu32) as u8 && 0x02u8 == (((512u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((512u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((512u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(704u32) == 704i64) by (bit_vector);
    assert(0xc0u8 == ((704u32) & 0xffu32) as u8 && 0x02u8 == (((704u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((704u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((704u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 96 + l * 8) as u64) == in_state[l][3] by { assert(((r8_ptr as int) + 96 + l * 8) as u64 == ((r8_ptr as int) + 0 + 3 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x02b4, s0.rip, false, 15u8, REG_R8, 96i64, 1u8);
    lemma_decode_vex3_bin_rr(code, 0x02ba, s0.rip.wrapping_add(6u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x02bf, s0.rip.wrapping_add(11u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 10u8, 15u8, 28u8);
    lemma_decode_vex3_shift_imm(code, 0x02c5, s0.rip.wrapping_add(17u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 36u8);
    lemma_decode_vex3_bin_rr(code, 0x02cb, s0.rip.wrapping_add(23u64), true, 0xebu8, SimdAluOp::Vpor, 10u8, 10u8, 15u8);
    let s5 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s0, 0x02b4, r8_ptr, 96i64, 1u8, 5usize, 8u8, 10u8, 28u8, 36u8, [in_state[0][3], in_state[1][3], in_state[2][3], in_state[3][3]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s5, 0, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 288 + l * 8) as u64) == in_state[l][9] by { assert(((r8_ptr as int) + 288 + l * 8) as u64 == ((r8_ptr as int) + 0 + 9 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x02d0, s5.rip, false, 15u8, REG_R8, 288i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x02d9, s5.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x02de, s5.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 20u8);
    lemma_decode_vex3_shift_imm(code, 0x02e4, s5.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 44u8);
    lemma_decode_vex3_bin_rr(code, 0x02ea, s5.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s10 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s5, 0x02d0, r8_ptr, 288i64, 2u8, 5usize, 9u8, 11u8, 20u8, 44u8, [in_state[0][9], in_state[1][9], in_state[2][9], in_state[3][9]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s10, 5, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s10.mem, ((r8_ptr as int) + 320 + l * 8) as u64) == in_state[l][10] by { assert(((r8_ptr as int) + 320 + l * 8) as u64 == ((r8_ptr as int) + 0 + 10 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s10.ymm, 5u8), l) == spec_theta_d(in_state[l], 0) by { assert((5 + 0int) as u8 == 5u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x02ef, s10.rip, false, 15u8, REG_R8, 320i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x02f8, s10.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 5u8);
    lemma_decode_vex3_shift_imm(code, 0x02fc, s10.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 3u8);
    lemma_decode_vex3_shift_imm(code, 0x0302, s10.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 61u8);
    lemma_decode_vex3_bin_rr(code, 0x0308, s10.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s15 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 10, s10, 0x02ef, r8_ptr, 320i64, 2u8, 4usize, 5u8, 12u8, 3u8, 61u8, [in_state[0][10], in_state[1][10], in_state[2][10], in_state[3][10]], [spec_theta_d(in_state[0], 0), spec_theta_d(in_state[1], 0), spec_theta_d(in_state[2], 0), spec_theta_d(in_state[3], 0)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s10, s15, 10, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 512 + l * 8) as u64) == in_state[l][16] by { assert(((r8_ptr as int) + 512 + l * 8) as u64 == ((r8_ptr as int) + 0 + 16 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s15.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x030d, s15.rip, false, 15u8, REG_R8, 512i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0316, s15.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x031a, s15.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 45u8);
    lemma_decode_vex3_shift_imm(code, 0x0320, s15.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 19u8);
    lemma_decode_vex3_bin_rr(code, 0x0326, s15.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s20 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 15, s15, 0x030d, r8_ptr, 512i64, 2u8, 4usize, 6u8, 13u8, 45u8, 19u8, [in_state[0][16], in_state[1][16], in_state[2][16], in_state[3][16]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s15, s20, 15, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s20.mem, ((r8_ptr as int) + 704 + l * 8) as u64) == in_state[l][22] by { assert(((r8_ptr as int) + 704 + l * 8) as u64 == ((r8_ptr as int) + 0 + 22 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x032b, s20.rip, false, 15u8, REG_R8, 704i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0334, s20.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x0338, s20.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 61u8);
    lemma_decode_vex3_shift_imm(code, 0x033e, s20.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 3u8);
    lemma_decode_vex3_bin_rr(code, 0x0344, s20.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s25 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 20, s20, 0x032b, r8_ptr, 704i64, 2u8, 4usize, 7u8, 14u8, 61u8, 3u8, [in_state[0][22], in_state[1][22], in_state[2][22], in_state[3][22]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[5 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        if x == 0 { assert(spec_keccak_rho_offset(3) == 28u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[5]); }
        if x == 1 { assert(spec_keccak_rho_offset(9) == 20u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[6]); }
        if x == 2 { assert(spec_keccak_rho_offset(10) == 3u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[7]); }
        if x == 3 { assert(spec_keccak_rho_offset(16) == 45u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[8]); }
        if x == 4 { assert(spec_keccak_rho_offset(22) == 61u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[9]); }
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row1_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 15 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0349u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[5 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x03a8u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 960) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 960 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[5 + x],
{
    lemma_keccak_even_row1_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(960u32) == 960i64) by (bit_vector);
    assert(0xc0u8 == ((960u32) & 0xffu32) as u8 && 0x03u8 == (((960u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((960u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((960u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(992u32) == 992i64) by (bit_vector);
    assert(0xe0u8 == ((992u32) & 0xffu32) as u8 && 0x03u8 == (((992u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((992u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((992u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1024u32) == 1024i64) by (bit_vector);
    assert(0x00u8 == ((1024u32) & 0xffu32) as u8 && 0x04u8 == (((1024u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1024u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1024u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1056u32) == 1056i64) by (bit_vector);
    assert(0x20u8 == ((1056u32) & 0xffu32) as u8 && 0x04u8 == (((1056u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1056u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1056u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1088u32) == 1088i64) by (bit_vector);
    assert(0x40u8 == ((1088u32) & 0xffu32) as u8 && 0x04u8 == (((1088u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1088u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1088u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][5] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][6] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][7] by { assert((10 + 2int) as u8 == 12u8); };
    lemma_decode_vex3_bin_rr(code, 0x0349, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    lemma_decode_vex3_bin_rr(code, 0x034e, s0.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0353, s0.rip.wrapping_add(10u64), true, 15u8, REG_R8, 960i64, 2u8);
    let s3 = lemma_keccak_chi_store3(code, code_base, exts, idx + 0, s0, 0x0349, r8_ptr, 960i64, 2u8, 10u8, 11u8, 12u8, [b_pi[0][5], b_pi[1][5], b_pi[2][5], b_pi[3][5]], [b_pi[0][6], b_pi[1][6], b_pi[2][6], b_pi[3][6]], [b_pi[0][7], b_pi[1][7], b_pi[2][7], b_pi[3][7]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s3, 0, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 11u8), l) == b_pi[l][6] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 12u8), l) == b_pi[l][7] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 13u8), l) == b_pi[l][8] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x035c, s3.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x0361, s3.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0366, s3.rip.wrapping_add(10u64), true, 15u8, REG_R8, 992i64, 2u8);
    let s6 = lemma_keccak_chi_store3(code, code_base, exts, idx + 3, s3, 0x035c, r8_ptr, 992i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][6], b_pi[1][6], b_pi[2][6], b_pi[3][6]], [b_pi[0][7], b_pi[1][7], b_pi[2][7], b_pi[3][7]], [b_pi[0][8], b_pi[1][8], b_pi[2][8], b_pi[3][8]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s6, 3, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 12u8), l) == b_pi[l][7] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 13u8), l) == b_pi[l][8] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 14u8), l) == b_pi[l][9] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x036f, s6.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x0374, s6.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0379, s6.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1024i64, 2u8);
    let s9 = lemma_keccak_chi_store3(code, code_base, exts, idx + 6, s6, 0x036f, r8_ptr, 1024i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][7], b_pi[1][7], b_pi[2][7], b_pi[3][7]], [b_pi[0][8], b_pi[1][8], b_pi[2][8], b_pi[3][8]], [b_pi[0][9], b_pi[1][9], b_pi[2][9], b_pi[3][9]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s9, 6, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 13u8), l) == b_pi[l][8] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 14u8), l) == b_pi[l][9] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 10u8), l) == b_pi[l][5] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x0382, s9.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x0387, s9.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x038c, s9.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1056i64, 2u8);
    let s12 = lemma_keccak_chi_store3(code, code_base, exts, idx + 9, s9, 0x0382, r8_ptr, 1056i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][8], b_pi[1][8], b_pi[2][8], b_pi[3][8]], [b_pi[0][9], b_pi[1][9], b_pi[2][9], b_pi[3][9]], [b_pi[0][5], b_pi[1][5], b_pi[2][5], b_pi[3][5]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s12, 9, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 14u8), l) == b_pi[l][9] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == b_pi[l][5] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == b_pi[l][6] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x0395, s12.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x039a, s12.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x039f, s12.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1088i64, 2u8);
    let s15 = lemma_keccak_chi_store3(code, code_base, exts, idx + 12, s12, 0x0395, r8_ptr, 1088i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][9], b_pi[1][9], b_pi[2][9], b_pi[3][9]], [b_pi[0][5], b_pi[1][5], b_pi[2][5], b_pi[3][5]], [b_pi[0][6], b_pi[1][6], b_pi[2][6], b_pi[3][6]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s15, 12, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 960 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[5 + x] by {
        reveal(spec_keccak_chi);
        if x == 0 { assert(960 + 0 * 32 == 960); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 960 + l * 8) as u64) == spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 960 + l * 8) as u64)); }
        else if x == 1 { assert(960 + 1 * 32 == 992); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 992 + l * 8) as u64) == spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 992 + l * 8) as u64)); }
        else if x == 2 { assert(960 + 2 * 32 == 1024); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1024 + l * 8) as u64) == spec_read_u64_mem(s9.mem, ((r8_ptr as int) + 1024 + l * 8) as u64)); }
        else if x == 3 { assert(960 + 3 * 32 == 1056); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1056 + l * 8) as u64) == spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 1056 + l * 8) as u64)); }
        else { assert(960 + 4 * 32 == 1088); }
    };
    s15
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_even_row1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x02b4u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x03a8u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 960) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 960 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[5 + x],
{
    let s25 = lemma_keccak_even_row1_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s40 = lemma_keccak_even_row1_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s40, 25, 15);
    s40
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row2_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x03a8] == 0xc4u8 && code[0x03a9] == 0x41u8 && code[0x03aa] == 0x7eu8 && code[0x03ab] == 0x6fu8 && code[0x03ac] == 0x78u8 && code[0x03ad] == 0x20u8,
        code[0x03ae] == 0xc5u8 && code[0x03af] == 0x05u8 && code[0x03b0] == 0xefu8 && code[0x03b1] == 0xfeu8,
        code[0x03b2] == 0xc4u8 && code[0x03b3] == 0xc1u8 && code[0x03b4] == 0x2du8 && code[0x03b5] == 0x73u8 && code[0x03b6] == 0xf7u8 && code[0x03b7] == 0x01u8,
        code[0x03b8] == 0xc4u8 && code[0x03b9] == 0xc1u8 && code[0x03ba] == 0x05u8 && code[0x03bb] == 0x73u8 && code[0x03bc] == 0xd7u8 && code[0x03bd] == 0x3fu8,
        code[0x03be] == 0xc4u8 && code[0x03bf] == 0x41u8 && code[0x03c0] == 0x2du8 && code[0x03c1] == 0xebu8 && code[0x03c2] == 0xd7u8,
        code[0x03c3] == 0xc4u8 && code[0x03c4] == 0x41u8 && code[0x03c5] == 0x7eu8 && code[0x03c6] == 0x6fu8 && code[0x03c7] == 0xb8u8 && code[0x03c8] == 0xe0u8 && code[0x03c9] == 0x00u8 && code[0x03ca] == 0x00u8 && code[0x03cb] == 0x00u8,
        code[0x03cc] == 0xc5u8 && code[0x03cd] == 0x05u8 && code[0x03ce] == 0xefu8 && code[0x03cf] == 0xffu8,
        code[0x03d0] == 0xc4u8 && code[0x03d1] == 0xc1u8 && code[0x03d2] == 0x25u8 && code[0x03d3] == 0x73u8 && code[0x03d4] == 0xf7u8 && code[0x03d5] == 0x06u8,
        code[0x03d6] == 0xc4u8 && code[0x03d7] == 0xc1u8 && code[0x03d8] == 0x05u8 && code[0x03d9] == 0x73u8 && code[0x03da] == 0xd7u8 && code[0x03db] == 0x3au8,
        code[0x03dc] == 0xc4u8 && code[0x03dd] == 0x41u8 && code[0x03de] == 0x25u8 && code[0x03df] == 0xebu8 && code[0x03e0] == 0xdfu8,
        code[0x03e1] == 0xc4u8 && code[0x03e2] == 0x41u8 && code[0x03e3] == 0x7eu8 && code[0x03e4] == 0x6fu8 && code[0x03e5] == 0xb8u8 && code[0x03e6] == 0xa0u8 && code[0x03e7] == 0x01u8 && code[0x03e8] == 0x00u8 && code[0x03e9] == 0x00u8,
        code[0x03ea] == 0xc4u8 && code[0x03eb] == 0x41u8 && code[0x03ec] == 0x05u8 && code[0x03ed] == 0xefu8 && code[0x03ee] == 0xf8u8,
        code[0x03ef] == 0xc4u8 && code[0x03f0] == 0xc1u8 && code[0x03f1] == 0x1du8 && code[0x03f2] == 0x73u8 && code[0x03f3] == 0xf7u8 && code[0x03f4] == 0x19u8,
        code[0x03f5] == 0xc4u8 && code[0x03f6] == 0xc1u8 && code[0x03f7] == 0x05u8 && code[0x03f8] == 0x73u8 && code[0x03f9] == 0xd7u8 && code[0x03fa] == 0x27u8,
        code[0x03fb] == 0xc4u8 && code[0x03fc] == 0x41u8 && code[0x03fd] == 0x1du8 && code[0x03fe] == 0xebu8 && code[0x03ff] == 0xe7u8,
        code[0x0400] == 0xc4u8 && code[0x0401] == 0x41u8 && code[0x0402] == 0x7eu8 && code[0x0403] == 0x6fu8 && code[0x0404] == 0xb8u8 && code[0x0405] == 0x60u8 && code[0x0406] == 0x02u8 && code[0x0407] == 0x00u8 && code[0x0408] == 0x00u8,
        code[0x0409] == 0xc4u8 && code[0x040a] == 0x41u8 && code[0x040b] == 0x05u8 && code[0x040c] == 0xefu8 && code[0x040d] == 0xf9u8,
        code[0x040e] == 0xc4u8 && code[0x040f] == 0xc1u8 && code[0x0410] == 0x15u8 && code[0x0411] == 0x73u8 && code[0x0412] == 0xf7u8 && code[0x0413] == 0x08u8,
        code[0x0414] == 0xc4u8 && code[0x0415] == 0xc1u8 && code[0x0416] == 0x05u8 && code[0x0417] == 0x73u8 && code[0x0418] == 0xd7u8 && code[0x0419] == 0x38u8,
        code[0x041a] == 0xc4u8 && code[0x041b] == 0x41u8 && code[0x041c] == 0x15u8 && code[0x041d] == 0xebu8 && code[0x041e] == 0xefu8,
        code[0x041f] == 0xc4u8 && code[0x0420] == 0x41u8 && code[0x0421] == 0x7eu8 && code[0x0422] == 0x6fu8 && code[0x0423] == 0xb8u8 && code[0x0424] == 0x80u8 && code[0x0425] == 0x02u8 && code[0x0426] == 0x00u8 && code[0x0427] == 0x00u8,
        code[0x0428] == 0xc5u8 && code[0x0429] == 0x05u8 && code[0x042a] == 0xefu8 && code[0x042b] == 0xfdu8,
        code[0x042c] == 0xc4u8 && code[0x042d] == 0xc1u8 && code[0x042e] == 0x0du8 && code[0x042f] == 0x73u8 && code[0x0430] == 0xf7u8 && code[0x0431] == 0x12u8,
        code[0x0432] == 0xc4u8 && code[0x0433] == 0xc1u8 && code[0x0434] == 0x05u8 && code[0x0435] == 0x73u8 && code[0x0436] == 0xd7u8 && code[0x0437] == 0x2eu8,
        code[0x0438] == 0xc4u8 && code[0x0439] == 0x41u8 && code[0x043a] == 0x0du8 && code[0x043b] == 0xebu8 && code[0x043c] == 0xf7u8,
        code[0x043d] == 0xc4u8 && code[0x043e] == 0x41u8 && code[0x043f] == 0x25u8 && code[0x0440] == 0xdfu8 && code[0x0441] == 0xfcu8,
        code[0x0442] == 0xc4u8 && code[0x0443] == 0x41u8 && code[0x0444] == 0x2du8 && code[0x0445] == 0xefu8 && code[0x0446] == 0xffu8,
        code[0x0447] == 0xc4u8 && code[0x0448] == 0x41u8 && code[0x0449] == 0x7eu8 && code[0x044a] == 0x7fu8 && code[0x044b] == 0xb8u8 && code[0x044c] == 0x60u8 && code[0x044d] == 0x04u8 && code[0x044e] == 0x00u8 && code[0x044f] == 0x00u8,
        code[0x0450] == 0xc4u8 && code[0x0451] == 0x41u8 && code[0x0452] == 0x1du8 && code[0x0453] == 0xdfu8 && code[0x0454] == 0xfdu8,
        code[0x0455] == 0xc4u8 && code[0x0456] == 0x41u8 && code[0x0457] == 0x25u8 && code[0x0458] == 0xefu8 && code[0x0459] == 0xffu8,
        code[0x045a] == 0xc4u8 && code[0x045b] == 0x41u8 && code[0x045c] == 0x7eu8 && code[0x045d] == 0x7fu8 && code[0x045e] == 0xb8u8 && code[0x045f] == 0x80u8 && code[0x0460] == 0x04u8 && code[0x0461] == 0x00u8 && code[0x0462] == 0x00u8,
        code[0x0463] == 0xc4u8 && code[0x0464] == 0x41u8 && code[0x0465] == 0x15u8 && code[0x0466] == 0xdfu8 && code[0x0467] == 0xfeu8,
        code[0x0468] == 0xc4u8 && code[0x0469] == 0x41u8 && code[0x046a] == 0x1du8 && code[0x046b] == 0xefu8 && code[0x046c] == 0xffu8,
        code[0x046d] == 0xc4u8 && code[0x046e] == 0x41u8 && code[0x046f] == 0x7eu8 && code[0x0470] == 0x7fu8 && code[0x0471] == 0xb8u8 && code[0x0472] == 0xa0u8 && code[0x0473] == 0x04u8 && code[0x0474] == 0x00u8 && code[0x0475] == 0x00u8,
        code[0x0476] == 0xc4u8 && code[0x0477] == 0x41u8 && code[0x0478] == 0x0du8 && code[0x0479] == 0xdfu8 && code[0x047a] == 0xfau8,
        code[0x047b] == 0xc4u8 && code[0x047c] == 0x41u8 && code[0x047d] == 0x15u8 && code[0x047e] == 0xefu8 && code[0x047f] == 0xffu8,
        code[0x0480] == 0xc4u8 && code[0x0481] == 0x41u8 && code[0x0482] == 0x7eu8 && code[0x0483] == 0x7fu8 && code[0x0484] == 0xb8u8 && code[0x0485] == 0xc0u8 && code[0x0486] == 0x04u8 && code[0x0487] == 0x00u8 && code[0x0488] == 0x00u8,
        code[0x0489] == 0xc4u8 && code[0x048a] == 0x41u8 && code[0x048b] == 0x2du8 && code[0x048c] == 0xdfu8 && code[0x048d] == 0xfbu8,
        code[0x048e] == 0xc4u8 && code[0x048f] == 0x41u8 && code[0x0490] == 0x0du8 && code[0x0491] == 0xefu8 && code[0x0492] == 0xffu8,
        code[0x0493] == 0xc4u8 && code[0x0494] == 0x41u8 && code[0x0495] == 0x7eu8 && code[0x0496] == 0x7fu8 && code[0x0497] == 0xb8u8 && code[0x0498] == 0xe0u8 && code[0x0499] == 0x04u8 && code[0x049a] == 0x00u8 && code[0x049b] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x03a8, 0x049c) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0x78u8, 0x20u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x2du8, 0x73u8, 0xf7u8, 0x01u8,
        0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x3fu8, 0xc4u8, 0x41u8, 0x2du8, 0xebu8, 0xd7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8,
        0xe0u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8, 0xf7u8, 0x06u8, 0xc4u8, 0xc1u8,
        0x05u8, 0x73u8, 0xd7u8, 0x3au8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xa0u8, 0x01u8,
        0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8, 0x19u8, 0xc4u8, 0xc1u8, 0x05u8,
        0x73u8, 0xd7u8, 0x27u8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x60u8, 0x02u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x08u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8,
        0xd7u8, 0x38u8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x80u8, 0x02u8, 0x00u8, 0x00u8,
        0xc5u8, 0x05u8, 0xefu8, 0xfdu8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x12u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x2eu8,
        0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8, 0xefu8, 0xffu8, 0xc4u8,
        0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x60u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8, 0xc4u8, 0x41u8, 0x25u8,
        0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x80u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x15u8, 0xdfu8, 0xfeu8,
        0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xa0u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xc0u8, 0x04u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0xe0u8, 0x04u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ row `y = 2` (`40` instructions, writing `out[10..15]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row2_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x03a8u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x043du64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[10 + x],
{
    lemma_keccak_even_row2_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(224u32) == 224i64) by (bit_vector);
    assert(0xe0u8 == ((224u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(416u32) == 416i64) by (bit_vector);
    assert(0xa0u8 == ((416u32) & 0xffu32) as u8 && 0x01u8 == (((416u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((416u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((416u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(608u32) == 608i64) by (bit_vector);
    assert(0x60u8 == ((608u32) & 0xffu32) as u8 && 0x02u8 == (((608u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((608u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((608u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(640u32) == 640i64) by (bit_vector);
    assert(0x80u8 == ((640u32) & 0xffu32) as u8 && 0x02u8 == (((640u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((640u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((640u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 32 + l * 8) as u64) == in_state[l][1] by { assert(((r8_ptr as int) + 32 + l * 8) as u64 == ((r8_ptr as int) + 0 + 1 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x03a8, s0.rip, false, 15u8, REG_R8, 32i64, 1u8);
    lemma_decode_vex2_bin_rr(code, 0x03ae, s0.rip.wrapping_add(6u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x03b2, s0.rip.wrapping_add(10u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 10u8, 15u8, 1u8);
    lemma_decode_vex3_shift_imm(code, 0x03b8, s0.rip.wrapping_add(16u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 63u8);
    lemma_decode_vex3_bin_rr(code, 0x03be, s0.rip.wrapping_add(22u64), true, 0xebu8, SimdAluOp::Vpor, 10u8, 10u8, 15u8);
    let s5 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s0, 0x03a8, r8_ptr, 32i64, 1u8, 4usize, 6u8, 10u8, 1u8, 63u8, [in_state[0][1], in_state[1][1], in_state[2][1], in_state[3][1]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s5, 0, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 224 + l * 8) as u64) == in_state[l][7] by { assert(((r8_ptr as int) + 224 + l * 8) as u64 == ((r8_ptr as int) + 0 + 7 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x03c3, s5.rip, false, 15u8, REG_R8, 224i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x03cc, s5.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x03d0, s5.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x03d6, s5.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 58u8);
    lemma_decode_vex3_bin_rr(code, 0x03dc, s5.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s10 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s5, 0x03c3, r8_ptr, 224i64, 2u8, 4usize, 7u8, 11u8, 6u8, 58u8, [in_state[0][7], in_state[1][7], in_state[2][7], in_state[3][7]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s10, 5, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s10.mem, ((r8_ptr as int) + 416 + l * 8) as u64) == in_state[l][13] by { assert(((r8_ptr as int) + 416 + l * 8) as u64 == ((r8_ptr as int) + 0 + 13 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s10.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x03e1, s10.rip, false, 15u8, REG_R8, 416i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x03ea, s10.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x03ef, s10.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 25u8);
    lemma_decode_vex3_shift_imm(code, 0x03f5, s10.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 39u8);
    lemma_decode_vex3_bin_rr(code, 0x03fb, s10.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s15 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 10, s10, 0x03e1, r8_ptr, 416i64, 2u8, 5usize, 8u8, 12u8, 25u8, 39u8, [in_state[0][13], in_state[1][13], in_state[2][13], in_state[3][13]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s10, s15, 10, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 608 + l * 8) as u64) == in_state[l][19] by { assert(((r8_ptr as int) + 608 + l * 8) as u64 == ((r8_ptr as int) + 0 + 19 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s15.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0400, s15.rip, false, 15u8, REG_R8, 608i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0409, s15.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x040e, s15.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x0414, s15.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 56u8);
    lemma_decode_vex3_bin_rr(code, 0x041a, s15.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s20 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 15, s15, 0x0400, r8_ptr, 608i64, 2u8, 5usize, 9u8, 13u8, 8u8, 56u8, [in_state[0][19], in_state[1][19], in_state[2][19], in_state[3][19]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s15, s20, 15, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s20.mem, ((r8_ptr as int) + 640 + l * 8) as u64) == in_state[l][20] by { assert(((r8_ptr as int) + 640 + l * 8) as u64 == ((r8_ptr as int) + 0 + 20 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 5u8), l) == spec_theta_d(in_state[l], 0) by { assert((5 + 0int) as u8 == 5u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x041f, s20.rip, false, 15u8, REG_R8, 640i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0428, s20.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 5u8);
    lemma_decode_vex3_shift_imm(code, 0x042c, s20.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 18u8);
    lemma_decode_vex3_shift_imm(code, 0x0432, s20.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 46u8);
    lemma_decode_vex3_bin_rr(code, 0x0438, s20.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s25 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 20, s20, 0x041f, r8_ptr, 640i64, 2u8, 4usize, 5u8, 14u8, 18u8, 46u8, [in_state[0][20], in_state[1][20], in_state[2][20], in_state[3][20]], [spec_theta_d(in_state[0], 0), spec_theta_d(in_state[1], 0), spec_theta_d(in_state[2], 0), spec_theta_d(in_state[3], 0)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[10 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        if x == 0 { assert(spec_keccak_rho_offset(1) == 1u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[10]); }
        if x == 1 { assert(spec_keccak_rho_offset(7) == 6u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[11]); }
        if x == 2 { assert(spec_keccak_rho_offset(13) == 25u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[12]); }
        if x == 3 { assert(spec_keccak_rho_offset(19) == 8u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[13]); }
        if x == 4 { assert(spec_keccak_rho_offset(20) == 18u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[14]); }
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row2_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 15 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x043du64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[10 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x049cu64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 1120) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 1120 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[10 + x],
{
    lemma_keccak_even_row2_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1120u32) == 1120i64) by (bit_vector);
    assert(0x60u8 == ((1120u32) & 0xffu32) as u8 && 0x04u8 == (((1120u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1120u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1120u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1152u32) == 1152i64) by (bit_vector);
    assert(0x80u8 == ((1152u32) & 0xffu32) as u8 && 0x04u8 == (((1152u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1152u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1152u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1184u32) == 1184i64) by (bit_vector);
    assert(0xa0u8 == ((1184u32) & 0xffu32) as u8 && 0x04u8 == (((1184u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1184u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1184u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1216u32) == 1216i64) by (bit_vector);
    assert(0xc0u8 == ((1216u32) & 0xffu32) as u8 && 0x04u8 == (((1216u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1216u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1216u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1248u32) == 1248i64) by (bit_vector);
    assert(0xe0u8 == ((1248u32) & 0xffu32) as u8 && 0x04u8 == (((1248u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1248u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1248u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][10] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][11] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][12] by { assert((10 + 2int) as u8 == 12u8); };
    lemma_decode_vex3_bin_rr(code, 0x043d, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    lemma_decode_vex3_bin_rr(code, 0x0442, s0.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0447, s0.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1120i64, 2u8);
    let s3 = lemma_keccak_chi_store3(code, code_base, exts, idx + 0, s0, 0x043d, r8_ptr, 1120i64, 2u8, 10u8, 11u8, 12u8, [b_pi[0][10], b_pi[1][10], b_pi[2][10], b_pi[3][10]], [b_pi[0][11], b_pi[1][11], b_pi[2][11], b_pi[3][11]], [b_pi[0][12], b_pi[1][12], b_pi[2][12], b_pi[3][12]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s3, 0, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 11u8), l) == b_pi[l][11] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 12u8), l) == b_pi[l][12] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 13u8), l) == b_pi[l][13] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x0450, s3.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x0455, s3.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x045a, s3.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1152i64, 2u8);
    let s6 = lemma_keccak_chi_store3(code, code_base, exts, idx + 3, s3, 0x0450, r8_ptr, 1152i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][11], b_pi[1][11], b_pi[2][11], b_pi[3][11]], [b_pi[0][12], b_pi[1][12], b_pi[2][12], b_pi[3][12]], [b_pi[0][13], b_pi[1][13], b_pi[2][13], b_pi[3][13]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s6, 3, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 12u8), l) == b_pi[l][12] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 13u8), l) == b_pi[l][13] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 14u8), l) == b_pi[l][14] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x0463, s6.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x0468, s6.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x046d, s6.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1184i64, 2u8);
    let s9 = lemma_keccak_chi_store3(code, code_base, exts, idx + 6, s6, 0x0463, r8_ptr, 1184i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][12], b_pi[1][12], b_pi[2][12], b_pi[3][12]], [b_pi[0][13], b_pi[1][13], b_pi[2][13], b_pi[3][13]], [b_pi[0][14], b_pi[1][14], b_pi[2][14], b_pi[3][14]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s9, 6, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 13u8), l) == b_pi[l][13] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 14u8), l) == b_pi[l][14] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 10u8), l) == b_pi[l][10] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x0476, s9.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x047b, s9.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0480, s9.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1216i64, 2u8);
    let s12 = lemma_keccak_chi_store3(code, code_base, exts, idx + 9, s9, 0x0476, r8_ptr, 1216i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][13], b_pi[1][13], b_pi[2][13], b_pi[3][13]], [b_pi[0][14], b_pi[1][14], b_pi[2][14], b_pi[3][14]], [b_pi[0][10], b_pi[1][10], b_pi[2][10], b_pi[3][10]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s12, 9, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 14u8), l) == b_pi[l][14] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == b_pi[l][10] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == b_pi[l][11] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x0489, s12.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x048e, s12.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0493, s12.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1248i64, 2u8);
    let s15 = lemma_keccak_chi_store3(code, code_base, exts, idx + 12, s12, 0x0489, r8_ptr, 1248i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][14], b_pi[1][14], b_pi[2][14], b_pi[3][14]], [b_pi[0][10], b_pi[1][10], b_pi[2][10], b_pi[3][10]], [b_pi[0][11], b_pi[1][11], b_pi[2][11], b_pi[3][11]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s15, 12, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1120 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[10 + x] by {
        reveal(spec_keccak_chi);
        if x == 0 { assert(1120 + 0 * 32 == 1120); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1120 + l * 8) as u64) == spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 1120 + l * 8) as u64)); }
        else if x == 1 { assert(1120 + 1 * 32 == 1152); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1152 + l * 8) as u64) == spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 1152 + l * 8) as u64)); }
        else if x == 2 { assert(1120 + 2 * 32 == 1184); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1184 + l * 8) as u64) == spec_read_u64_mem(s9.mem, ((r8_ptr as int) + 1184 + l * 8) as u64)); }
        else if x == 3 { assert(1120 + 3 * 32 == 1216); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1216 + l * 8) as u64) == spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 1216 + l * 8) as u64)); }
        else { assert(1120 + 4 * 32 == 1248); }
    };
    s15
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_even_row2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x03a8u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x049cu64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 1120) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 1120 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[10 + x],
{
    let s25 = lemma_keccak_even_row2_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s40 = lemma_keccak_even_row2_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s40, 25, 15);
    s40
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row3_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x049c] == 0xc4u8 && code[0x049d] == 0x41u8 && code[0x049e] == 0x7eu8 && code[0x049f] == 0x6fu8 && code[0x04a0] == 0xb8u8 && code[0x04a1] == 0x80u8 && code[0x04a2] == 0x00u8 && code[0x04a3] == 0x00u8 && code[0x04a4] == 0x00u8,
        code[0x04a5] == 0xc4u8 && code[0x04a6] == 0x41u8 && code[0x04a7] == 0x05u8 && code[0x04a8] == 0xefu8 && code[0x04a9] == 0xf9u8,
        code[0x04aa] == 0xc4u8 && code[0x04ab] == 0xc1u8 && code[0x04ac] == 0x2du8 && code[0x04ad] == 0x73u8 && code[0x04ae] == 0xf7u8 && code[0x04af] == 0x1bu8,
        code[0x04b0] == 0xc4u8 && code[0x04b1] == 0xc1u8 && code[0x04b2] == 0x05u8 && code[0x04b3] == 0x73u8 && code[0x04b4] == 0xd7u8 && code[0x04b5] == 0x25u8,
        code[0x04b6] == 0xc4u8 && code[0x04b7] == 0x41u8 && code[0x04b8] == 0x2du8 && code[0x04b9] == 0xebu8 && code[0x04ba] == 0xd7u8,
        code[0x04bb] == 0xc4u8 && code[0x04bc] == 0x41u8 && code[0x04bd] == 0x7eu8 && code[0x04be] == 0x6fu8 && code[0x04bf] == 0xb8u8 && code[0x04c0] == 0xa0u8 && code[0x04c1] == 0x00u8 && code[0x04c2] == 0x00u8 && code[0x04c3] == 0x00u8,
        code[0x04c4] == 0xc5u8 && code[0x04c5] == 0x05u8 && code[0x04c6] == 0xefu8 && code[0x04c7] == 0xfdu8,
        code[0x04c8] == 0xc4u8 && code[0x04c9] == 0xc1u8 && code[0x04ca] == 0x25u8 && code[0x04cb] == 0x73u8 && code[0x04cc] == 0xf7u8 && code[0x04cd] == 0x24u8,
        code[0x04ce] == 0xc4u8 && code[0x04cf] == 0xc1u8 && code[0x04d0] == 0x05u8 && code[0x04d1] == 0x73u8 && code[0x04d2] == 0xd7u8 && code[0x04d3] == 0x1cu8,
        code[0x04d4] == 0xc4u8 && code[0x04d5] == 0x41u8 && code[0x04d6] == 0x25u8 && code[0x04d7] == 0xebu8 && code[0x04d8] == 0xdfu8,
        code[0x04d9] == 0xc4u8 && code[0x04da] == 0x41u8 && code[0x04db] == 0x7eu8 && code[0x04dc] == 0x6fu8 && code[0x04dd] == 0xb8u8 && code[0x04de] == 0x60u8 && code[0x04df] == 0x01u8 && code[0x04e0] == 0x00u8 && code[0x04e1] == 0x00u8,
        code[0x04e2] == 0xc5u8 && code[0x04e3] == 0x05u8 && code[0x04e4] == 0xefu8 && code[0x04e5] == 0xfeu8,
        code[0x04e6] == 0xc4u8 && code[0x04e7] == 0xc1u8 && code[0x04e8] == 0x1du8 && code[0x04e9] == 0x73u8 && code[0x04ea] == 0xf7u8 && code[0x04eb] == 0x0au8,
        code[0x04ec] == 0xc4u8 && code[0x04ed] == 0xc1u8 && code[0x04ee] == 0x05u8 && code[0x04ef] == 0x73u8 && code[0x04f0] == 0xd7u8 && code[0x04f1] == 0x36u8,
        code[0x04f2] == 0xc4u8 && code[0x04f3] == 0x41u8 && code[0x04f4] == 0x1du8 && code[0x04f5] == 0xebu8 && code[0x04f6] == 0xe7u8,
        code[0x04f7] == 0xc4u8 && code[0x04f8] == 0x41u8 && code[0x04f9] == 0x7eu8 && code[0x04fa] == 0x6fu8 && code[0x04fb] == 0xb8u8 && code[0x04fc] == 0x20u8 && code[0x04fd] == 0x02u8 && code[0x04fe] == 0x00u8 && code[0x04ff] == 0x00u8,
        code[0x0500] == 0xc5u8 && code[0x0501] == 0x05u8 && code[0x0502] == 0xefu8 && code[0x0503] == 0xffu8,
        code[0x0504] == 0xc4u8 && code[0x0505] == 0xc1u8 && code[0x0506] == 0x15u8 && code[0x0507] == 0x73u8 && code[0x0508] == 0xf7u8 && code[0x0509] == 0x0fu8,
        code[0x050a] == 0xc4u8 && code[0x050b] == 0xc1u8 && code[0x050c] == 0x05u8 && code[0x050d] == 0x73u8 && code[0x050e] == 0xd7u8 && code[0x050f] == 0x31u8,
        code[0x0510] == 0xc4u8 && code[0x0511] == 0x41u8 && code[0x0512] == 0x15u8 && code[0x0513] == 0xebu8 && code[0x0514] == 0xefu8,
        code[0x0515] == 0xc4u8 && code[0x0516] == 0x41u8 && code[0x0517] == 0x7eu8 && code[0x0518] == 0x6fu8 && code[0x0519] == 0xb8u8 && code[0x051a] == 0xe0u8 && code[0x051b] == 0x02u8 && code[0x051c] == 0x00u8 && code[0x051d] == 0x00u8,
        code[0x051e] == 0xc4u8 && code[0x051f] == 0x41u8 && code[0x0520] == 0x05u8 && code[0x0521] == 0xefu8 && code[0x0522] == 0xf8u8,
        code[0x0523] == 0xc4u8 && code[0x0524] == 0xc1u8 && code[0x0525] == 0x0du8 && code[0x0526] == 0x73u8 && code[0x0527] == 0xf7u8 && code[0x0528] == 0x38u8,
        code[0x0529] == 0xc4u8 && code[0x052a] == 0xc1u8 && code[0x052b] == 0x05u8 && code[0x052c] == 0x73u8 && code[0x052d] == 0xd7u8 && code[0x052e] == 0x08u8,
        code[0x052f] == 0xc4u8 && code[0x0530] == 0x41u8 && code[0x0531] == 0x0du8 && code[0x0532] == 0xebu8 && code[0x0533] == 0xf7u8,
        code[0x0534] == 0xc4u8 && code[0x0535] == 0x41u8 && code[0x0536] == 0x25u8 && code[0x0537] == 0xdfu8 && code[0x0538] == 0xfcu8,
        code[0x0539] == 0xc4u8 && code[0x053a] == 0x41u8 && code[0x053b] == 0x2du8 && code[0x053c] == 0xefu8 && code[0x053d] == 0xffu8,
        code[0x053e] == 0xc4u8 && code[0x053f] == 0x41u8 && code[0x0540] == 0x7eu8 && code[0x0541] == 0x7fu8 && code[0x0542] == 0xb8u8 && code[0x0543] == 0x00u8 && code[0x0544] == 0x05u8 && code[0x0545] == 0x00u8 && code[0x0546] == 0x00u8,
        code[0x0547] == 0xc4u8 && code[0x0548] == 0x41u8 && code[0x0549] == 0x1du8 && code[0x054a] == 0xdfu8 && code[0x054b] == 0xfdu8,
        code[0x054c] == 0xc4u8 && code[0x054d] == 0x41u8 && code[0x054e] == 0x25u8 && code[0x054f] == 0xefu8 && code[0x0550] == 0xffu8,
        code[0x0551] == 0xc4u8 && code[0x0552] == 0x41u8 && code[0x0553] == 0x7eu8 && code[0x0554] == 0x7fu8 && code[0x0555] == 0xb8u8 && code[0x0556] == 0x20u8 && code[0x0557] == 0x05u8 && code[0x0558] == 0x00u8 && code[0x0559] == 0x00u8,
        code[0x055a] == 0xc4u8 && code[0x055b] == 0x41u8 && code[0x055c] == 0x15u8 && code[0x055d] == 0xdfu8 && code[0x055e] == 0xfeu8,
        code[0x055f] == 0xc4u8 && code[0x0560] == 0x41u8 && code[0x0561] == 0x1du8 && code[0x0562] == 0xefu8 && code[0x0563] == 0xffu8,
        code[0x0564] == 0xc4u8 && code[0x0565] == 0x41u8 && code[0x0566] == 0x7eu8 && code[0x0567] == 0x7fu8 && code[0x0568] == 0xb8u8 && code[0x0569] == 0x40u8 && code[0x056a] == 0x05u8 && code[0x056b] == 0x00u8 && code[0x056c] == 0x00u8,
        code[0x056d] == 0xc4u8 && code[0x056e] == 0x41u8 && code[0x056f] == 0x0du8 && code[0x0570] == 0xdfu8 && code[0x0571] == 0xfau8,
        code[0x0572] == 0xc4u8 && code[0x0573] == 0x41u8 && code[0x0574] == 0x15u8 && code[0x0575] == 0xefu8 && code[0x0576] == 0xffu8,
        code[0x0577] == 0xc4u8 && code[0x0578] == 0x41u8 && code[0x0579] == 0x7eu8 && code[0x057a] == 0x7fu8 && code[0x057b] == 0xb8u8 && code[0x057c] == 0x60u8 && code[0x057d] == 0x05u8 && code[0x057e] == 0x00u8 && code[0x057f] == 0x00u8,
        code[0x0580] == 0xc4u8 && code[0x0581] == 0x41u8 && code[0x0582] == 0x2du8 && code[0x0583] == 0xdfu8 && code[0x0584] == 0xfbu8,
        code[0x0585] == 0xc4u8 && code[0x0586] == 0x41u8 && code[0x0587] == 0x0du8 && code[0x0588] == 0xefu8 && code[0x0589] == 0xffu8,
        code[0x058a] == 0xc4u8 && code[0x058b] == 0x41u8 && code[0x058c] == 0x7eu8 && code[0x058d] == 0x7fu8 && code[0x058e] == 0xb8u8 && code[0x058f] == 0x80u8 && code[0x0590] == 0x05u8 && code[0x0591] == 0x00u8 && code[0x0592] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x049c, 0x0593) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8,
        0x2du8, 0x73u8, 0xf7u8, 0x1bu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x25u8, 0xc4u8, 0x41u8, 0x2du8, 0xebu8, 0xd7u8, 0xc4u8,
        0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfdu8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8,
        0xf7u8, 0x24u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x1cu8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8,
        0x6fu8, 0xb8u8, 0x60u8, 0x01u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8, 0x0au8,
        0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x36u8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8,
        0x20u8, 0x02u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x0fu8, 0xc4u8, 0xc1u8,
        0x05u8, 0x73u8, 0xd7u8, 0x31u8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xe0u8, 0x02u8,
        0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x38u8, 0xc4u8, 0xc1u8, 0x05u8,
        0x73u8, 0xd7u8, 0x08u8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8,
        0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x00u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8,
        0xc4u8, 0x41u8, 0x25u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x20u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x15u8, 0xdfu8, 0xfeu8, 0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x40u8, 0x05u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0x60u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8,
        0x7eu8, 0x7fu8, 0xb8u8, 0x80u8, 0x05u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ row `y = 3` (`40` instructions, writing `out[15..20]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row3_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x049cu64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0534u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[15 + x],
{
    lemma_keccak_even_row3_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(128u32) == 128i64) by (bit_vector);
    assert(0x80u8 == ((128u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(160u32) == 160i64) by (bit_vector);
    assert(0xa0u8 == ((160u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(352u32) == 352i64) by (bit_vector);
    assert(0x60u8 == ((352u32) & 0xffu32) as u8 && 0x01u8 == (((352u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((352u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((352u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(544u32) == 544i64) by (bit_vector);
    assert(0x20u8 == ((544u32) & 0xffu32) as u8 && 0x02u8 == (((544u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((544u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((544u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(736u32) == 736i64) by (bit_vector);
    assert(0xe0u8 == ((736u32) & 0xffu32) as u8 && 0x02u8 == (((736u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((736u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((736u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 128 + l * 8) as u64) == in_state[l][4] by { assert(((r8_ptr as int) + 128 + l * 8) as u64 == ((r8_ptr as int) + 0 + 4 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x049c, s0.rip, false, 15u8, REG_R8, 128i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x04a5, s0.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x04aa, s0.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 10u8, 15u8, 27u8);
    lemma_decode_vex3_shift_imm(code, 0x04b0, s0.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 37u8);
    lemma_decode_vex3_bin_rr(code, 0x04b6, s0.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 10u8, 10u8, 15u8);
    let s5 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s0, 0x049c, r8_ptr, 128i64, 2u8, 5usize, 9u8, 10u8, 27u8, 37u8, [in_state[0][4], in_state[1][4], in_state[2][4], in_state[3][4]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s5, 0, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 160 + l * 8) as u64) == in_state[l][5] by { assert(((r8_ptr as int) + 160 + l * 8) as u64 == ((r8_ptr as int) + 0 + 5 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 5u8), l) == spec_theta_d(in_state[l], 0) by { assert((5 + 0int) as u8 == 5u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x04bb, s5.rip, false, 15u8, REG_R8, 160i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x04c4, s5.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 5u8);
    lemma_decode_vex3_shift_imm(code, 0x04c8, s5.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 36u8);
    lemma_decode_vex3_shift_imm(code, 0x04ce, s5.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 28u8);
    lemma_decode_vex3_bin_rr(code, 0x04d4, s5.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s10 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s5, 0x04bb, r8_ptr, 160i64, 2u8, 4usize, 5u8, 11u8, 36u8, 28u8, [in_state[0][5], in_state[1][5], in_state[2][5], in_state[3][5]], [spec_theta_d(in_state[0], 0), spec_theta_d(in_state[1], 0), spec_theta_d(in_state[2], 0), spec_theta_d(in_state[3], 0)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s10, 5, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s10.mem, ((r8_ptr as int) + 352 + l * 8) as u64) == in_state[l][11] by { assert(((r8_ptr as int) + 352 + l * 8) as u64 == ((r8_ptr as int) + 0 + 11 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s10.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x04d9, s10.rip, false, 15u8, REG_R8, 352i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x04e2, s10.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x04e6, s10.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 10u8);
    lemma_decode_vex3_shift_imm(code, 0x04ec, s10.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 54u8);
    lemma_decode_vex3_bin_rr(code, 0x04f2, s10.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s15 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 10, s10, 0x04d9, r8_ptr, 352i64, 2u8, 4usize, 6u8, 12u8, 10u8, 54u8, [in_state[0][11], in_state[1][11], in_state[2][11], in_state[3][11]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s10, s15, 10, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 544 + l * 8) as u64) == in_state[l][17] by { assert(((r8_ptr as int) + 544 + l * 8) as u64 == ((r8_ptr as int) + 0 + 17 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s15.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x04f7, s15.rip, false, 15u8, REG_R8, 544i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0500, s15.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x0504, s15.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 15u8);
    lemma_decode_vex3_shift_imm(code, 0x050a, s15.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 49u8);
    lemma_decode_vex3_bin_rr(code, 0x0510, s15.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s20 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 15, s15, 0x04f7, r8_ptr, 544i64, 2u8, 4usize, 7u8, 13u8, 15u8, 49u8, [in_state[0][17], in_state[1][17], in_state[2][17], in_state[3][17]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s15, s20, 15, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s20.mem, ((r8_ptr as int) + 736 + l * 8) as u64) == in_state[l][23] by { assert(((r8_ptr as int) + 736 + l * 8) as u64 == ((r8_ptr as int) + 0 + 23 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0515, s20.rip, false, 15u8, REG_R8, 736i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x051e, s20.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x0523, s20.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 56u8);
    lemma_decode_vex3_shift_imm(code, 0x0529, s20.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 8u8);
    lemma_decode_vex3_bin_rr(code, 0x052f, s20.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s25 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 20, s20, 0x0515, r8_ptr, 736i64, 2u8, 5usize, 8u8, 14u8, 56u8, 8u8, [in_state[0][23], in_state[1][23], in_state[2][23], in_state[3][23]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[15 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        if x == 0 { assert(spec_keccak_rho_offset(4) == 27u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[15]); }
        if x == 1 { assert(spec_keccak_rho_offset(5) == 36u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[16]); }
        if x == 2 { assert(spec_keccak_rho_offset(11) == 10u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[17]); }
        if x == 3 { assert(spec_keccak_rho_offset(17) == 15u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[18]); }
        if x == 4 { assert(spec_keccak_rho_offset(23) == 56u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[19]); }
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row3_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 15 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0534u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[15 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0593u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 1280) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 1280 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[15 + x],
{
    lemma_keccak_even_row3_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1280u32) == 1280i64) by (bit_vector);
    assert(0x00u8 == ((1280u32) & 0xffu32) as u8 && 0x05u8 == (((1280u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1280u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1280u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1312u32) == 1312i64) by (bit_vector);
    assert(0x20u8 == ((1312u32) & 0xffu32) as u8 && 0x05u8 == (((1312u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1312u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1312u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1344u32) == 1344i64) by (bit_vector);
    assert(0x40u8 == ((1344u32) & 0xffu32) as u8 && 0x05u8 == (((1344u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1344u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1344u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1376u32) == 1376i64) by (bit_vector);
    assert(0x60u8 == ((1376u32) & 0xffu32) as u8 && 0x05u8 == (((1376u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1376u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1376u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1408u32) == 1408i64) by (bit_vector);
    assert(0x80u8 == ((1408u32) & 0xffu32) as u8 && 0x05u8 == (((1408u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1408u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1408u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][15] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][16] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][17] by { assert((10 + 2int) as u8 == 12u8); };
    lemma_decode_vex3_bin_rr(code, 0x0534, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    lemma_decode_vex3_bin_rr(code, 0x0539, s0.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x053e, s0.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1280i64, 2u8);
    let s3 = lemma_keccak_chi_store3(code, code_base, exts, idx + 0, s0, 0x0534, r8_ptr, 1280i64, 2u8, 10u8, 11u8, 12u8, [b_pi[0][15], b_pi[1][15], b_pi[2][15], b_pi[3][15]], [b_pi[0][16], b_pi[1][16], b_pi[2][16], b_pi[3][16]], [b_pi[0][17], b_pi[1][17], b_pi[2][17], b_pi[3][17]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s3, 0, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 11u8), l) == b_pi[l][16] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 12u8), l) == b_pi[l][17] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 13u8), l) == b_pi[l][18] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x0547, s3.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x054c, s3.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0551, s3.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1312i64, 2u8);
    let s6 = lemma_keccak_chi_store3(code, code_base, exts, idx + 3, s3, 0x0547, r8_ptr, 1312i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][16], b_pi[1][16], b_pi[2][16], b_pi[3][16]], [b_pi[0][17], b_pi[1][17], b_pi[2][17], b_pi[3][17]], [b_pi[0][18], b_pi[1][18], b_pi[2][18], b_pi[3][18]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s6, 3, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 12u8), l) == b_pi[l][17] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 13u8), l) == b_pi[l][18] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 14u8), l) == b_pi[l][19] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x055a, s6.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x055f, s6.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0564, s6.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1344i64, 2u8);
    let s9 = lemma_keccak_chi_store3(code, code_base, exts, idx + 6, s6, 0x055a, r8_ptr, 1344i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][17], b_pi[1][17], b_pi[2][17], b_pi[3][17]], [b_pi[0][18], b_pi[1][18], b_pi[2][18], b_pi[3][18]], [b_pi[0][19], b_pi[1][19], b_pi[2][19], b_pi[3][19]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s9, 6, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 13u8), l) == b_pi[l][18] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 14u8), l) == b_pi[l][19] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 10u8), l) == b_pi[l][15] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x056d, s9.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x0572, s9.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0577, s9.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1376i64, 2u8);
    let s12 = lemma_keccak_chi_store3(code, code_base, exts, idx + 9, s9, 0x056d, r8_ptr, 1376i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][18], b_pi[1][18], b_pi[2][18], b_pi[3][18]], [b_pi[0][19], b_pi[1][19], b_pi[2][19], b_pi[3][19]], [b_pi[0][15], b_pi[1][15], b_pi[2][15], b_pi[3][15]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s12, 9, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 14u8), l) == b_pi[l][19] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == b_pi[l][15] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == b_pi[l][16] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x0580, s12.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x0585, s12.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x058a, s12.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1408i64, 2u8);
    let s15 = lemma_keccak_chi_store3(code, code_base, exts, idx + 12, s12, 0x0580, r8_ptr, 1408i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][19], b_pi[1][19], b_pi[2][19], b_pi[3][19]], [b_pi[0][15], b_pi[1][15], b_pi[2][15], b_pi[3][15]], [b_pi[0][16], b_pi[1][16], b_pi[2][16], b_pi[3][16]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s15, 12, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1280 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[15 + x] by {
        reveal(spec_keccak_chi);
        if x == 0 { assert(1280 + 0 * 32 == 1280); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1280 + l * 8) as u64) == spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 1280 + l * 8) as u64)); }
        else if x == 1 { assert(1280 + 1 * 32 == 1312); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1312 + l * 8) as u64) == spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 1312 + l * 8) as u64)); }
        else if x == 2 { assert(1280 + 2 * 32 == 1344); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1344 + l * 8) as u64) == spec_read_u64_mem(s9.mem, ((r8_ptr as int) + 1344 + l * 8) as u64)); }
        else if x == 3 { assert(1280 + 3 * 32 == 1376); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1376 + l * 8) as u64) == spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 1376 + l * 8) as u64)); }
        else { assert(1280 + 4 * 32 == 1408); }
    };
    s15
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_even_row3(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x049cu64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0593u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 1280) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 1280 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[15 + x],
{
    let s25 = lemma_keccak_even_row3_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s40 = lemma_keccak_even_row3_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s40, 25, 15);
    s40
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row4_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x0593] == 0xc4u8 && code[0x0594] == 0x41u8 && code[0x0595] == 0x7eu8 && code[0x0596] == 0x6fu8 && code[0x0597] == 0x78u8 && code[0x0598] == 0x40u8,
        code[0x0599] == 0xc5u8 && code[0x059a] == 0x05u8 && code[0x059b] == 0xefu8 && code[0x059c] == 0xffu8,
        code[0x059d] == 0xc4u8 && code[0x059e] == 0xc1u8 && code[0x059f] == 0x2du8 && code[0x05a0] == 0x73u8 && code[0x05a1] == 0xf7u8 && code[0x05a2] == 0x3eu8,
        code[0x05a3] == 0xc4u8 && code[0x05a4] == 0xc1u8 && code[0x05a5] == 0x05u8 && code[0x05a6] == 0x73u8 && code[0x05a7] == 0xd7u8 && code[0x05a8] == 0x02u8,
        code[0x05a9] == 0xc4u8 && code[0x05aa] == 0x41u8 && code[0x05ab] == 0x2du8 && code[0x05ac] == 0xebu8 && code[0x05ad] == 0xd7u8,
        code[0x05ae] == 0xc4u8 && code[0x05af] == 0x41u8 && code[0x05b0] == 0x7eu8 && code[0x05b1] == 0x6fu8 && code[0x05b2] == 0xb8u8 && code[0x05b3] == 0x00u8 && code[0x05b4] == 0x01u8 && code[0x05b5] == 0x00u8 && code[0x05b6] == 0x00u8,
        code[0x05b7] == 0xc4u8 && code[0x05b8] == 0x41u8 && code[0x05b9] == 0x05u8 && code[0x05ba] == 0xefu8 && code[0x05bb] == 0xf8u8,
        code[0x05bc] == 0xc4u8 && code[0x05bd] == 0xc1u8 && code[0x05be] == 0x25u8 && code[0x05bf] == 0x73u8 && code[0x05c0] == 0xf7u8 && code[0x05c1] == 0x37u8,
        code[0x05c2] == 0xc4u8 && code[0x05c3] == 0xc1u8 && code[0x05c4] == 0x05u8 && code[0x05c5] == 0x73u8 && code[0x05c6] == 0xd7u8 && code[0x05c7] == 0x09u8,
        code[0x05c8] == 0xc4u8 && code[0x05c9] == 0x41u8 && code[0x05ca] == 0x25u8 && code[0x05cb] == 0xebu8 && code[0x05cc] == 0xdfu8,
        code[0x05cd] == 0xc4u8 && code[0x05ce] == 0x41u8 && code[0x05cf] == 0x7eu8 && code[0x05d0] == 0x6fu8 && code[0x05d1] == 0xb8u8 && code[0x05d2] == 0xc0u8 && code[0x05d3] == 0x01u8 && code[0x05d4] == 0x00u8 && code[0x05d5] == 0x00u8,
        code[0x05d6] == 0xc4u8 && code[0x05d7] == 0x41u8 && code[0x05d8] == 0x05u8 && code[0x05d9] == 0xefu8 && code[0x05da] == 0xf9u8,
        code[0x05db] == 0xc4u8 && code[0x05dc] == 0xc1u8 && code[0x05dd] == 0x1du8 && code[0x05de] == 0x73u8 && code[0x05df] == 0xf7u8 && code[0x05e0] == 0x27u8,
        code[0x05e1] == 0xc4u8 && code[0x05e2] == 0xc1u8 && code[0x05e3] == 0x05u8 && code[0x05e4] == 0x73u8 && code[0x05e5] == 0xd7u8 && code[0x05e6] == 0x19u8,
        code[0x05e7] == 0xc4u8 && code[0x05e8] == 0x41u8 && code[0x05e9] == 0x1du8 && code[0x05ea] == 0xebu8 && code[0x05eb] == 0xe7u8,
        code[0x05ec] == 0xc4u8 && code[0x05ed] == 0x41u8 && code[0x05ee] == 0x7eu8 && code[0x05ef] == 0x6fu8 && code[0x05f0] == 0xb8u8 && code[0x05f1] == 0xe0u8 && code[0x05f2] == 0x01u8 && code[0x05f3] == 0x00u8 && code[0x05f4] == 0x00u8,
        code[0x05f5] == 0xc5u8 && code[0x05f6] == 0x05u8 && code[0x05f7] == 0xefu8 && code[0x05f8] == 0xfdu8,
        code[0x05f9] == 0xc4u8 && code[0x05fa] == 0xc1u8 && code[0x05fb] == 0x15u8 && code[0x05fc] == 0x73u8 && code[0x05fd] == 0xf7u8 && code[0x05fe] == 0x29u8,
        code[0x05ff] == 0xc4u8 && code[0x0600] == 0xc1u8 && code[0x0601] == 0x05u8 && code[0x0602] == 0x73u8 && code[0x0603] == 0xd7u8 && code[0x0604] == 0x17u8,
        code[0x0605] == 0xc4u8 && code[0x0606] == 0x41u8 && code[0x0607] == 0x15u8 && code[0x0608] == 0xebu8 && code[0x0609] == 0xefu8,
        code[0x060a] == 0xc4u8 && code[0x060b] == 0x41u8 && code[0x060c] == 0x7eu8 && code[0x060d] == 0x6fu8 && code[0x060e] == 0xb8u8 && code[0x060f] == 0xa0u8 && code[0x0610] == 0x02u8 && code[0x0611] == 0x00u8 && code[0x0612] == 0x00u8,
        code[0x0613] == 0xc5u8 && code[0x0614] == 0x05u8 && code[0x0615] == 0xefu8 && code[0x0616] == 0xfeu8,
        code[0x0617] == 0xc4u8 && code[0x0618] == 0xc1u8 && code[0x0619] == 0x0du8 && code[0x061a] == 0x73u8 && code[0x061b] == 0xf7u8 && code[0x061c] == 0x02u8,
        code[0x061d] == 0xc4u8 && code[0x061e] == 0xc1u8 && code[0x061f] == 0x05u8 && code[0x0620] == 0x73u8 && code[0x0621] == 0xd7u8 && code[0x0622] == 0x3eu8,
        code[0x0623] == 0xc4u8 && code[0x0624] == 0x41u8 && code[0x0625] == 0x0du8 && code[0x0626] == 0xebu8 && code[0x0627] == 0xf7u8,
        code[0x0628] == 0xc4u8 && code[0x0629] == 0x41u8 && code[0x062a] == 0x25u8 && code[0x062b] == 0xdfu8 && code[0x062c] == 0xfcu8,
        code[0x062d] == 0xc4u8 && code[0x062e] == 0x41u8 && code[0x062f] == 0x2du8 && code[0x0630] == 0xefu8 && code[0x0631] == 0xffu8,
        code[0x0632] == 0xc4u8 && code[0x0633] == 0x41u8 && code[0x0634] == 0x7eu8 && code[0x0635] == 0x7fu8 && code[0x0636] == 0xb8u8 && code[0x0637] == 0xa0u8 && code[0x0638] == 0x05u8 && code[0x0639] == 0x00u8 && code[0x063a] == 0x00u8,
        code[0x063b] == 0xc4u8 && code[0x063c] == 0x41u8 && code[0x063d] == 0x1du8 && code[0x063e] == 0xdfu8 && code[0x063f] == 0xfdu8,
        code[0x0640] == 0xc4u8 && code[0x0641] == 0x41u8 && code[0x0642] == 0x25u8 && code[0x0643] == 0xefu8 && code[0x0644] == 0xffu8,
        code[0x0645] == 0xc4u8 && code[0x0646] == 0x41u8 && code[0x0647] == 0x7eu8 && code[0x0648] == 0x7fu8 && code[0x0649] == 0xb8u8 && code[0x064a] == 0xc0u8 && code[0x064b] == 0x05u8 && code[0x064c] == 0x00u8 && code[0x064d] == 0x00u8,
        code[0x064e] == 0xc4u8 && code[0x064f] == 0x41u8 && code[0x0650] == 0x15u8 && code[0x0651] == 0xdfu8 && code[0x0652] == 0xfeu8,
        code[0x0653] == 0xc4u8 && code[0x0654] == 0x41u8 && code[0x0655] == 0x1du8 && code[0x0656] == 0xefu8 && code[0x0657] == 0xffu8,
        code[0x0658] == 0xc4u8 && code[0x0659] == 0x41u8 && code[0x065a] == 0x7eu8 && code[0x065b] == 0x7fu8 && code[0x065c] == 0xb8u8 && code[0x065d] == 0xe0u8 && code[0x065e] == 0x05u8 && code[0x065f] == 0x00u8 && code[0x0660] == 0x00u8,
        code[0x0661] == 0xc4u8 && code[0x0662] == 0x41u8 && code[0x0663] == 0x0du8 && code[0x0664] == 0xdfu8 && code[0x0665] == 0xfau8,
        code[0x0666] == 0xc4u8 && code[0x0667] == 0x41u8 && code[0x0668] == 0x15u8 && code[0x0669] == 0xefu8 && code[0x066a] == 0xffu8,
        code[0x066b] == 0xc4u8 && code[0x066c] == 0x41u8 && code[0x066d] == 0x7eu8 && code[0x066e] == 0x7fu8 && code[0x066f] == 0xb8u8 && code[0x0670] == 0x00u8 && code[0x0671] == 0x06u8 && code[0x0672] == 0x00u8 && code[0x0673] == 0x00u8,
        code[0x0674] == 0xc4u8 && code[0x0675] == 0x41u8 && code[0x0676] == 0x2du8 && code[0x0677] == 0xdfu8 && code[0x0678] == 0xfbu8,
        code[0x0679] == 0xc4u8 && code[0x067a] == 0x41u8 && code[0x067b] == 0x0du8 && code[0x067c] == 0xefu8 && code[0x067d] == 0xffu8,
        code[0x067e] == 0xc4u8 && code[0x067f] == 0x41u8 && code[0x0680] == 0x7eu8 && code[0x0681] == 0x7fu8 && code[0x0682] == 0xb8u8 && code[0x0683] == 0x20u8 && code[0x0684] == 0x06u8 && code[0x0685] == 0x00u8 && code[0x0686] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x0593, 0x0687) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0x78u8, 0x40u8, 0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x2du8, 0x73u8, 0xf7u8, 0x3eu8,
        0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x02u8, 0xc4u8, 0x41u8, 0x2du8, 0xebu8, 0xd7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8,
        0x00u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8, 0xf7u8, 0x37u8, 0xc4u8,
        0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x09u8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xc0u8,
        0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8, 0x27u8, 0xc4u8, 0xc1u8,
        0x05u8, 0x73u8, 0xd7u8, 0x19u8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xe0u8, 0x01u8,
        0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfdu8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x29u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8,
        0xd7u8, 0x17u8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xa0u8, 0x02u8, 0x00u8, 0x00u8,
        0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x02u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x3eu8,
        0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8, 0xefu8, 0xffu8, 0xc4u8,
        0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xa0u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8, 0xc4u8, 0x41u8, 0x25u8,
        0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xc0u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x15u8, 0xdfu8, 0xfeu8,
        0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xe0u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x00u8, 0x06u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0x20u8, 0x06u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ row `y = 4` (`40` instructions, writing `out[20..25]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row4_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0593u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0628u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[20 + x],
{
    lemma_keccak_even_row4_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(256u32) == 256i64) by (bit_vector);
    assert(0x00u8 == ((256u32) & 0xffu32) as u8 && 0x01u8 == (((256u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((256u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((256u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(448u32) == 448i64) by (bit_vector);
    assert(0xc0u8 == ((448u32) & 0xffu32) as u8 && 0x01u8 == (((448u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((448u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((448u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(480u32) == 480i64) by (bit_vector);
    assert(0xe0u8 == ((480u32) & 0xffu32) as u8 && 0x01u8 == (((480u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((480u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((480u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(672u32) == 672i64) by (bit_vector);
    assert(0xa0u8 == ((672u32) & 0xffu32) as u8 && 0x02u8 == (((672u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((672u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((672u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 64 + l * 8) as u64) == in_state[l][2] by { assert(((r8_ptr as int) + 64 + l * 8) as u64 == ((r8_ptr as int) + 0 + 2 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0593, s0.rip, false, 15u8, REG_R8, 64i64, 1u8);
    lemma_decode_vex2_bin_rr(code, 0x0599, s0.rip.wrapping_add(6u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x059d, s0.rip.wrapping_add(10u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 10u8, 15u8, 62u8);
    lemma_decode_vex3_shift_imm(code, 0x05a3, s0.rip.wrapping_add(16u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x05a9, s0.rip.wrapping_add(22u64), true, 0xebu8, SimdAluOp::Vpor, 10u8, 10u8, 15u8);
    let s5 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s0, 0x0593, r8_ptr, 64i64, 1u8, 4usize, 7u8, 10u8, 62u8, 2u8, [in_state[0][2], in_state[1][2], in_state[2][2], in_state[3][2]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s5, 0, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 256 + l * 8) as u64) == in_state[l][8] by { assert(((r8_ptr as int) + 256 + l * 8) as u64 == ((r8_ptr as int) + 0 + 8 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x05ae, s5.rip, false, 15u8, REG_R8, 256i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x05b7, s5.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x05bc, s5.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 55u8);
    lemma_decode_vex3_shift_imm(code, 0x05c2, s5.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 9u8);
    lemma_decode_vex3_bin_rr(code, 0x05c8, s5.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s10 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s5, 0x05ae, r8_ptr, 256i64, 2u8, 5usize, 8u8, 11u8, 55u8, 9u8, [in_state[0][8], in_state[1][8], in_state[2][8], in_state[3][8]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s10, 5, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s10.mem, ((r8_ptr as int) + 448 + l * 8) as u64) == in_state[l][14] by { assert(((r8_ptr as int) + 448 + l * 8) as u64 == ((r8_ptr as int) + 0 + 14 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s10.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x05cd, s10.rip, false, 15u8, REG_R8, 448i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x05d6, s10.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x05db, s10.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 39u8);
    lemma_decode_vex3_shift_imm(code, 0x05e1, s10.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 25u8);
    lemma_decode_vex3_bin_rr(code, 0x05e7, s10.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s15 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 10, s10, 0x05cd, r8_ptr, 448i64, 2u8, 5usize, 9u8, 12u8, 39u8, 25u8, [in_state[0][14], in_state[1][14], in_state[2][14], in_state[3][14]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s10, s15, 10, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 480 + l * 8) as u64) == in_state[l][15] by { assert(((r8_ptr as int) + 480 + l * 8) as u64 == ((r8_ptr as int) + 0 + 15 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s15.ymm, 5u8), l) == spec_theta_d(in_state[l], 0) by { assert((5 + 0int) as u8 == 5u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x05ec, s15.rip, false, 15u8, REG_R8, 480i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x05f5, s15.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 5u8);
    lemma_decode_vex3_shift_imm(code, 0x05f9, s15.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 41u8);
    lemma_decode_vex3_shift_imm(code, 0x05ff, s15.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 23u8);
    lemma_decode_vex3_bin_rr(code, 0x0605, s15.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s20 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 15, s15, 0x05ec, r8_ptr, 480i64, 2u8, 4usize, 5u8, 13u8, 41u8, 23u8, [in_state[0][15], in_state[1][15], in_state[2][15], in_state[3][15]], [spec_theta_d(in_state[0], 0), spec_theta_d(in_state[1], 0), spec_theta_d(in_state[2], 0), spec_theta_d(in_state[3], 0)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s15, s20, 15, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s20.mem, ((r8_ptr as int) + 672 + l * 8) as u64) == in_state[l][21] by { assert(((r8_ptr as int) + 672 + l * 8) as u64 == ((r8_ptr as int) + 0 + 21 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x060a, s20.rip, false, 15u8, REG_R8, 672i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0613, s20.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x0617, s20.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 2u8);
    lemma_decode_vex3_shift_imm(code, 0x061d, s20.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 62u8);
    lemma_decode_vex3_bin_rr(code, 0x0623, s20.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s25 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 20, s20, 0x060a, r8_ptr, 672i64, 2u8, 4usize, 6u8, 14u8, 2u8, 62u8, [in_state[0][21], in_state[1][21], in_state[2][21], in_state[3][21]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[20 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        if x == 0 { assert(spec_keccak_rho_offset(2) == 62u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[20]); }
        if x == 1 { assert(spec_keccak_rho_offset(8) == 55u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[21]); }
        if x == 2 { assert(spec_keccak_rho_offset(14) == 39u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[22]); }
        if x == 3 { assert(spec_keccak_rho_offset(15) == 41u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[23]); }
        if x == 4 { assert(spec_keccak_rho_offset(21) == 2u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[24]); }
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_even_row4_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 15 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0628u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[20 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0687u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 1440) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 1440 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[20 + x],
{
    lemma_keccak_even_row4_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1440u32) == 1440i64) by (bit_vector);
    assert(0xa0u8 == ((1440u32) & 0xffu32) as u8 && 0x05u8 == (((1440u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1440u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1440u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1472u32) == 1472i64) by (bit_vector);
    assert(0xc0u8 == ((1472u32) & 0xffu32) as u8 && 0x05u8 == (((1472u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1472u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1472u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1504u32) == 1504i64) by (bit_vector);
    assert(0xe0u8 == ((1504u32) & 0xffu32) as u8 && 0x05u8 == (((1504u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1504u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1504u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1536u32) == 1536i64) by (bit_vector);
    assert(0x00u8 == ((1536u32) & 0xffu32) as u8 && 0x06u8 == (((1536u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1536u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1536u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1568u32) == 1568i64) by (bit_vector);
    assert(0x20u8 == ((1568u32) & 0xffu32) as u8 && 0x06u8 == (((1568u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1568u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1568u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][20] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][21] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][22] by { assert((10 + 2int) as u8 == 12u8); };
    lemma_decode_vex3_bin_rr(code, 0x0628, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    lemma_decode_vex3_bin_rr(code, 0x062d, s0.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0632, s0.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1440i64, 2u8);
    let s3 = lemma_keccak_chi_store3(code, code_base, exts, idx + 0, s0, 0x0628, r8_ptr, 1440i64, 2u8, 10u8, 11u8, 12u8, [b_pi[0][20], b_pi[1][20], b_pi[2][20], b_pi[3][20]], [b_pi[0][21], b_pi[1][21], b_pi[2][21], b_pi[3][21]], [b_pi[0][22], b_pi[1][22], b_pi[2][22], b_pi[3][22]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s3, 0, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 11u8), l) == b_pi[l][21] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 12u8), l) == b_pi[l][22] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 13u8), l) == b_pi[l][23] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x063b, s3.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x0640, s3.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0645, s3.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1472i64, 2u8);
    let s6 = lemma_keccak_chi_store3(code, code_base, exts, idx + 3, s3, 0x063b, r8_ptr, 1472i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][21], b_pi[1][21], b_pi[2][21], b_pi[3][21]], [b_pi[0][22], b_pi[1][22], b_pi[2][22], b_pi[3][22]], [b_pi[0][23], b_pi[1][23], b_pi[2][23], b_pi[3][23]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s6, 3, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 12u8), l) == b_pi[l][22] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 13u8), l) == b_pi[l][23] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 14u8), l) == b_pi[l][24] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x064e, s6.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x0653, s6.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0658, s6.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1504i64, 2u8);
    let s9 = lemma_keccak_chi_store3(code, code_base, exts, idx + 6, s6, 0x064e, r8_ptr, 1504i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][22], b_pi[1][22], b_pi[2][22], b_pi[3][22]], [b_pi[0][23], b_pi[1][23], b_pi[2][23], b_pi[3][23]], [b_pi[0][24], b_pi[1][24], b_pi[2][24], b_pi[3][24]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s9, 6, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 13u8), l) == b_pi[l][23] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 14u8), l) == b_pi[l][24] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 10u8), l) == b_pi[l][20] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x0661, s9.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x0666, s9.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x066b, s9.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1536i64, 2u8);
    let s12 = lemma_keccak_chi_store3(code, code_base, exts, idx + 9, s9, 0x0661, r8_ptr, 1536i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][23], b_pi[1][23], b_pi[2][23], b_pi[3][23]], [b_pi[0][24], b_pi[1][24], b_pi[2][24], b_pi[3][24]], [b_pi[0][20], b_pi[1][20], b_pi[2][20], b_pi[3][20]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s12, 9, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 14u8), l) == b_pi[l][24] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == b_pi[l][20] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == b_pi[l][21] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x0674, s12.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x0679, s12.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x067e, s12.rip.wrapping_add(10u64), true, 15u8, REG_R8, 1568i64, 2u8);
    let s15 = lemma_keccak_chi_store3(code, code_base, exts, idx + 12, s12, 0x0674, r8_ptr, 1568i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][24], b_pi[1][24], b_pi[2][24], b_pi[3][24]], [b_pi[0][20], b_pi[1][20], b_pi[2][20], b_pi[3][20]], [b_pi[0][21], b_pi[1][21], b_pi[2][21], b_pi[3][21]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s15, 12, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1440 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[20 + x] by {
        reveal(spec_keccak_chi);
        if x == 0 { assert(1440 + 0 * 32 == 1440); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1440 + l * 8) as u64) == spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 1440 + l * 8) as u64)); }
        else if x == 1 { assert(1440 + 1 * 32 == 1472); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1472 + l * 8) as u64) == spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 1472 + l * 8) as u64)); }
        else if x == 2 { assert(1440 + 2 * 32 == 1504); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1504 + l * 8) as u64) == spec_read_u64_mem(s9.mem, ((r8_ptr as int) + 1504 + l * 8) as u64)); }
        else if x == 3 { assert(1440 + 3 * 32 == 1536); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1536 + l * 8) as u64) == spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 1536 + l * 8) as u64)); }
        else { assert(1440 + 4 * 32 == 1568); }
    };
    s15
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_even_row4(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0593u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 0 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0687u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 1440) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 1440 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[20 + x],
{
    let s25 = lemma_keccak_even_row4_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s40 = lemma_keccak_even_row4_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s40, 25, 15);
    s40
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_theta_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x0687] == 0xc4u8 && code[0x0688] == 0xc1u8 && code[0x0689] == 0x7eu8 && code[0x068a] == 0x6fu8 && code[0x068b] == 0x80u8 && code[0x068c] == 0x20u8 && code[0x068d] == 0x03u8 && code[0x068e] == 0x00u8 && code[0x068f] == 0x00u8,
        code[0x0690] == 0xc4u8 && code[0x0691] == 0xc1u8 && code[0x0692] == 0x7du8 && code[0x0693] == 0xefu8 && code[0x0694] == 0x80u8 && code[0x0695] == 0xc0u8 && code[0x0696] == 0x03u8 && code[0x0697] == 0x00u8 && code[0x0698] == 0x00u8,
        code[0x0699] == 0xc4u8 && code[0x069a] == 0xc1u8 && code[0x069b] == 0x7du8 && code[0x069c] == 0xefu8 && code[0x069d] == 0x80u8 && code[0x069e] == 0x60u8 && code[0x069f] == 0x04u8 && code[0x06a0] == 0x00u8 && code[0x06a1] == 0x00u8,
        code[0x06a2] == 0xc4u8 && code[0x06a3] == 0xc1u8 && code[0x06a4] == 0x7du8 && code[0x06a5] == 0xefu8 && code[0x06a6] == 0x80u8 && code[0x06a7] == 0x00u8 && code[0x06a8] == 0x05u8 && code[0x06a9] == 0x00u8 && code[0x06aa] == 0x00u8,
        code[0x06ab] == 0xc4u8 && code[0x06ac] == 0xc1u8 && code[0x06ad] == 0x7du8 && code[0x06ae] == 0xefu8 && code[0x06af] == 0x80u8 && code[0x06b0] == 0xa0u8 && code[0x06b1] == 0x05u8 && code[0x06b2] == 0x00u8 && code[0x06b3] == 0x00u8,
        code[0x06b4] == 0xc4u8 && code[0x06b5] == 0xc1u8 && code[0x06b6] == 0x7eu8 && code[0x06b7] == 0x6fu8 && code[0x06b8] == 0x88u8 && code[0x06b9] == 0x40u8 && code[0x06ba] == 0x03u8 && code[0x06bb] == 0x00u8 && code[0x06bc] == 0x00u8,
        code[0x06bd] == 0xc4u8 && code[0x06be] == 0xc1u8 && code[0x06bf] == 0x75u8 && code[0x06c0] == 0xefu8 && code[0x06c1] == 0x88u8 && code[0x06c2] == 0xe0u8 && code[0x06c3] == 0x03u8 && code[0x06c4] == 0x00u8 && code[0x06c5] == 0x00u8,
        code[0x06c6] == 0xc4u8 && code[0x06c7] == 0xc1u8 && code[0x06c8] == 0x75u8 && code[0x06c9] == 0xefu8 && code[0x06ca] == 0x88u8 && code[0x06cb] == 0x80u8 && code[0x06cc] == 0x04u8 && code[0x06cd] == 0x00u8 && code[0x06ce] == 0x00u8,
        code[0x06cf] == 0xc4u8 && code[0x06d0] == 0xc1u8 && code[0x06d1] == 0x75u8 && code[0x06d2] == 0xefu8 && code[0x06d3] == 0x88u8 && code[0x06d4] == 0x20u8 && code[0x06d5] == 0x05u8 && code[0x06d6] == 0x00u8 && code[0x06d7] == 0x00u8,
        code[0x06d8] == 0xc4u8 && code[0x06d9] == 0xc1u8 && code[0x06da] == 0x75u8 && code[0x06db] == 0xefu8 && code[0x06dc] == 0x88u8 && code[0x06dd] == 0xc0u8 && code[0x06de] == 0x05u8 && code[0x06df] == 0x00u8 && code[0x06e0] == 0x00u8,
        code[0x06e1] == 0xc4u8 && code[0x06e2] == 0xc1u8 && code[0x06e3] == 0x7eu8 && code[0x06e4] == 0x6fu8 && code[0x06e5] == 0x90u8 && code[0x06e6] == 0x60u8 && code[0x06e7] == 0x03u8 && code[0x06e8] == 0x00u8 && code[0x06e9] == 0x00u8,
        code[0x06ea] == 0xc4u8 && code[0x06eb] == 0xc1u8 && code[0x06ec] == 0x6du8 && code[0x06ed] == 0xefu8 && code[0x06ee] == 0x90u8 && code[0x06ef] == 0x00u8 && code[0x06f0] == 0x04u8 && code[0x06f1] == 0x00u8 && code[0x06f2] == 0x00u8,
        code[0x06f3] == 0xc4u8 && code[0x06f4] == 0xc1u8 && code[0x06f5] == 0x6du8 && code[0x06f6] == 0xefu8 && code[0x06f7] == 0x90u8 && code[0x06f8] == 0xa0u8 && code[0x06f9] == 0x04u8 && code[0x06fa] == 0x00u8 && code[0x06fb] == 0x00u8,
        code[0x06fc] == 0xc4u8 && code[0x06fd] == 0xc1u8 && code[0x06fe] == 0x6du8 && code[0x06ff] == 0xefu8 && code[0x0700] == 0x90u8 && code[0x0701] == 0x40u8 && code[0x0702] == 0x05u8 && code[0x0703] == 0x00u8 && code[0x0704] == 0x00u8,
        code[0x0705] == 0xc4u8 && code[0x0706] == 0xc1u8 && code[0x0707] == 0x6du8 && code[0x0708] == 0xefu8 && code[0x0709] == 0x90u8 && code[0x070a] == 0xe0u8 && code[0x070b] == 0x05u8 && code[0x070c] == 0x00u8 && code[0x070d] == 0x00u8,
        code[0x070e] == 0xc4u8 && code[0x070f] == 0xc1u8 && code[0x0710] == 0x7eu8 && code[0x0711] == 0x6fu8 && code[0x0712] == 0x98u8 && code[0x0713] == 0x80u8 && code[0x0714] == 0x03u8 && code[0x0715] == 0x00u8 && code[0x0716] == 0x00u8,
        code[0x0717] == 0xc4u8 && code[0x0718] == 0xc1u8 && code[0x0719] == 0x65u8 && code[0x071a] == 0xefu8 && code[0x071b] == 0x98u8 && code[0x071c] == 0x20u8 && code[0x071d] == 0x04u8 && code[0x071e] == 0x00u8 && code[0x071f] == 0x00u8,
        code[0x0720] == 0xc4u8 && code[0x0721] == 0xc1u8 && code[0x0722] == 0x65u8 && code[0x0723] == 0xefu8 && code[0x0724] == 0x98u8 && code[0x0725] == 0xc0u8 && code[0x0726] == 0x04u8 && code[0x0727] == 0x00u8 && code[0x0728] == 0x00u8,
        code[0x0729] == 0xc4u8 && code[0x072a] == 0xc1u8 && code[0x072b] == 0x65u8 && code[0x072c] == 0xefu8 && code[0x072d] == 0x98u8 && code[0x072e] == 0x60u8 && code[0x072f] == 0x05u8 && code[0x0730] == 0x00u8 && code[0x0731] == 0x00u8,
        code[0x0732] == 0xc4u8 && code[0x0733] == 0xc1u8 && code[0x0734] == 0x65u8 && code[0x0735] == 0xefu8 && code[0x0736] == 0x98u8 && code[0x0737] == 0x00u8 && code[0x0738] == 0x06u8 && code[0x0739] == 0x00u8 && code[0x073a] == 0x00u8,
        code[0x073b] == 0xc4u8 && code[0x073c] == 0xc1u8 && code[0x073d] == 0x7eu8 && code[0x073e] == 0x6fu8 && code[0x073f] == 0xa0u8 && code[0x0740] == 0xa0u8 && code[0x0741] == 0x03u8 && code[0x0742] == 0x00u8 && code[0x0743] == 0x00u8,
        code[0x0744] == 0xc4u8 && code[0x0745] == 0xc1u8 && code[0x0746] == 0x5du8 && code[0x0747] == 0xefu8 && code[0x0748] == 0xa0u8 && code[0x0749] == 0x40u8 && code[0x074a] == 0x04u8 && code[0x074b] == 0x00u8 && code[0x074c] == 0x00u8,
        code[0x074d] == 0xc4u8 && code[0x074e] == 0xc1u8 && code[0x074f] == 0x5du8 && code[0x0750] == 0xefu8 && code[0x0751] == 0xa0u8 && code[0x0752] == 0xe0u8 && code[0x0753] == 0x04u8 && code[0x0754] == 0x00u8 && code[0x0755] == 0x00u8,
        code[0x0756] == 0xc4u8 && code[0x0757] == 0xc1u8 && code[0x0758] == 0x5du8 && code[0x0759] == 0xefu8 && code[0x075a] == 0xa0u8 && code[0x075b] == 0x80u8 && code[0x075c] == 0x05u8 && code[0x075d] == 0x00u8 && code[0x075e] == 0x00u8,
        code[0x075f] == 0xc4u8 && code[0x0760] == 0xc1u8 && code[0x0761] == 0x5du8 && code[0x0762] == 0xefu8 && code[0x0763] == 0xa0u8 && code[0x0764] == 0x20u8 && code[0x0765] == 0x06u8 && code[0x0766] == 0x00u8 && code[0x0767] == 0x00u8,
        code[0x0768] == 0xc5u8 && code[0x0769] == 0x8du8 && code[0x076a] == 0x73u8 && code[0x076b] == 0xf1u8 && code[0x076c] == 0x01u8,
        code[0x076d] == 0xc5u8 && code[0x076e] == 0x85u8 && code[0x076f] == 0x73u8 && code[0x0770] == 0xd1u8 && code[0x0771] == 0x3fu8,
        code[0x0772] == 0xc4u8 && code[0x0773] == 0x41u8 && code[0x0774] == 0x0du8 && code[0x0775] == 0xebu8 && code[0x0776] == 0xf7u8,
        code[0x0777] == 0xc5u8 && code[0x0778] == 0x8du8 && code[0x0779] == 0xefu8 && code[0x077a] == 0xecu8,
        code[0x077b] == 0xc5u8 && code[0x077c] == 0x8du8 && code[0x077d] == 0x73u8 && code[0x077e] == 0xf2u8 && code[0x077f] == 0x01u8,
        code[0x0780] == 0xc5u8 && code[0x0781] == 0x85u8 && code[0x0782] == 0x73u8 && code[0x0783] == 0xd2u8 && code[0x0784] == 0x3fu8,
        code[0x0785] == 0xc4u8 && code[0x0786] == 0x41u8 && code[0x0787] == 0x0du8 && code[0x0788] == 0xebu8 && code[0x0789] == 0xf7u8,
        code[0x078a] == 0xc5u8 && code[0x078b] == 0x8du8 && code[0x078c] == 0xefu8 && code[0x078d] == 0xf0u8,
        code[0x078e] == 0xc5u8 && code[0x078f] == 0x8du8 && code[0x0790] == 0x73u8 && code[0x0791] == 0xf3u8 && code[0x0792] == 0x01u8,
        code[0x0793] == 0xc5u8 && code[0x0794] == 0x85u8 && code[0x0795] == 0x73u8 && code[0x0796] == 0xd3u8 && code[0x0797] == 0x3fu8,
        code[0x0798] == 0xc4u8 && code[0x0799] == 0x41u8 && code[0x079a] == 0x0du8 && code[0x079b] == 0xebu8 && code[0x079c] == 0xf7u8,
        code[0x079d] == 0xc5u8 && code[0x079e] == 0x8du8 && code[0x079f] == 0xefu8 && code[0x07a0] == 0xf9u8,
        code[0x07a1] == 0xc5u8 && code[0x07a2] == 0x8du8 && code[0x07a3] == 0x73u8 && code[0x07a4] == 0xf4u8 && code[0x07a5] == 0x01u8,
        code[0x07a6] == 0xc5u8 && code[0x07a7] == 0x85u8 && code[0x07a8] == 0x73u8 && code[0x07a9] == 0xd4u8 && code[0x07aa] == 0x3fu8,
        code[0x07ab] == 0xc4u8 && code[0x07ac] == 0x41u8 && code[0x07ad] == 0x0du8 && code[0x07ae] == 0xebu8 && code[0x07af] == 0xf7u8,
        code[0x07b0] == 0xc5u8 && code[0x07b1] == 0x0du8 && code[0x07b2] == 0xefu8 && code[0x07b3] == 0xc2u8,
        code[0x07b4] == 0xc5u8 && code[0x07b5] == 0x8du8 && code[0x07b6] == 0x73u8 && code[0x07b7] == 0xf0u8 && code[0x07b8] == 0x01u8,
        code[0x07b9] == 0xc5u8 && code[0x07ba] == 0x85u8 && code[0x07bb] == 0x73u8 && code[0x07bc] == 0xd0u8 && code[0x07bd] == 0x3fu8,
        code[0x07be] == 0xc4u8 && code[0x07bf] == 0x41u8 && code[0x07c0] == 0x0du8 && code[0x07c1] == 0xebu8 && code[0x07c2] == 0xf7u8,
        code[0x07c3] == 0xc5u8 && code[0x07c4] == 0x0du8 && code[0x07c5] == 0xefu8 && code[0x07c6] == 0xcbu8,
{
    assert(code.len() == 3417 && code.subrange(0x0687, 0x07c7) =~= seq![
        0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x80u8, 0x20u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7du8, 0xefu8, 0x80u8, 0xc0u8, 0x03u8,
        0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7du8, 0xefu8, 0x80u8, 0x60u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7du8, 0xefu8, 0x80u8,
        0x00u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7du8, 0xefu8, 0x80u8, 0xa0u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7eu8,
        0x6fu8, 0x88u8, 0x40u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x75u8, 0xefu8, 0x88u8, 0xe0u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8,
        0xc1u8, 0x75u8, 0xefu8, 0x88u8, 0x80u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x75u8, 0xefu8, 0x88u8, 0x20u8, 0x05u8, 0x00u8,
        0x00u8, 0xc4u8, 0xc1u8, 0x75u8, 0xefu8, 0x88u8, 0xc0u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x90u8, 0x60u8,
        0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x6du8, 0xefu8, 0x90u8, 0x00u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x6du8, 0xefu8,
        0x90u8, 0xa0u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x6du8, 0xefu8, 0x90u8, 0x40u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8,
        0x6du8, 0xefu8, 0x90u8, 0xe0u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0x98u8, 0x80u8, 0x03u8, 0x00u8, 0x00u8,
        0xc4u8, 0xc1u8, 0x65u8, 0xefu8, 0x98u8, 0x20u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x65u8, 0xefu8, 0x98u8, 0xc0u8, 0x04u8,
        0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x65u8, 0xefu8, 0x98u8, 0x60u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x65u8, 0xefu8, 0x98u8,
        0x00u8, 0x06u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x7eu8, 0x6fu8, 0xa0u8, 0xa0u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x5du8,
        0xefu8, 0xa0u8, 0x40u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x5du8, 0xefu8, 0xa0u8, 0xe0u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8,
        0xc1u8, 0x5du8, 0xefu8, 0xa0u8, 0x80u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0xc1u8, 0x5du8, 0xefu8, 0xa0u8, 0x20u8, 0x06u8, 0x00u8,
        0x00u8, 0xc5u8, 0x8du8, 0x73u8, 0xf1u8, 0x01u8, 0xc5u8, 0x85u8, 0x73u8, 0xd1u8, 0x3fu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8,
        0xc5u8, 0x8du8, 0xefu8, 0xecu8, 0xc5u8, 0x8du8, 0x73u8, 0xf2u8, 0x01u8, 0xc5u8, 0x85u8, 0x73u8, 0xd2u8, 0x3fu8, 0xc4u8, 0x41u8,
        0x0du8, 0xebu8, 0xf7u8, 0xc5u8, 0x8du8, 0xefu8, 0xf0u8, 0xc5u8, 0x8du8, 0x73u8, 0xf3u8, 0x01u8, 0xc5u8, 0x85u8, 0x73u8, 0xd3u8,
        0x3fu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc5u8, 0x8du8, 0xefu8, 0xf9u8, 0xc5u8, 0x8du8, 0x73u8, 0xf4u8, 0x01u8, 0xc5u8,
        0x85u8, 0x73u8, 0xd4u8, 0x3fu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc5u8, 0x0du8, 0xefu8, 0xc2u8, 0xc5u8, 0x8du8, 0x73u8,
        0xf0u8, 0x01u8, 0xc5u8, 0x85u8, 0x73u8, 0xd0u8, 0x3fu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc5u8, 0x0du8, 0xefu8, 0xcbu8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak θ step (`45` instructions, computing `D[0..4]` in `ymm5..ymm9`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_theta_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0687u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0768u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, x as u8), l) == spec_theta_c(in_state[l], x),
{
    lemma_keccak_odd_theta_code(code);
    assert(0xc1u8 == (((if false { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(800u32) == 800i64) by (bit_vector);
    assert(0x20u8 == ((800u32) & 0xffu32) as u8 && 0x03u8 == (((800u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((800u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((800u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0687, s0.rip, false, 0u8, REG_R8, 800i64, 2u8);
    lemma_eval_addr_r8_disp(s0, 800i64, s0.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s0, r8_ptr, 1600, ((r8_ptr as int) + 800) as u64, 32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 0) as int], s0, 9usize, true, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 800i64, rip_rel: false }, ((r8_ptr as int) + 800) as u64);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    assert(spec_sext_u32_to_i64(960u32) == 960i64) by (bit_vector);
    assert(0xc0u8 == ((960u32) & 0xffu32) as u8 && 0x03u8 == (((960u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((960u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((960u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x7du8 == (((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0690, s1.rip, 0u8, 0u8, REG_R8, 960u32);
    lemma_eval_addr_r8_disp(s1, 960i64, s1.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s1, r8_ptr, 1600, ((r8_ptr as int) + 960) as u64, 32);
    let s2 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 1) as int], s1, 9usize, SimdAluOp::Vpxor, 0u8, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 960i64, rip_rel: false }, ((r8_ptr as int) + 960) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(spec_sext_u32_to_i64(1120u32) == 1120i64) by (bit_vector);
    assert(0x60u8 == ((1120u32) & 0xffu32) as u8 && 0x04u8 == (((1120u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1120u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1120u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0699, s2.rip, 0u8, 0u8, REG_R8, 1120u32);
    lemma_eval_addr_r8_disp(s2, 1120i64, s2.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s2, r8_ptr, 1600, ((r8_ptr as int) + 1120) as u64, 32);
    let s3 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 2) as int], s2, 9usize, SimdAluOp::Vpxor, 0u8, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 1120i64, rip_rel: false }, ((r8_ptr as int) + 1120) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert(spec_sext_u32_to_i64(1280u32) == 1280i64) by (bit_vector);
    assert(0x00u8 == ((1280u32) & 0xffu32) as u8 && 0x05u8 == (((1280u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1280u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1280u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06a2, s3.rip, 0u8, 0u8, REG_R8, 1280u32);
    lemma_eval_addr_r8_disp(s3, 1280i64, s3.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s3, r8_ptr, 1600, ((r8_ptr as int) + 1280) as u64, 32);
    let s4 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 3) as int], s3, 9usize, SimdAluOp::Vpxor, 0u8, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 1280i64, rip_rel: false }, ((r8_ptr as int) + 1280) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    assert(spec_sext_u32_to_i64(1440u32) == 1440i64) by (bit_vector);
    assert(0xa0u8 == ((1440u32) & 0xffu32) as u8 && 0x05u8 == (((1440u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1440u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1440u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06ab, s4.rip, 0u8, 0u8, REG_R8, 1440u32);
    lemma_eval_addr_r8_disp(s4, 1440i64, s4.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s4, r8_ptr, 1600, ((r8_ptr as int) + 1440) as u64, 32);
    let s5 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 4) as int], s4, 9usize, SimdAluOp::Vpxor, 0u8, 0u8, MemAddr { base: Some(REG_R8), index: None, disp: 1440i64, rip_rel: false }, ((r8_ptr as int) + 1440) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    assert(spec_sext_u32_to_i64(832u32) == 832i64) by (bit_vector);
    assert(0x40u8 == ((832u32) & 0xffu32) as u8 && 0x03u8 == (((832u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((832u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((832u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x06b4, s5.rip, false, 1u8, REG_R8, 832i64, 2u8);
    lemma_eval_addr_r8_disp(s5, 832i64, s5.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s5, r8_ptr, 1600, ((r8_ptr as int) + 832) as u64, 32);
    let s6 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 5) as int], s5, 9usize, true, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 832i64, rip_rel: false }, ((r8_ptr as int) + 832) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    assert(spec_sext_u32_to_i64(992u32) == 992i64) by (bit_vector);
    assert(0xe0u8 == ((992u32) & 0xffu32) as u8 && 0x03u8 == (((992u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((992u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((992u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x75u8 == (((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06bd, s6.rip, 1u8, 1u8, REG_R8, 992u32);
    lemma_eval_addr_r8_disp(s6, 992i64, s6.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s6, r8_ptr, 1600, ((r8_ptr as int) + 992) as u64, 32);
    let s7 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 6) as int], s6, 9usize, SimdAluOp::Vpxor, 1u8, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 992i64, rip_rel: false }, ((r8_ptr as int) + 992) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    assert(spec_sext_u32_to_i64(1152u32) == 1152i64) by (bit_vector);
    assert(0x80u8 == ((1152u32) & 0xffu32) as u8 && 0x04u8 == (((1152u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1152u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1152u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06c6, s7.rip, 1u8, 1u8, REG_R8, 1152u32);
    lemma_eval_addr_r8_disp(s7, 1152i64, s7.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s7, r8_ptr, 1600, ((r8_ptr as int) + 1152) as u64, 32);
    let s8 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 7) as int], s7, 9usize, SimdAluOp::Vpxor, 1u8, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 1152i64, rip_rel: false }, ((r8_ptr as int) + 1152) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    assert(spec_sext_u32_to_i64(1312u32) == 1312i64) by (bit_vector);
    assert(0x20u8 == ((1312u32) & 0xffu32) as u8 && 0x05u8 == (((1312u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1312u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1312u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06cf, s8.rip, 1u8, 1u8, REG_R8, 1312u32);
    lemma_eval_addr_r8_disp(s8, 1312i64, s8.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s8, r8_ptr, 1600, ((r8_ptr as int) + 1312) as u64, 32);
    let s9 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 8) as int], s8, 9usize, SimdAluOp::Vpxor, 1u8, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 1312i64, rip_rel: false }, ((r8_ptr as int) + 1312) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    assert(spec_sext_u32_to_i64(1472u32) == 1472i64) by (bit_vector);
    assert(0xc0u8 == ((1472u32) & 0xffu32) as u8 && 0x05u8 == (((1472u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1472u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1472u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06d8, s9.rip, 1u8, 1u8, REG_R8, 1472u32);
    lemma_eval_addr_r8_disp(s9, 1472i64, s9.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s9, r8_ptr, 1600, ((r8_ptr as int) + 1472) as u64, 32);
    let s10 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 9) as int], s9, 9usize, SimdAluOp::Vpxor, 1u8, 1u8, MemAddr { base: Some(REG_R8), index: None, disp: 1472i64, rip_rel: false }, ((r8_ptr as int) + 1472) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    assert(spec_sext_u32_to_i64(864u32) == 864i64) by (bit_vector);
    assert(0x60u8 == ((864u32) & 0xffu32) as u8 && 0x03u8 == (((864u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((864u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((864u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x06e1, s10.rip, false, 2u8, REG_R8, 864i64, 2u8);
    lemma_eval_addr_r8_disp(s10, 864i64, s10.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s10, r8_ptr, 1600, ((r8_ptr as int) + 864) as u64, 32);
    let s11 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 10) as int], s10, 9usize, true, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 864i64, rip_rel: false }, ((r8_ptr as int) + 864) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    assert(spec_sext_u32_to_i64(1024u32) == 1024i64) by (bit_vector);
    assert(0x00u8 == ((1024u32) & 0xffu32) as u8 && 0x04u8 == (((1024u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1024u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1024u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x6du8 == (((2u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06ea, s11.rip, 2u8, 2u8, REG_R8, 1024u32);
    lemma_eval_addr_r8_disp(s11, 1024i64, s11.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s11, r8_ptr, 1600, ((r8_ptr as int) + 1024) as u64, 32);
    let s12 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 11) as int], s11, 9usize, SimdAluOp::Vpxor, 2u8, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 1024i64, rip_rel: false }, ((r8_ptr as int) + 1024) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);
    assert(spec_sext_u32_to_i64(1184u32) == 1184i64) by (bit_vector);
    assert(0xa0u8 == ((1184u32) & 0xffu32) as u8 && 0x04u8 == (((1184u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1184u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1184u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06f3, s12.rip, 2u8, 2u8, REG_R8, 1184u32);
    lemma_eval_addr_r8_disp(s12, 1184i64, s12.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s12, r8_ptr, 1600, ((r8_ptr as int) + 1184) as u64, 32);
    let s13 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 12) as int], s12, 9usize, SimdAluOp::Vpxor, 2u8, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 1184i64, rip_rel: false }, ((r8_ptr as int) + 1184) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s12, s13, 12);
    assert(spec_sext_u32_to_i64(1344u32) == 1344i64) by (bit_vector);
    assert(0x40u8 == ((1344u32) & 0xffu32) as u8 && 0x05u8 == (((1344u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1344u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1344u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x06fc, s13.rip, 2u8, 2u8, REG_R8, 1344u32);
    lemma_eval_addr_r8_disp(s13, 1344i64, s13.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s13, r8_ptr, 1600, ((r8_ptr as int) + 1344) as u64, 32);
    let s14 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 13) as int], s13, 9usize, SimdAluOp::Vpxor, 2u8, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 1344i64, rip_rel: false }, ((r8_ptr as int) + 1344) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s13, s14, 13);
    assert(spec_sext_u32_to_i64(1504u32) == 1504i64) by (bit_vector);
    assert(0xe0u8 == ((1504u32) & 0xffu32) as u8 && 0x05u8 == (((1504u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1504u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1504u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0705, s14.rip, 2u8, 2u8, REG_R8, 1504u32);
    lemma_eval_addr_r8_disp(s14, 1504i64, s14.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s14, r8_ptr, 1600, ((r8_ptr as int) + 1504) as u64, 32);
    let s15 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 14) as int], s14, 9usize, SimdAluOp::Vpxor, 2u8, 2u8, MemAddr { base: Some(REG_R8), index: None, disp: 1504i64, rip_rel: false }, ((r8_ptr as int) + 1504) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s14, s15, 14);
    assert(spec_sext_u32_to_i64(896u32) == 896i64) by (bit_vector);
    assert(0x80u8 == ((896u32) & 0xffu32) as u8 && 0x03u8 == (((896u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((896u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((896u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x070e, s15.rip, false, 3u8, REG_R8, 896i64, 2u8);
    lemma_eval_addr_r8_disp(s15, 896i64, s15.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s15, r8_ptr, 1600, ((r8_ptr as int) + 896) as u64, 32);
    let s16 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 15) as int], s15, 9usize, true, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 896i64, rip_rel: false }, ((r8_ptr as int) + 896) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s15, s16, 15);
    assert(spec_sext_u32_to_i64(1056u32) == 1056i64) by (bit_vector);
    assert(0x20u8 == ((1056u32) & 0xffu32) as u8 && 0x04u8 == (((1056u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1056u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1056u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x65u8 == (((3u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0717, s16.rip, 3u8, 3u8, REG_R8, 1056u32);
    lemma_eval_addr_r8_disp(s16, 1056i64, s16.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s16, r8_ptr, 1600, ((r8_ptr as int) + 1056) as u64, 32);
    let s17 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 16) as int], s16, 9usize, SimdAluOp::Vpxor, 3u8, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 1056i64, rip_rel: false }, ((r8_ptr as int) + 1056) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s16, s17, 16);
    assert(spec_sext_u32_to_i64(1216u32) == 1216i64) by (bit_vector);
    assert(0xc0u8 == ((1216u32) & 0xffu32) as u8 && 0x04u8 == (((1216u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1216u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1216u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0720, s17.rip, 3u8, 3u8, REG_R8, 1216u32);
    lemma_eval_addr_r8_disp(s17, 1216i64, s17.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s17, r8_ptr, 1600, ((r8_ptr as int) + 1216) as u64, 32);
    let s18 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 17) as int], s17, 9usize, SimdAluOp::Vpxor, 3u8, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 1216i64, rip_rel: false }, ((r8_ptr as int) + 1216) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s17, s18, 17);
    assert(spec_sext_u32_to_i64(1376u32) == 1376i64) by (bit_vector);
    assert(0x60u8 == ((1376u32) & 0xffu32) as u8 && 0x05u8 == (((1376u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1376u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1376u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0729, s18.rip, 3u8, 3u8, REG_R8, 1376u32);
    lemma_eval_addr_r8_disp(s18, 1376i64, s18.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s18, r8_ptr, 1600, ((r8_ptr as int) + 1376) as u64, 32);
    let s19 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 18) as int], s18, 9usize, SimdAluOp::Vpxor, 3u8, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 1376i64, rip_rel: false }, ((r8_ptr as int) + 1376) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s18, s19, 18);
    assert(spec_sext_u32_to_i64(1536u32) == 1536i64) by (bit_vector);
    assert(0x00u8 == ((1536u32) & 0xffu32) as u8 && 0x06u8 == (((1536u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1536u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1536u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0732, s19.rip, 3u8, 3u8, REG_R8, 1536u32);
    lemma_eval_addr_r8_disp(s19, 1536i64, s19.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s19, r8_ptr, 1600, ((r8_ptr as int) + 1536) as u64, 32);
    let s20 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 19) as int], s19, 9usize, SimdAluOp::Vpxor, 3u8, 3u8, MemAddr { base: Some(REG_R8), index: None, disp: 1536i64, rip_rel: false }, ((r8_ptr as int) + 1536) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s19, s20, 19);
    assert(spec_sext_u32_to_i64(928u32) == 928i64) by (bit_vector);
    assert(0xa0u8 == ((928u32) & 0xffu32) as u8 && 0x03u8 == (((928u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((928u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((928u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x073b, s20.rip, false, 4u8, REG_R8, 928i64, 2u8);
    lemma_eval_addr_r8_disp(s20, 928i64, s20.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s20, r8_ptr, 1600, ((r8_ptr as int) + 928) as u64, 32);
    let s21 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 20) as int], s20, 9usize, true, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 928i64, rip_rel: false }, ((r8_ptr as int) + 928) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s20, s21, 20);
    assert(spec_sext_u32_to_i64(1088u32) == 1088i64) by (bit_vector);
    assert(0x40u8 == ((1088u32) & 0xffu32) as u8 && 0x04u8 == (((1088u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1088u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1088u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x5du8 == (((4u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0744, s21.rip, 4u8, 4u8, REG_R8, 1088u32);
    lemma_eval_addr_r8_disp(s21, 1088i64, s21.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s21, r8_ptr, 1600, ((r8_ptr as int) + 1088) as u64, 32);
    let s22 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 21) as int], s21, 9usize, SimdAluOp::Vpxor, 4u8, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 1088i64, rip_rel: false }, ((r8_ptr as int) + 1088) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s21, s22, 21);
    assert(spec_sext_u32_to_i64(1248u32) == 1248i64) by (bit_vector);
    assert(0xe0u8 == ((1248u32) & 0xffu32) as u8 && 0x04u8 == (((1248u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1248u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1248u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x074d, s22.rip, 4u8, 4u8, REG_R8, 1248u32);
    lemma_eval_addr_r8_disp(s22, 1248i64, s22.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s22, r8_ptr, 1600, ((r8_ptr as int) + 1248) as u64, 32);
    let s23 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 22) as int], s22, 9usize, SimdAluOp::Vpxor, 4u8, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 1248i64, rip_rel: false }, ((r8_ptr as int) + 1248) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s22, s23, 22);
    assert(spec_sext_u32_to_i64(1408u32) == 1408i64) by (bit_vector);
    assert(0x80u8 == ((1408u32) & 0xffu32) as u8 && 0x05u8 == (((1408u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1408u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1408u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x0756, s23.rip, 4u8, 4u8, REG_R8, 1408u32);
    lemma_eval_addr_r8_disp(s23, 1408i64, s23.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s23, r8_ptr, 1600, ((r8_ptr as int) + 1408) as u64, 32);
    let s24 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 23) as int], s23, 9usize, SimdAluOp::Vpxor, 4u8, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 1408i64, rip_rel: false }, ((r8_ptr as int) + 1408) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s23, s24, 23);
    assert(spec_sext_u32_to_i64(1568u32) == 1568i64) by (bit_vector);
    assert(0x20u8 == ((1568u32) & 0xffu32) as u8 && 0x06u8 == (((1568u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1568u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1568u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_vex3_vpxor_rm_disp32(code, 0x075f, s24.rip, 4u8, 4u8, REG_R8, 1568u32);
    lemma_eval_addr_r8_disp(s24, 1568i64, s24.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s24, r8_ptr, 1600, ((r8_ptr as int) + 1568) as u64, 32);
    let s25 = lemma_step_simd_bin_rm(code, code_base, exts[(idx + 24) as int], s24, 9usize, SimdAluOp::Vpxor, 4u8, 4u8, MemAddr { base: Some(REG_R8), index: None, disp: 1568i64, rip_rel: false }, ((r8_ptr as int) + 1568) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s24, s25, 24);
    assert forall|l: int| 0 <= l < 4 implies (
        spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 0u8), l) == spec_theta_c(in_state[l], 0)
        && spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 1u8), l) == spec_theta_c(in_state[l], 1)
        && spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 2u8), l) == spec_theta_c(in_state[l], 2)
        && spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 3u8), l) == spec_theta_c(in_state[l], 3)
        && spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 4u8), l) == spec_theta_c(in_state[l], 4)
    ) by {
        lemma_ymm_u64_load_lane(s1.mem, ((r8_ptr as int) + 800) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + l * 8) as u64) == in_state[l][0]) by { assert(((r8_ptr as int) + 800 + l * 8) as u64 == ((r8_ptr as int) + 800 + 0 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s1.ymm, 0u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 960 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 960) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 960 + l * 8) as u64) == in_state[l][5]) by { assert(((r8_ptr as int) + 960 + l * 8) as u64 == ((r8_ptr as int) + 800 + 5 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s2.ymm, 0u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1120 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1120) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1120 + l * 8) as u64) == in_state[l][10]) by { assert(((r8_ptr as int) + 1120 + l * 8) as u64 == ((r8_ptr as int) + 800 + 10 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s3.ymm, 0u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1280 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1280) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1280 + l * 8) as u64) == in_state[l][15]) by { assert(((r8_ptr as int) + 1280 + l * 8) as u64 == ((r8_ptr as int) + 800 + 15 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s4.ymm, 0u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1440 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1440) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1440 + l * 8) as u64) == in_state[l][20]) by { assert(((r8_ptr as int) + 1440 + l * 8) as u64 == ((r8_ptr as int) + 800 + 20 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 0u8), l) == spec_theta_c(in_state[l], 0));
        lemma_ymm_u64_load_lane(s6.mem, ((r8_ptr as int) + 832) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 832 + l * 8) as u64) == in_state[l][1]) by { assert(((r8_ptr as int) + 832 + l * 8) as u64 == ((r8_ptr as int) + 800 + 1 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s6.ymm, 1u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 992 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 992) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 992 + l * 8) as u64) == in_state[l][6]) by { assert(((r8_ptr as int) + 992 + l * 8) as u64 == ((r8_ptr as int) + 800 + 6 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s7.ymm, 1u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1152 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1152) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1152 + l * 8) as u64) == in_state[l][11]) by { assert(((r8_ptr as int) + 1152 + l * 8) as u64 == ((r8_ptr as int) + 800 + 11 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s8.ymm, 1u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1312 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1312) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1312 + l * 8) as u64) == in_state[l][16]) by { assert(((r8_ptr as int) + 1312 + l * 8) as u64 == ((r8_ptr as int) + 800 + 16 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s9.ymm, 1u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1472 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1472) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1472 + l * 8) as u64) == in_state[l][21]) by { assert(((r8_ptr as int) + 1472 + l * 8) as u64 == ((r8_ptr as int) + 800 + 21 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 1u8), l) == spec_theta_c(in_state[l], 1));
        lemma_ymm_u64_load_lane(s11.mem, ((r8_ptr as int) + 864) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 864 + l * 8) as u64) == in_state[l][2]) by { assert(((r8_ptr as int) + 864 + l * 8) as u64 == ((r8_ptr as int) + 800 + 2 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s11.ymm, 2u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1024 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1024) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1024 + l * 8) as u64) == in_state[l][7]) by { assert(((r8_ptr as int) + 1024 + l * 8) as u64 == ((r8_ptr as int) + 800 + 7 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s12.ymm, 2u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1184 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1184) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1184 + l * 8) as u64) == in_state[l][12]) by { assert(((r8_ptr as int) + 1184 + l * 8) as u64 == ((r8_ptr as int) + 800 + 12 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s13.ymm, 2u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1344 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1344) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1344 + l * 8) as u64) == in_state[l][17]) by { assert(((r8_ptr as int) + 1344 + l * 8) as u64 == ((r8_ptr as int) + 800 + 17 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s14.ymm, 2u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1504 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1504) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1504 + l * 8) as u64) == in_state[l][22]) by { assert(((r8_ptr as int) + 1504 + l * 8) as u64 == ((r8_ptr as int) + 800 + 22 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 2u8), l) == spec_theta_c(in_state[l], 2));
        lemma_ymm_u64_load_lane(s16.mem, ((r8_ptr as int) + 896) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 896 + l * 8) as u64) == in_state[l][3]) by { assert(((r8_ptr as int) + 896 + l * 8) as u64 == ((r8_ptr as int) + 800 + 3 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s16.ymm, 3u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1056 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1056) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1056 + l * 8) as u64) == in_state[l][8]) by { assert(((r8_ptr as int) + 1056 + l * 8) as u64 == ((r8_ptr as int) + 800 + 8 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s17.ymm, 3u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1216 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1216) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1216 + l * 8) as u64) == in_state[l][13]) by { assert(((r8_ptr as int) + 1216 + l * 8) as u64 == ((r8_ptr as int) + 800 + 13 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s18.ymm, 3u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1376 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1376) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1376 + l * 8) as u64) == in_state[l][18]) by { assert(((r8_ptr as int) + 1376 + l * 8) as u64 == ((r8_ptr as int) + 800 + 18 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s19.ymm, 3u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1536 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1536) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1536 + l * 8) as u64) == in_state[l][23]) by { assert(((r8_ptr as int) + 1536 + l * 8) as u64 == ((r8_ptr as int) + 800 + 23 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 3u8), l) == spec_theta_c(in_state[l], 3));
        lemma_ymm_u64_load_lane(s21.mem, ((r8_ptr as int) + 928) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 928 + l * 8) as u64) == in_state[l][4]) by { assert(((r8_ptr as int) + 928 + l * 8) as u64 == ((r8_ptr as int) + 800 + 4 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s21.ymm, 4u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1088 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1088) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1088 + l * 8) as u64) == in_state[l][9]) by { assert(((r8_ptr as int) + 1088 + l * 8) as u64 == ((r8_ptr as int) + 800 + 9 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s22.ymm, 4u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1248 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1248) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1248 + l * 8) as u64) == in_state[l][14]) by { assert(((r8_ptr as int) + 1248 + l * 8) as u64 == ((r8_ptr as int) + 800 + 14 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s23.ymm, 4u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1408 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1408) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1408 + l * 8) as u64) == in_state[l][19]) by { assert(((r8_ptr as int) + 1408 + l * 8) as u64 == ((r8_ptr as int) + 800 + 19 * 32 + l * 8) as u64); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s24.ymm, 4u8), Seq::new(32, |i: int| s0.mem[((r8_ptr as int) + 1568 + i) as u64]), l);
        lemma_ymm_u64_mem_lane(s0.mem, ((r8_ptr as int) + 1568) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 1568 + l * 8) as u64) == in_state[l][24]) by { assert(((r8_ptr as int) + 1568 + l * 8) as u64 == ((r8_ptr as int) + 800 + 24 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 4u8), l) == spec_theta_c(in_state[l], 4));
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_theta_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 20 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0768u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, x as u8), l) == spec_theta_c(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 20) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x07c7u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
{
    lemma_keccak_odd_theta_code(code);
    assert(0xc1u8 == (((if false { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x7du8 == (((0u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x75u8 == (((1u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x6du8 == (((2u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x65u8 == (((3u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x5du8 == (((4u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x8du8 == (0x80u8 | ((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, 0x0768, s0.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 1u8, 1u8);
    let s1 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 0) as int], s0, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 1u8, 1u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    assert(0x85u8 == (0x80u8 | ((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex2_shift_imm(code, 0x076d, s1.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 1u8, 63u8);
    let s2 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 1u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_bin_rr(code, 0x0772, s2.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s3 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 2) as int], s2, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    assert(0x8du8 == (((if false { 0u8 } else { 0x80u8 }) | ((14u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x0777, s3.rip, true, 0xefu8, SimdAluOp::Vpxor, 5u8, 14u8, 4u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, true, 5u8, 14u8, 4u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex2_shift_imm(code, 0x077b, s4.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 2u8, 1u8);
    let s5 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 4) as int], s4, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 2u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    lemma_decode_vex2_shift_imm(code, 0x0780, s5.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 2u8, 63u8);
    let s6 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 5) as int], s5, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 2u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s5, s6, 5);
    lemma_decode_vex3_bin_rr(code, 0x0785, s6.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s7 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 6) as int], s6, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s6, s7, 6);
    lemma_decode_vex2_bin_rr(code, 0x078a, s7.rip, true, 0xefu8, SimdAluOp::Vpxor, 6u8, 14u8, 0u8);
    let s8 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 7) as int], s7, 4usize, SimdAluOp::Vpxor, true, 6u8, 14u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s7, s8, 7);
    lemma_decode_vex2_shift_imm(code, 0x078e, s8.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 3u8, 1u8);
    let s9 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 8) as int], s8, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 3u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_decode_vex2_shift_imm(code, 0x0793, s9.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 3u8, 63u8);
    let s10 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 9) as int], s9, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 3u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_decode_vex3_bin_rr(code, 0x0798, s10.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s11 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 10) as int], s10, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    lemma_decode_vex2_bin_rr(code, 0x079d, s11.rip, true, 0xefu8, SimdAluOp::Vpxor, 7u8, 14u8, 1u8);
    let s12 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 11) as int], s11, 4usize, SimdAluOp::Vpxor, true, 7u8, 14u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);
    lemma_decode_vex2_shift_imm(code, 0x07a1, s12.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 4u8, 1u8);
    let s13 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 12) as int], s12, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 4u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s12, s13, 12);
    lemma_decode_vex2_shift_imm(code, 0x07a6, s13.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 4u8, 63u8);
    let s14 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 13) as int], s13, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 4u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s13, s14, 13);
    lemma_decode_vex3_bin_rr(code, 0x07ab, s14.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s15 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 14) as int], s14, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s14, s15, 14);
    assert(0x0du8 == (((if true { 0u8 } else { 0x80u8 }) | ((14u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    lemma_decode_vex2_bin_rr(code, 0x07b0, s15.rip, true, 0xefu8, SimdAluOp::Vpxor, 8u8, 14u8, 2u8);
    let s16 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 15) as int], s15, 4usize, SimdAluOp::Vpxor, true, 8u8, 14u8, 2u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s15, s16, 15);
    lemma_decode_vex2_shift_imm(code, 0x07b4, s16.rip, 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 0u8, 1u8);
    let s17 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 16) as int], s16, 5usize, SimdShiftImmOp::Vpsllq, 14u8, 0u8, 1u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s16, s17, 16);
    lemma_decode_vex2_shift_imm(code, 0x07b9, s17.rip, 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 0u8, 63u8);
    let s18 = lemma_step_simd_shift_imm(code, code_base, exts[(idx + 17) as int], s17, 5usize, SimdShiftImmOp::Vpsrlq, 15u8, 0u8, 63u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s17, s18, 17);
    lemma_decode_vex3_bin_rr(code, 0x07be, s18.rip, true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s19 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 18) as int], s18, 5usize, SimdAluOp::Vpor, true, 14u8, 14u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s18, s19, 18);
    lemma_decode_vex2_bin_rr(code, 0x07c3, s19.rip, true, 0xefu8, SimdAluOp::Vpxor, 9u8, 14u8, 3u8);
    let s20 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 19) as int], s19, 4usize, SimdAluOp::Vpxor, true, 9u8, 14u8, 3u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s19, s20, 19);
    assert forall|l: int| 0 <= l < 4 implies (
        spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 5u8), l) == spec_theta_d(in_state[l], 0)
        && spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 6u8), l) == spec_theta_d(in_state[l], 1)
        && spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 7u8), l) == spec_theta_d(in_state[l], 2)
        && spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 8u8), l) == spec_theta_d(in_state[l], 3)
        && spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 9u8), l) == spec_theta_d(in_state[l], 4)
    ) by {
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 0u8), l) == spec_theta_c(in_state[l], 0)) by { assert((0int) as u8 == 0u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 1u8), l) == spec_theta_c(in_state[l], 1)) by { assert((1int) as u8 == 1u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 2u8), l) == spec_theta_c(in_state[l], 2)) by { assert((2int) as u8 == 2u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 3u8), l) == spec_theta_c(in_state[l], 3)) by { assert((3int) as u8 == 3u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 4u8), l) == spec_theta_c(in_state[l], 4)) by { assert((4int) as u8 == 4u8); };
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 1u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 1u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s1.ymm, 14u8), spec_read_ymm_concrete(s2.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s3.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 4u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 1), spec_theta_c(in_state[l], 4), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s4.ymm, 5u8), l) == spec_theta_d(in_state[l], 0));
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 2u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 2u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s5.ymm, 14u8), spec_read_ymm_concrete(s6.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s7.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 0u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 2), spec_theta_c(in_state[l], 0), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s8.ymm, 6u8), l) == spec_theta_d(in_state[l], 1));
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 3u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 3u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s9.ymm, 14u8), spec_read_ymm_concrete(s10.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s11.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 1u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 3), spec_theta_c(in_state[l], 1), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 7u8), l) == spec_theta_d(in_state[l], 2));
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 4u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 4u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s13.ymm, 14u8), spec_read_ymm_concrete(s14.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s15.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 2u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 4), spec_theta_c(in_state[l], 2), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s16.ymm, 8u8), l) == spec_theta_d(in_state[l], 3));
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsllq, spec_read_ymm_concrete(s0.ymm, 0u8), 1u8, l);
        lemma_ymm_u64_shift_imm(SimdShiftImmOp::Vpsrlq, spec_read_ymm_concrete(s0.ymm, 0u8), 63u8, l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpor, spec_read_ymm_concrete(s17.ymm, 14u8), spec_read_ymm_concrete(s18.ymm, 15u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s19.ymm, 14u8), spec_read_ymm_concrete(s0.ymm, 3u8), l);
        assert(sub(64u64, 1u64) == 63u64 && (1u8 as u64) == 1u64 && (63u8 as u64) == 63u64);
        lemma_rotl64_xor_comm(spec_theta_c(in_state[l], 0), spec_theta_c(in_state[l], 3), 1u64);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 9u8), l) == spec_theta_d(in_state[l], 4));
    }
    s20
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_theta(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 45 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0687u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 45) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x07c7u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
{
    let s25 = lemma_keccak_odd_theta_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s45 = lemma_keccak_odd_theta_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s45, 25, 20);
    s45
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row0_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x07c7] == 0xc4u8 && code[0x07c8] == 0x41u8 && code[0x07c9] == 0x7eu8 && code[0x07ca] == 0x6fu8 && code[0x07cb] == 0x90u8 && code[0x07cc] == 0x20u8 && code[0x07cd] == 0x03u8 && code[0x07ce] == 0x00u8 && code[0x07cf] == 0x00u8,
        code[0x07d0] == 0xc5u8 && code[0x07d1] == 0x2du8 && code[0x07d2] == 0xefu8 && code[0x07d3] == 0xd5u8,
        code[0x07d4] == 0xc4u8 && code[0x07d5] == 0x41u8 && code[0x07d6] == 0x7eu8 && code[0x07d7] == 0x6fu8 && code[0x07d8] == 0xb8u8 && code[0x07d9] == 0xe0u8 && code[0x07da] == 0x03u8 && code[0x07db] == 0x00u8 && code[0x07dc] == 0x00u8,
        code[0x07dd] == 0xc5u8 && code[0x07de] == 0x05u8 && code[0x07df] == 0xefu8 && code[0x07e0] == 0xfeu8,
        code[0x07e1] == 0xc4u8 && code[0x07e2] == 0xc1u8 && code[0x07e3] == 0x25u8 && code[0x07e4] == 0x73u8 && code[0x07e5] == 0xf7u8 && code[0x07e6] == 0x2cu8,
        code[0x07e7] == 0xc4u8 && code[0x07e8] == 0xc1u8 && code[0x07e9] == 0x05u8 && code[0x07ea] == 0x73u8 && code[0x07eb] == 0xd7u8 && code[0x07ec] == 0x14u8,
        code[0x07ed] == 0xc4u8 && code[0x07ee] == 0x41u8 && code[0x07ef] == 0x25u8 && code[0x07f0] == 0xebu8 && code[0x07f1] == 0xdfu8,
        code[0x07f2] == 0xc4u8 && code[0x07f3] == 0x41u8 && code[0x07f4] == 0x7eu8 && code[0x07f5] == 0x6fu8 && code[0x07f6] == 0xb8u8 && code[0x07f7] == 0xa0u8 && code[0x07f8] == 0x04u8 && code[0x07f9] == 0x00u8 && code[0x07fa] == 0x00u8,
        code[0x07fb] == 0xc5u8 && code[0x07fc] == 0x05u8 && code[0x07fd] == 0xefu8 && code[0x07fe] == 0xffu8,
        code[0x07ff] == 0xc4u8 && code[0x0800] == 0xc1u8 && code[0x0801] == 0x1du8 && code[0x0802] == 0x73u8 && code[0x0803] == 0xf7u8 && code[0x0804] == 0x2bu8,
        code[0x0805] == 0xc4u8 && code[0x0806] == 0xc1u8 && code[0x0807] == 0x05u8 && code[0x0808] == 0x73u8 && code[0x0809] == 0xd7u8 && code[0x080a] == 0x15u8,
        code[0x080b] == 0xc4u8 && code[0x080c] == 0x41u8 && code[0x080d] == 0x1du8 && code[0x080e] == 0xebu8 && code[0x080f] == 0xe7u8,
        code[0x0810] == 0xc4u8 && code[0x0811] == 0x41u8 && code[0x0812] == 0x7eu8 && code[0x0813] == 0x6fu8 && code[0x0814] == 0xb8u8 && code[0x0815] == 0x60u8 && code[0x0816] == 0x05u8 && code[0x0817] == 0x00u8 && code[0x0818] == 0x00u8,
        code[0x0819] == 0xc4u8 && code[0x081a] == 0x41u8 && code[0x081b] == 0x05u8 && code[0x081c] == 0xefu8 && code[0x081d] == 0xf8u8,
        code[0x081e] == 0xc4u8 && code[0x081f] == 0xc1u8 && code[0x0820] == 0x15u8 && code[0x0821] == 0x73u8 && code[0x0822] == 0xf7u8 && code[0x0823] == 0x15u8,
        code[0x0824] == 0xc4u8 && code[0x0825] == 0xc1u8 && code[0x0826] == 0x05u8 && code[0x0827] == 0x73u8 && code[0x0828] == 0xd7u8 && code[0x0829] == 0x2bu8,
        code[0x082a] == 0xc4u8 && code[0x082b] == 0x41u8 && code[0x082c] == 0x15u8 && code[0x082d] == 0xebu8 && code[0x082e] == 0xefu8,
        code[0x082f] == 0xc4u8 && code[0x0830] == 0x41u8 && code[0x0831] == 0x7eu8 && code[0x0832] == 0x6fu8 && code[0x0833] == 0xb8u8 && code[0x0834] == 0x20u8 && code[0x0835] == 0x06u8 && code[0x0836] == 0x00u8 && code[0x0837] == 0x00u8,
        code[0x0838] == 0xc4u8 && code[0x0839] == 0x41u8 && code[0x083a] == 0x05u8 && code[0x083b] == 0xefu8 && code[0x083c] == 0xf9u8,
        code[0x083d] == 0xc4u8 && code[0x083e] == 0xc1u8 && code[0x083f] == 0x0du8 && code[0x0840] == 0x73u8 && code[0x0841] == 0xf7u8 && code[0x0842] == 0x0eu8,
        code[0x0843] == 0xc4u8 && code[0x0844] == 0xc1u8 && code[0x0845] == 0x05u8 && code[0x0846] == 0x73u8 && code[0x0847] == 0xd7u8 && code[0x0848] == 0x32u8,
        code[0x0849] == 0xc4u8 && code[0x084a] == 0x41u8 && code[0x084b] == 0x0du8 && code[0x084c] == 0xebu8 && code[0x084d] == 0xf7u8,
        code[0x084e] == 0xc4u8 && code[0x084f] == 0x41u8 && code[0x0850] == 0x25u8 && code[0x0851] == 0xdfu8 && code[0x0852] == 0xfcu8,
        code[0x0853] == 0xc4u8 && code[0x0854] == 0x41u8 && code[0x0855] == 0x2du8 && code[0x0856] == 0xefu8 && code[0x0857] == 0xffu8,
        code[0x0858] == 0xc4u8 && code[0x0859] == 0xa2u8 && code[0x085a] == 0x7du8 && code[0x085b] == 0x59u8 && code[0x085c] == 0x44u8 && code[0x085d] == 0xe2u8 && code[0x085e] == 0x08u8,
        code[0x085f] == 0xc5u8 && code[0x0860] == 0x05u8 && code[0x0861] == 0xefu8 && code[0x0862] == 0xf8u8,
        code[0x0863] == 0xc4u8 && code[0x0864] == 0x41u8 && code[0x0865] == 0x7eu8 && code[0x0866] == 0x7fu8 && code[0x0867] == 0x38u8,
        code[0x0868] == 0xc4u8 && code[0x0869] == 0x41u8 && code[0x086a] == 0x1du8 && code[0x086b] == 0xdfu8 && code[0x086c] == 0xfdu8,
        code[0x086d] == 0xc4u8 && code[0x086e] == 0x41u8 && code[0x086f] == 0x25u8 && code[0x0870] == 0xefu8 && code[0x0871] == 0xffu8,
        code[0x0872] == 0xc4u8 && code[0x0873] == 0x41u8 && code[0x0874] == 0x7eu8 && code[0x0875] == 0x7fu8 && code[0x0876] == 0x78u8 && code[0x0877] == 0x20u8,
        code[0x0878] == 0xc4u8 && code[0x0879] == 0x41u8 && code[0x087a] == 0x15u8 && code[0x087b] == 0xdfu8 && code[0x087c] == 0xfeu8,
        code[0x087d] == 0xc4u8 && code[0x087e] == 0x41u8 && code[0x087f] == 0x1du8 && code[0x0880] == 0xefu8 && code[0x0881] == 0xffu8,
        code[0x0882] == 0xc4u8 && code[0x0883] == 0x41u8 && code[0x0884] == 0x7eu8 && code[0x0885] == 0x7fu8 && code[0x0886] == 0x78u8 && code[0x0887] == 0x40u8,
        code[0x0888] == 0xc4u8 && code[0x0889] == 0x41u8 && code[0x088a] == 0x0du8 && code[0x088b] == 0xdfu8 && code[0x088c] == 0xfau8,
        code[0x088d] == 0xc4u8 && code[0x088e] == 0x41u8 && code[0x088f] == 0x15u8 && code[0x0890] == 0xefu8 && code[0x0891] == 0xffu8,
        code[0x0892] == 0xc4u8 && code[0x0893] == 0x41u8 && code[0x0894] == 0x7eu8 && code[0x0895] == 0x7fu8 && code[0x0896] == 0x78u8 && code[0x0897] == 0x60u8,
        code[0x0898] == 0xc4u8 && code[0x0899] == 0x41u8 && code[0x089a] == 0x2du8 && code[0x089b] == 0xdfu8 && code[0x089c] == 0xfbu8,
        code[0x089d] == 0xc4u8 && code[0x089e] == 0x41u8 && code[0x089f] == 0x0du8 && code[0x08a0] == 0xefu8 && code[0x08a1] == 0xffu8,
        code[0x08a2] == 0xc4u8 && code[0x08a3] == 0x41u8 && code[0x08a4] == 0x7eu8 && code[0x08a5] == 0x7fu8 && code[0x08a6] == 0xb8u8 && code[0x08a7] == 0x80u8 && code[0x08a8] == 0x00u8 && code[0x08a9] == 0x00u8 && code[0x08aa] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x07c7, 0x08ab) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0x90u8, 0x20u8, 0x03u8, 0x00u8, 0x00u8, 0xc5u8, 0x2du8, 0xefu8, 0xd5u8, 0xc4u8, 0x41u8, 0x7eu8,
        0x6fu8, 0xb8u8, 0xe0u8, 0x03u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8, 0xf7u8, 0x2cu8,
        0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x14u8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8,
        0xa0u8, 0x04u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8, 0x2bu8, 0xc4u8, 0xc1u8,
        0x05u8, 0x73u8, 0xd7u8, 0x15u8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x60u8, 0x05u8,
        0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x15u8, 0xc4u8, 0xc1u8, 0x05u8,
        0x73u8, 0xd7u8, 0x2bu8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x20u8, 0x06u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x0eu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8,
        0xd7u8, 0x32u8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8, 0xefu8,
        0xffu8, 0xc4u8, 0xa2u8, 0x7du8, 0x59u8, 0x44u8, 0xe2u8, 0x08u8, 0xc5u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8,
        0x38u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8, 0xc4u8, 0x41u8, 0x25u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0x78u8,
        0x20u8, 0xc4u8, 0x41u8, 0x15u8, 0xdfu8, 0xfeu8, 0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0x78u8,
        0x40u8, 0xc4u8, 0x41u8, 0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0x78u8,
        0x60u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0x80u8, 0x00u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ+ι row `y = 0` (`39` instructions, writing `out[0..5]`).
#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_row0_p1a(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 12 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x07c7u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 12) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0810u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|l: int| 0 <= l < 4 ==> (
            #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, 10u8), l) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64)
            && spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, 11u8), l) == spec_rotl64(in_state[l][6] ^ spec_theta_d(in_state[l], 1), 44u64)
            && spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, 12u8), l) == spec_rotl64(in_state[l][12] ^ spec_theta_d(in_state[l], 2), 43u64)
        ),
{
    lemma_keccak_odd_row0_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(800u32) == 800i64) by (bit_vector);
    assert(0x20u8 == ((800u32) & 0xffu32) as u8 && 0x03u8 == (((800u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((800u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((800u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x2du8 == (((if true { 0u8 } else { 0x80u8 }) | ((10u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(992u32) == 992i64) by (bit_vector);
    assert(0xe0u8 == ((992u32) & 0xffu32) as u8 && 0x03u8 == (((992u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((992u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((992u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1184u32) == 1184i64) by (bit_vector);
    assert(0xa0u8 == ((1184u32) & 0xffu32) as u8 && 0x04u8 == (((1184u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1184u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1184u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1376u32) == 1376i64) by (bit_vector);
    assert(0x60u8 == ((1376u32) & 0xffu32) as u8 && 0x05u8 == (((1376u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1376u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1376u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1568u32) == 1568i64) by (bit_vector);
    assert(0x20u8 == ((1568u32) & 0xffu32) as u8 && 0x06u8 == (((1568u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1568u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1568u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x07c7, s0.rip, false, 10u8, REG_R8, 800i64, 2u8);
    lemma_eval_addr_r8_disp(s0, 800i64, s0.rip.wrapping_add(9u64));
    lemma_mem_bytes_readable_sub(s0, r8_ptr, 1600, ((r8_ptr as int) + 800) as u64, 32);
    let s1 = lemma_step_vmovdqu_load(code, code_base, exts[(idx + 0) as int], s0, 9usize, true, 10u8, MemAddr { base: Some(REG_R8), index: None, disp: 800i64, rip_rel: false }, ((r8_ptr as int) + 800) as u64);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex2_bin_rr(code, 0x07d0, s1.rip, true, 0xefu8, SimdAluOp::Vpxor, 10u8, 10u8, 5u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 4usize, SimdAluOp::Vpxor, true, 10u8, 10u8, 5u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s2.ymm, 10u8), l) == (in_state[l][0] ^ spec_theta_d(in_state[l], 0)) by {
        lemma_ymm_u64_load_lane(s0.mem, ((r8_ptr as int) + 800) as u64, l);
        assert(spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + l * 8) as u64) == in_state[l][0]) by { assert(((r8_ptr as int) + 800 + l * 8) as u64 == ((r8_ptr as int) + 800 + 0 * 32 + l * 8) as u64); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 5u8), l) == spec_theta_d(in_state[l], 0)) by { assert((5 + 0int) as u8 == 5u8); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s1.ymm, 10u8), spec_read_ymm_concrete(s1.ymm, 5u8), l);
    };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s2.mem, ((r8_ptr as int) + 992 + l * 8) as u64) == in_state[l][6] by { assert(((r8_ptr as int) + 992 + l * 8) as u64 == ((r8_ptr as int) + 800 + 6 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s2.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x07d4, s2.rip, false, 15u8, REG_R8, 992i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x07dd, s2.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x07e1, s2.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 44u8);
    lemma_decode_vex3_shift_imm(code, 0x07e7, s2.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 20u8);
    lemma_decode_vex3_bin_rr(code, 0x07ed, s2.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s7 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 2, s2, 0x07d4, r8_ptr, 992i64, 2u8, 4usize, 6u8, 11u8, 44u8, 20u8, [in_state[0][6], in_state[1][6], in_state[2][6], in_state[3][6]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s7, 2, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s7.mem, ((r8_ptr as int) + 1184 + l * 8) as u64) == in_state[l][12] by { assert(((r8_ptr as int) + 1184 + l * 8) as u64 == ((r8_ptr as int) + 800 + 12 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s7.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x07f2, s7.rip, false, 15u8, REG_R8, 1184i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x07fb, s7.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x07ff, s7.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 43u8);
    lemma_decode_vex3_shift_imm(code, 0x0805, s7.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 21u8);
    lemma_decode_vex3_bin_rr(code, 0x080b, s7.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s12 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 7, s7, 0x07f2, r8_ptr, 1184i64, 2u8, 4usize, 7u8, 12u8, 43u8, 21u8, [in_state[0][12], in_state[1][12], in_state[2][12], in_state[3][12]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s7, s12, 7, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64) by {
        assert((in_state[l][0] ^ spec_theta_d(in_state[l], 0)) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64)) by {
            let _v = in_state[l][0] ^ spec_theta_d(in_state[l], 0);
            assert((_v == ((_v << 0u64) | (_v >> 64u64)))) by (bit_vector);
        };
    };
    s12
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_row0_p1b(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s12: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 10 <= exts.len(),
        s12.regs.len() == 128, s12.ymm.len() == 512,
        s12.rip == code_base.wrapping_add(0x0810u64),
        spec_reg64(s12, REG_R8) == r8_ptr,
        spec_mem_range_rws(s12, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|l: int| 0 <= l < 4 ==> (
            #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64)
            && spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == spec_rotl64(in_state[l][6] ^ spec_theta_d(in_state[l], 1), 44u64)
            && spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 12u8), l) == spec_rotl64(in_state[l][12] ^ spec_theta_d(in_state[l], 2), 43u64)
        ),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s12, 10) == Some(s_out),
        s_out.regs == s12.regs, s_out.mem == s12.mem, s_out.flags == s12.flags, spec_perms_eq(s12, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x084eu64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0 + x],
{
    lemma_keccak_odd_row0_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(800u32) == 800i64) by (bit_vector);
    assert(0x20u8 == ((800u32) & 0xffu32) as u8 && 0x03u8 == (((800u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((800u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((800u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x2du8 == (((if true { 0u8 } else { 0x80u8 }) | ((10u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(992u32) == 992i64) by (bit_vector);
    assert(0xe0u8 == ((992u32) & 0xffu32) as u8 && 0x03u8 == (((992u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((992u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((992u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1184u32) == 1184i64) by (bit_vector);
    assert(0xa0u8 == ((1184u32) & 0xffu32) as u8 && 0x04u8 == (((1184u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1184u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1184u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1376u32) == 1376i64) by (bit_vector);
    assert(0x60u8 == ((1376u32) & 0xffu32) as u8 && 0x05u8 == (((1376u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1376u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1376u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1568u32) == 1568i64) by (bit_vector);
    assert(0x20u8 == ((1568u32) & 0xffu32) as u8 && 0x06u8 == (((1568u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1568u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1568u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 1376 + l * 8) as u64) == in_state[l][18] by { assert(((r8_ptr as int) + 1376 + l * 8) as u64 == ((r8_ptr as int) + 800 + 18 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0810, s12.rip, false, 15u8, REG_R8, 1376i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0819, s12.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x081e, s12.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 21u8);
    lemma_decode_vex3_shift_imm(code, 0x0824, s12.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 43u8);
    lemma_decode_vex3_bin_rr(code, 0x082a, s12.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s17 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s12, 0x0810, r8_ptr, 1376i64, 2u8, 5usize, 8u8, 13u8, 21u8, 43u8, [in_state[0][18], in_state[1][18], in_state[2][18], in_state[3][18]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 1568 + l * 8) as u64) == in_state[l][24] by { assert(((r8_ptr as int) + 1568 + l * 8) as u64 == ((r8_ptr as int) + 800 + 24 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s17.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x082f, s17.rip, false, 15u8, REG_R8, 1568i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0838, s17.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x083d, s17.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 14u8);
    lemma_decode_vex3_shift_imm(code, 0x0843, s17.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 50u8);
    lemma_decode_vex3_bin_rr(code, 0x0849, s17.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s22 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s17, 0x082f, r8_ptr, 1568i64, 2u8, 5usize, 9u8, 14u8, 14u8, 50u8, [in_state[0][24], in_state[1][24], in_state[2][24], in_state[3][24]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s12, s17, s22, 5, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == spec_rotl64(in_state[l][0] ^ spec_theta_d(in_state[l], 0), 0u64));
        if x == 0 { assert(spec_keccak_rho_offset(0) == 0u64); assert(spec_read_ymm_concrete(s22.ymm, 10u8) == spec_read_ymm_concrete(s12.ymm, 10u8)); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0]); }
        if x == 1 { assert(spec_keccak_rho_offset(6) == 44u64); assert(spec_read_ymm_concrete(s22.ymm, 11u8) == spec_read_ymm_concrete(s12.ymm, 11u8)); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[1]); }
        if x == 2 { assert(spec_keccak_rho_offset(12) == 43u64); assert(spec_read_ymm_concrete(s22.ymm, 12u8) == spec_read_ymm_concrete(s12.ymm, 12u8)); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[2]); }
        if x == 3 { assert(spec_keccak_rho_offset(18) == 21u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[3]); }
        if x == 4 { assert(spec_keccak_rho_offset(24) == 14u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s22.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[4]); }
    }
    s22
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_row0_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 22 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x07c7u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 22) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x084eu64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0 + x],
{
    let s12 = lemma_keccak_odd_row0_p1a(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s22 = lemma_keccak_odd_row0_p1b(code, code_base, exts, idx + 12, s12, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s22, 12, 10);
    s22
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_keccak_odd_row0_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, rc_ptr: u64, ir: int, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 17 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x084eu64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == rc_ptr,
        0 <= spec_reg64(s0, REG_R12) && spec_reg64(s0, REG_R12) <= 22 && (spec_reg64(s0, REG_R12) as int) == ir - 1,
        spec_mem_range_readable(s0, rc_ptr, 192),
        spec_ranges_disjoint(r8_ptr, 1600, rc_ptr, 192),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s0.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j],
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[0 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 17) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x08abu64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 0) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 0 + x * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[0 + x],
{
    lemma_keccak_odd_row0_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x2du8 == (((if true { 0u8 } else { 0x80u8 }) | ((10u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xa2u8 == (0x80u8 | (if true { 0u8 } else { 0x40u8 }) | 0x20u8 | 2u8) as u8) by (bit_vector);
    assert((1u8 << 3u8) == 8u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(128u32) == 128i64) by (bit_vector);
    assert(0x80u8 == ((128u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((128u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    lemma_decode_vex3_bin_rr(code, 0x084e, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    let s1 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 0) as int], s0, 5usize, SimdAluOp::Vpandn, true, 15u8, 11u8, 12u8);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_decode_vex3_bin_rr(code, 0x0853, s1.rip, true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    let s2 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 1) as int], s1, 5usize, SimdAluOp::Vpxor, true, 15u8, 10u8, 15u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    lemma_decode_vpbroadcast_mem_sib(code, 0x0858, s2.rip, SimdElemWidth::Q64, 0x59u8, 0u8, REG_RDX, REG_R12, 3u8, 8i8, true);
    lemma_eval_addr_rdx_r12_8(s2, 8i64, s2.rip.wrapping_add(7u64));
    lemma_mem_range_readable_subrange(s2, rc_ptr, 192, (rc_ptr + (ir * 8) as u64) as u64, 8);
    let s3 = lemma_step_vpbroadcastq_mem(code, code_base, exts[(idx + 2) as int], s2, 7usize, 0u8, MemAddr { base: Some(REG_RDX), index: Some((REG_R12, 8u8)), disp: 8i64, rip_rel: false }, (rc_ptr + (ir * 8) as u64) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);
    lemma_decode_vex2_bin_rr(code, 0x085f, s3.rip, true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 0u8);
    let s4 = lemma_step_simd_bin_rr(code, code_base, exts[(idx + 3) as int], s3, 4usize, SimdAluOp::Vpxor, true, 15u8, 15u8, 0u8);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0863, s4.rip, true, 15u8, REG_R8, 0i64, 0u8);
    lemma_eval_addr_r8_disp(s4, 0i64, s4.rip.wrapping_add(5u64));
    lemma_mem_range_rws_subrange(s4, r8_ptr, 1600, ((r8_ptr as int) + 0) as u64, 32);
    let s5 = lemma_step_vmovdqu_store(code, code_base, exts[(idx + 4) as int], s4, 5usize, true, MemAddr { base: Some(REG_R8), index: None, disp: 0i64, rip_rel: false }, 15u8, ((r8_ptr as int) + 0) as u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 4);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 0 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[0] by {
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][0]) by { assert((10 + 0int) as u8 == 10u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][1]) by { assert((10 + 1int) as u8 == 11u8); };
        assert(spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][2]) by { assert((10 + 2int) as u8 == 12u8); };
        lemma_ymm_u64_bin_op(SimdAluOp::Vpandn, spec_read_ymm_concrete(s0.ymm, 11u8), spec_read_ymm_concrete(s0.ymm, 12u8), l);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s1.ymm, 10u8), spec_read_ymm_concrete(s1.ymm, 15u8), l);
        assert(spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 0u8), l) == KECCAK_RC@[ir]);
        lemma_ymm_u64_bin_op(SimdAluOp::Vpxor, spec_read_ymm_concrete(s3.ymm, 15u8), spec_read_ymm_concrete(s3.ymm, 0u8), l);
        lemma_ymm_u64_store_lane(s5.mem, ((r8_ptr as int) + 0) as u64, spec_read_ymm_concrete(s4.ymm, 15u8), l);
        assert(spec_keccak_round(in_state[l], ir)[0] == (b_pi[l][0] ^ (!b_pi[l][1] & b_pi[l][2])) ^ KECCAK_RC@[ir]) by { reveal(spec_keccak_round); reveal(spec_keccak_chi); reveal(spec_keccak_iota); };
    };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 11u8), l) == b_pi[l][1] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 12u8), l) == b_pi[l][2] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 13u8), l) == b_pi[l][3] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x0868, s5.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x086d, s5.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0872, s5.rip.wrapping_add(10u64), true, 15u8, REG_R8, 32i64, 1u8);
    let s8 = lemma_keccak_chi_store3(code, code_base, exts, idx + 5, s5, 0x0868, r8_ptr, 32i64, 1u8, 11u8, 12u8, 13u8, [b_pi[0][1], b_pi[1][1], b_pi[2][1], b_pi[3][1]], [b_pi[0][2], b_pi[1][2], b_pi[2][2], b_pi[3][2]], [b_pi[0][3], b_pi[1][3], b_pi[2][3], b_pi[3][3]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s8, 5, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s8.ymm, 12u8), l) == b_pi[l][2] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s8.ymm, 13u8), l) == b_pi[l][3] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s8.ymm, 14u8), l) == b_pi[l][4] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x0878, s8.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x087d, s8.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0882, s8.rip.wrapping_add(10u64), true, 15u8, REG_R8, 64i64, 1u8);
    let s11 = lemma_keccak_chi_store3(code, code_base, exts, idx + 8, s8, 0x0878, r8_ptr, 64i64, 1u8, 12u8, 13u8, 14u8, [b_pi[0][2], b_pi[1][2], b_pi[2][2], b_pi[3][2]], [b_pi[0][3], b_pi[1][3], b_pi[2][3], b_pi[3][3]], [b_pi[0][4], b_pi[1][4], b_pi[2][4], b_pi[3][4]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s8, s11, 8, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s11.ymm, 13u8), l) == b_pi[l][3] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s11.ymm, 14u8), l) == b_pi[l][4] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s11.ymm, 10u8), l) == b_pi[l][0] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x0888, s11.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x088d, s11.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0892, s11.rip.wrapping_add(10u64), true, 15u8, REG_R8, 96i64, 1u8);
    let s14 = lemma_keccak_chi_store3(code, code_base, exts, idx + 11, s11, 0x0888, r8_ptr, 96i64, 1u8, 13u8, 14u8, 10u8, [b_pi[0][3], b_pi[1][3], b_pi[2][3], b_pi[3][3]], [b_pi[0][4], b_pi[1][4], b_pi[2][4], b_pi[3][4]], [b_pi[0][0], b_pi[1][0], b_pi[2][0], b_pi[3][0]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s11, s14, 11, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s14.ymm, 14u8), l) == b_pi[l][4] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s14.ymm, 10u8), l) == b_pi[l][0] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s14.ymm, 11u8), l) == b_pi[l][1] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x0898, s14.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x089d, s14.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x08a2, s14.rip.wrapping_add(10u64), true, 15u8, REG_R8, 128i64, 2u8);
    let s17 = lemma_keccak_chi_store3(code, code_base, exts, idx + 14, s14, 0x0898, r8_ptr, 128i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][4], b_pi[1][4], b_pi[2][4], b_pi[3][4]], [b_pi[0][0], b_pi[1][0], b_pi[2][0], b_pi[3][0]], [b_pi[0][1], b_pi[1][1], b_pi[2][1], b_pi[3][1]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s14, s17, 14, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 0 + x * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[x] by {
        reveal(spec_keccak_round); reveal(spec_keccak_chi); reveal(spec_keccak_iota);
        if x == 0 { assert(0 + 0 * 32 == 0); assert(spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 0 + l * 8) as u64) == spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 0 + l * 8) as u64)); }
        else if x == 1 { assert(0 + 1 * 32 == 32); assert(spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 32 + l * 8) as u64) == spec_read_u64_mem(s8.mem, ((r8_ptr as int) + 32 + l * 8) as u64)); }
        else if x == 2 { assert(0 + 2 * 32 == 64); assert(spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 64 + l * 8) as u64) == spec_read_u64_mem(s11.mem, ((r8_ptr as int) + 64 + l * 8) as u64)); }
        else if x == 3 { assert(0 + 3 * 32 == 96); assert(spec_read_u64_mem(s17.mem, ((r8_ptr as int) + 96 + l * 8) as u64) == spec_read_u64_mem(s14.mem, ((r8_ptr as int) + 96 + l * 8) as u64)); }
        else { assert(0 + 4 * 32 == 128); }
    };
    s17
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_row0(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, rc_ptr: u64, ir: int, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 39 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x07c7u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == rc_ptr,
        0 <= spec_reg64(s0, REG_R12) && spec_reg64(s0, REG_R12) <= 22 && (spec_reg64(s0, REG_R12) as int) == ir - 1,
        spec_mem_range_readable(s0, rc_ptr, 192),
        spec_ranges_disjoint(r8_ptr, 1600, rc_ptr, 192),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s0.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j],
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 39) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x08abu64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 0) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 0 + x * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[0 + x],
{
    let s22 = lemma_keccak_odd_row0_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s39 = lemma_keccak_odd_row0_p2(code, code_base, exts, idx + 22, s22, r8_ptr, rc_ptr, ir, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s22, s39, 22, 17);
    s39
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row1_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x08ab] == 0xc4u8 && code[0x08ac] == 0x41u8 && code[0x08ad] == 0x7eu8 && code[0x08ae] == 0x6fu8 && code[0x08af] == 0xb8u8 && code[0x08b0] == 0x80u8 && code[0x08b1] == 0x03u8 && code[0x08b2] == 0x00u8 && code[0x08b3] == 0x00u8,
        code[0x08b4] == 0xc4u8 && code[0x08b5] == 0x41u8 && code[0x08b6] == 0x05u8 && code[0x08b7] == 0xefu8 && code[0x08b8] == 0xf8u8,
        code[0x08b9] == 0xc4u8 && code[0x08ba] == 0xc1u8 && code[0x08bb] == 0x2du8 && code[0x08bc] == 0x73u8 && code[0x08bd] == 0xf7u8 && code[0x08be] == 0x1cu8,
        code[0x08bf] == 0xc4u8 && code[0x08c0] == 0xc1u8 && code[0x08c1] == 0x05u8 && code[0x08c2] == 0x73u8 && code[0x08c3] == 0xd7u8 && code[0x08c4] == 0x24u8,
        code[0x08c5] == 0xc4u8 && code[0x08c6] == 0x41u8 && code[0x08c7] == 0x2du8 && code[0x08c8] == 0xebu8 && code[0x08c9] == 0xd7u8,
        code[0x08ca] == 0xc4u8 && code[0x08cb] == 0x41u8 && code[0x08cc] == 0x7eu8 && code[0x08cd] == 0x6fu8 && code[0x08ce] == 0xb8u8 && code[0x08cf] == 0x40u8 && code[0x08d0] == 0x04u8 && code[0x08d1] == 0x00u8 && code[0x08d2] == 0x00u8,
        code[0x08d3] == 0xc4u8 && code[0x08d4] == 0x41u8 && code[0x08d5] == 0x05u8 && code[0x08d6] == 0xefu8 && code[0x08d7] == 0xf9u8,
        code[0x08d8] == 0xc4u8 && code[0x08d9] == 0xc1u8 && code[0x08da] == 0x25u8 && code[0x08db] == 0x73u8 && code[0x08dc] == 0xf7u8 && code[0x08dd] == 0x14u8,
        code[0x08de] == 0xc4u8 && code[0x08df] == 0xc1u8 && code[0x08e0] == 0x05u8 && code[0x08e1] == 0x73u8 && code[0x08e2] == 0xd7u8 && code[0x08e3] == 0x2cu8,
        code[0x08e4] == 0xc4u8 && code[0x08e5] == 0x41u8 && code[0x08e6] == 0x25u8 && code[0x08e7] == 0xebu8 && code[0x08e8] == 0xdfu8,
        code[0x08e9] == 0xc4u8 && code[0x08ea] == 0x41u8 && code[0x08eb] == 0x7eu8 && code[0x08ec] == 0x6fu8 && code[0x08ed] == 0xb8u8 && code[0x08ee] == 0x60u8 && code[0x08ef] == 0x04u8 && code[0x08f0] == 0x00u8 && code[0x08f1] == 0x00u8,
        code[0x08f2] == 0xc5u8 && code[0x08f3] == 0x05u8 && code[0x08f4] == 0xefu8 && code[0x08f5] == 0xfdu8,
        code[0x08f6] == 0xc4u8 && code[0x08f7] == 0xc1u8 && code[0x08f8] == 0x1du8 && code[0x08f9] == 0x73u8 && code[0x08fa] == 0xf7u8 && code[0x08fb] == 0x03u8,
        code[0x08fc] == 0xc4u8 && code[0x08fd] == 0xc1u8 && code[0x08fe] == 0x05u8 && code[0x08ff] == 0x73u8 && code[0x0900] == 0xd7u8 && code[0x0901] == 0x3du8,
        code[0x0902] == 0xc4u8 && code[0x0903] == 0x41u8 && code[0x0904] == 0x1du8 && code[0x0905] == 0xebu8 && code[0x0906] == 0xe7u8,
        code[0x0907] == 0xc4u8 && code[0x0908] == 0x41u8 && code[0x0909] == 0x7eu8 && code[0x090a] == 0x6fu8 && code[0x090b] == 0xb8u8 && code[0x090c] == 0x20u8 && code[0x090d] == 0x05u8 && code[0x090e] == 0x00u8 && code[0x090f] == 0x00u8,
        code[0x0910] == 0xc5u8 && code[0x0911] == 0x05u8 && code[0x0912] == 0xefu8 && code[0x0913] == 0xfeu8,
        code[0x0914] == 0xc4u8 && code[0x0915] == 0xc1u8 && code[0x0916] == 0x15u8 && code[0x0917] == 0x73u8 && code[0x0918] == 0xf7u8 && code[0x0919] == 0x2du8,
        code[0x091a] == 0xc4u8 && code[0x091b] == 0xc1u8 && code[0x091c] == 0x05u8 && code[0x091d] == 0x73u8 && code[0x091e] == 0xd7u8 && code[0x091f] == 0x13u8,
        code[0x0920] == 0xc4u8 && code[0x0921] == 0x41u8 && code[0x0922] == 0x15u8 && code[0x0923] == 0xebu8 && code[0x0924] == 0xefu8,
        code[0x0925] == 0xc4u8 && code[0x0926] == 0x41u8 && code[0x0927] == 0x7eu8 && code[0x0928] == 0x6fu8 && code[0x0929] == 0xb8u8 && code[0x092a] == 0xe0u8 && code[0x092b] == 0x05u8 && code[0x092c] == 0x00u8 && code[0x092d] == 0x00u8,
        code[0x092e] == 0xc5u8 && code[0x092f] == 0x05u8 && code[0x0930] == 0xefu8 && code[0x0931] == 0xffu8,
        code[0x0932] == 0xc4u8 && code[0x0933] == 0xc1u8 && code[0x0934] == 0x0du8 && code[0x0935] == 0x73u8 && code[0x0936] == 0xf7u8 && code[0x0937] == 0x3du8,
        code[0x0938] == 0xc4u8 && code[0x0939] == 0xc1u8 && code[0x093a] == 0x05u8 && code[0x093b] == 0x73u8 && code[0x093c] == 0xd7u8 && code[0x093d] == 0x03u8,
        code[0x093e] == 0xc4u8 && code[0x093f] == 0x41u8 && code[0x0940] == 0x0du8 && code[0x0941] == 0xebu8 && code[0x0942] == 0xf7u8,
        code[0x0943] == 0xc4u8 && code[0x0944] == 0x41u8 && code[0x0945] == 0x25u8 && code[0x0946] == 0xdfu8 && code[0x0947] == 0xfcu8,
        code[0x0948] == 0xc4u8 && code[0x0949] == 0x41u8 && code[0x094a] == 0x2du8 && code[0x094b] == 0xefu8 && code[0x094c] == 0xffu8,
        code[0x094d] == 0xc4u8 && code[0x094e] == 0x41u8 && code[0x094f] == 0x7eu8 && code[0x0950] == 0x7fu8 && code[0x0951] == 0xb8u8 && code[0x0952] == 0xa0u8 && code[0x0953] == 0x00u8 && code[0x0954] == 0x00u8 && code[0x0955] == 0x00u8,
        code[0x0956] == 0xc4u8 && code[0x0957] == 0x41u8 && code[0x0958] == 0x1du8 && code[0x0959] == 0xdfu8 && code[0x095a] == 0xfdu8,
        code[0x095b] == 0xc4u8 && code[0x095c] == 0x41u8 && code[0x095d] == 0x25u8 && code[0x095e] == 0xefu8 && code[0x095f] == 0xffu8,
        code[0x0960] == 0xc4u8 && code[0x0961] == 0x41u8 && code[0x0962] == 0x7eu8 && code[0x0963] == 0x7fu8 && code[0x0964] == 0xb8u8 && code[0x0965] == 0xc0u8 && code[0x0966] == 0x00u8 && code[0x0967] == 0x00u8 && code[0x0968] == 0x00u8,
        code[0x0969] == 0xc4u8 && code[0x096a] == 0x41u8 && code[0x096b] == 0x15u8 && code[0x096c] == 0xdfu8 && code[0x096d] == 0xfeu8,
        code[0x096e] == 0xc4u8 && code[0x096f] == 0x41u8 && code[0x0970] == 0x1du8 && code[0x0971] == 0xefu8 && code[0x0972] == 0xffu8,
        code[0x0973] == 0xc4u8 && code[0x0974] == 0x41u8 && code[0x0975] == 0x7eu8 && code[0x0976] == 0x7fu8 && code[0x0977] == 0xb8u8 && code[0x0978] == 0xe0u8 && code[0x0979] == 0x00u8 && code[0x097a] == 0x00u8 && code[0x097b] == 0x00u8,
        code[0x097c] == 0xc4u8 && code[0x097d] == 0x41u8 && code[0x097e] == 0x0du8 && code[0x097f] == 0xdfu8 && code[0x0980] == 0xfau8,
        code[0x0981] == 0xc4u8 && code[0x0982] == 0x41u8 && code[0x0983] == 0x15u8 && code[0x0984] == 0xefu8 && code[0x0985] == 0xffu8,
        code[0x0986] == 0xc4u8 && code[0x0987] == 0x41u8 && code[0x0988] == 0x7eu8 && code[0x0989] == 0x7fu8 && code[0x098a] == 0xb8u8 && code[0x098b] == 0x00u8 && code[0x098c] == 0x01u8 && code[0x098d] == 0x00u8 && code[0x098e] == 0x00u8,
        code[0x098f] == 0xc4u8 && code[0x0990] == 0x41u8 && code[0x0991] == 0x2du8 && code[0x0992] == 0xdfu8 && code[0x0993] == 0xfbu8,
        code[0x0994] == 0xc4u8 && code[0x0995] == 0x41u8 && code[0x0996] == 0x0du8 && code[0x0997] == 0xefu8 && code[0x0998] == 0xffu8,
        code[0x0999] == 0xc4u8 && code[0x099a] == 0x41u8 && code[0x099b] == 0x7eu8 && code[0x099c] == 0x7fu8 && code[0x099d] == 0xb8u8 && code[0x099e] == 0x20u8 && code[0x099f] == 0x01u8 && code[0x09a0] == 0x00u8 && code[0x09a1] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x08ab, 0x09a2) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x80u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8,
        0x2du8, 0x73u8, 0xf7u8, 0x1cu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x24u8, 0xc4u8, 0x41u8, 0x2du8, 0xebu8, 0xd7u8, 0xc4u8,
        0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x40u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8, 0x25u8,
        0x73u8, 0xf7u8, 0x14u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x2cu8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8,
        0x7eu8, 0x6fu8, 0xb8u8, 0x60u8, 0x04u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfdu8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8,
        0x03u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x3du8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8,
        0xb8u8, 0x20u8, 0x05u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x2du8, 0xc4u8,
        0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x13u8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xe0u8,
        0x05u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x3du8, 0xc4u8, 0xc1u8, 0x05u8,
        0x73u8, 0xd7u8, 0x03u8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8,
        0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8,
        0xc4u8, 0x41u8, 0x25u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xc0u8, 0x00u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x15u8, 0xdfu8, 0xfeu8, 0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xe0u8, 0x00u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0x00u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8,
        0x7eu8, 0x7fu8, 0xb8u8, 0x20u8, 0x01u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ row `y = 1` (`40` instructions, writing `out[5..10]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row1_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x08abu64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0943u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[5 + x],
{
    lemma_keccak_odd_row1_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(896u32) == 896i64) by (bit_vector);
    assert(0x80u8 == ((896u32) & 0xffu32) as u8 && 0x03u8 == (((896u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((896u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((896u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1088u32) == 1088i64) by (bit_vector);
    assert(0x40u8 == ((1088u32) & 0xffu32) as u8 && 0x04u8 == (((1088u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1088u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1088u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1120u32) == 1120i64) by (bit_vector);
    assert(0x60u8 == ((1120u32) & 0xffu32) as u8 && 0x04u8 == (((1120u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1120u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1120u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1312u32) == 1312i64) by (bit_vector);
    assert(0x20u8 == ((1312u32) & 0xffu32) as u8 && 0x05u8 == (((1312u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1312u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1312u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1504u32) == 1504i64) by (bit_vector);
    assert(0xe0u8 == ((1504u32) & 0xffu32) as u8 && 0x05u8 == (((1504u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1504u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1504u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 896 + l * 8) as u64) == in_state[l][3] by { assert(((r8_ptr as int) + 896 + l * 8) as u64 == ((r8_ptr as int) + 800 + 3 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x08ab, s0.rip, false, 15u8, REG_R8, 896i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x08b4, s0.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x08b9, s0.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 10u8, 15u8, 28u8);
    lemma_decode_vex3_shift_imm(code, 0x08bf, s0.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 36u8);
    lemma_decode_vex3_bin_rr(code, 0x08c5, s0.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 10u8, 10u8, 15u8);
    let s5 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s0, 0x08ab, r8_ptr, 896i64, 2u8, 5usize, 8u8, 10u8, 28u8, 36u8, [in_state[0][3], in_state[1][3], in_state[2][3], in_state[3][3]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s5, 0, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 1088 + l * 8) as u64) == in_state[l][9] by { assert(((r8_ptr as int) + 1088 + l * 8) as u64 == ((r8_ptr as int) + 800 + 9 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x08ca, s5.rip, false, 15u8, REG_R8, 1088i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x08d3, s5.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x08d8, s5.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 20u8);
    lemma_decode_vex3_shift_imm(code, 0x08de, s5.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 44u8);
    lemma_decode_vex3_bin_rr(code, 0x08e4, s5.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s10 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s5, 0x08ca, r8_ptr, 1088i64, 2u8, 5usize, 9u8, 11u8, 20u8, 44u8, [in_state[0][9], in_state[1][9], in_state[2][9], in_state[3][9]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s10, 5, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s10.mem, ((r8_ptr as int) + 1120 + l * 8) as u64) == in_state[l][10] by { assert(((r8_ptr as int) + 1120 + l * 8) as u64 == ((r8_ptr as int) + 800 + 10 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s10.ymm, 5u8), l) == spec_theta_d(in_state[l], 0) by { assert((5 + 0int) as u8 == 5u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x08e9, s10.rip, false, 15u8, REG_R8, 1120i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x08f2, s10.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 5u8);
    lemma_decode_vex3_shift_imm(code, 0x08f6, s10.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 3u8);
    lemma_decode_vex3_shift_imm(code, 0x08fc, s10.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 61u8);
    lemma_decode_vex3_bin_rr(code, 0x0902, s10.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s15 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 10, s10, 0x08e9, r8_ptr, 1120i64, 2u8, 4usize, 5u8, 12u8, 3u8, 61u8, [in_state[0][10], in_state[1][10], in_state[2][10], in_state[3][10]], [spec_theta_d(in_state[0], 0), spec_theta_d(in_state[1], 0), spec_theta_d(in_state[2], 0), spec_theta_d(in_state[3], 0)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s10, s15, 10, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1312 + l * 8) as u64) == in_state[l][16] by { assert(((r8_ptr as int) + 1312 + l * 8) as u64 == ((r8_ptr as int) + 800 + 16 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s15.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0907, s15.rip, false, 15u8, REG_R8, 1312i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0910, s15.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x0914, s15.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 45u8);
    lemma_decode_vex3_shift_imm(code, 0x091a, s15.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 19u8);
    lemma_decode_vex3_bin_rr(code, 0x0920, s15.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s20 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 15, s15, 0x0907, r8_ptr, 1312i64, 2u8, 4usize, 6u8, 13u8, 45u8, 19u8, [in_state[0][16], in_state[1][16], in_state[2][16], in_state[3][16]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s15, s20, 15, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s20.mem, ((r8_ptr as int) + 1504 + l * 8) as u64) == in_state[l][22] by { assert(((r8_ptr as int) + 1504 + l * 8) as u64 == ((r8_ptr as int) + 800 + 22 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0925, s20.rip, false, 15u8, REG_R8, 1504i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x092e, s20.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x0932, s20.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 61u8);
    lemma_decode_vex3_shift_imm(code, 0x0938, s20.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 3u8);
    lemma_decode_vex3_bin_rr(code, 0x093e, s20.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s25 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 20, s20, 0x0925, r8_ptr, 1504i64, 2u8, 4usize, 7u8, 14u8, 61u8, 3u8, [in_state[0][22], in_state[1][22], in_state[2][22], in_state[3][22]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[5 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        if x == 0 { assert(spec_keccak_rho_offset(3) == 28u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[5]); }
        if x == 1 { assert(spec_keccak_rho_offset(9) == 20u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[6]); }
        if x == 2 { assert(spec_keccak_rho_offset(10) == 3u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[7]); }
        if x == 3 { assert(spec_keccak_rho_offset(16) == 45u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[8]); }
        if x == 4 { assert(spec_keccak_rho_offset(22) == 61u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[9]); }
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row1_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 15 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0943u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[5 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x09a2u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 160) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 160 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[5 + x],
{
    lemma_keccak_odd_row1_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(160u32) == 160i64) by (bit_vector);
    assert(0xa0u8 == ((160u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((160u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(192u32) == 192i64) by (bit_vector);
    assert(0xc0u8 == ((192u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((192u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(224u32) == 224i64) by (bit_vector);
    assert(0xe0u8 == ((224u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((224u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(256u32) == 256i64) by (bit_vector);
    assert(0x00u8 == ((256u32) & 0xffu32) as u8 && 0x01u8 == (((256u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((256u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((256u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(288u32) == 288i64) by (bit_vector);
    assert(0x20u8 == ((288u32) & 0xffu32) as u8 && 0x01u8 == (((288u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((288u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((288u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][5] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][6] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][7] by { assert((10 + 2int) as u8 == 12u8); };
    lemma_decode_vex3_bin_rr(code, 0x0943, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    lemma_decode_vex3_bin_rr(code, 0x0948, s0.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x094d, s0.rip.wrapping_add(10u64), true, 15u8, REG_R8, 160i64, 2u8);
    let s3 = lemma_keccak_chi_store3(code, code_base, exts, idx + 0, s0, 0x0943, r8_ptr, 160i64, 2u8, 10u8, 11u8, 12u8, [b_pi[0][5], b_pi[1][5], b_pi[2][5], b_pi[3][5]], [b_pi[0][6], b_pi[1][6], b_pi[2][6], b_pi[3][6]], [b_pi[0][7], b_pi[1][7], b_pi[2][7], b_pi[3][7]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s3, 0, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 11u8), l) == b_pi[l][6] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 12u8), l) == b_pi[l][7] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 13u8), l) == b_pi[l][8] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x0956, s3.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x095b, s3.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0960, s3.rip.wrapping_add(10u64), true, 15u8, REG_R8, 192i64, 2u8);
    let s6 = lemma_keccak_chi_store3(code, code_base, exts, idx + 3, s3, 0x0956, r8_ptr, 192i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][6], b_pi[1][6], b_pi[2][6], b_pi[3][6]], [b_pi[0][7], b_pi[1][7], b_pi[2][7], b_pi[3][7]], [b_pi[0][8], b_pi[1][8], b_pi[2][8], b_pi[3][8]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s6, 3, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 12u8), l) == b_pi[l][7] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 13u8), l) == b_pi[l][8] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 14u8), l) == b_pi[l][9] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x0969, s6.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x096e, s6.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0973, s6.rip.wrapping_add(10u64), true, 15u8, REG_R8, 224i64, 2u8);
    let s9 = lemma_keccak_chi_store3(code, code_base, exts, idx + 6, s6, 0x0969, r8_ptr, 224i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][7], b_pi[1][7], b_pi[2][7], b_pi[3][7]], [b_pi[0][8], b_pi[1][8], b_pi[2][8], b_pi[3][8]], [b_pi[0][9], b_pi[1][9], b_pi[2][9], b_pi[3][9]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s9, 6, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 13u8), l) == b_pi[l][8] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 14u8), l) == b_pi[l][9] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 10u8), l) == b_pi[l][5] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x097c, s9.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x0981, s9.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0986, s9.rip.wrapping_add(10u64), true, 15u8, REG_R8, 256i64, 2u8);
    let s12 = lemma_keccak_chi_store3(code, code_base, exts, idx + 9, s9, 0x097c, r8_ptr, 256i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][8], b_pi[1][8], b_pi[2][8], b_pi[3][8]], [b_pi[0][9], b_pi[1][9], b_pi[2][9], b_pi[3][9]], [b_pi[0][5], b_pi[1][5], b_pi[2][5], b_pi[3][5]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s12, 9, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 14u8), l) == b_pi[l][9] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == b_pi[l][5] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == b_pi[l][6] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x098f, s12.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x0994, s12.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0999, s12.rip.wrapping_add(10u64), true, 15u8, REG_R8, 288i64, 2u8);
    let s15 = lemma_keccak_chi_store3(code, code_base, exts, idx + 12, s12, 0x098f, r8_ptr, 288i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][9], b_pi[1][9], b_pi[2][9], b_pi[3][9]], [b_pi[0][5], b_pi[1][5], b_pi[2][5], b_pi[3][5]], [b_pi[0][6], b_pi[1][6], b_pi[2][6], b_pi[3][6]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s15, 12, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 160 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[5 + x] by {
        reveal(spec_keccak_chi);
        if x == 0 { assert(160 + 0 * 32 == 160); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 160 + l * 8) as u64) == spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 160 + l * 8) as u64)); }
        else if x == 1 { assert(160 + 1 * 32 == 192); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 192 + l * 8) as u64) == spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 192 + l * 8) as u64)); }
        else if x == 2 { assert(160 + 2 * 32 == 224); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 224 + l * 8) as u64) == spec_read_u64_mem(s9.mem, ((r8_ptr as int) + 224 + l * 8) as u64)); }
        else if x == 3 { assert(160 + 3 * 32 == 256); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 256 + l * 8) as u64) == spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 256 + l * 8) as u64)); }
        else { assert(160 + 4 * 32 == 288); }
    };
    s15
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_row1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x08abu64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x09a2u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 160) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 160 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[5 + x],
{
    let s25 = lemma_keccak_odd_row1_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s40 = lemma_keccak_odd_row1_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s40, 25, 15);
    s40
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row2_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x09a2] == 0xc4u8 && code[0x09a3] == 0x41u8 && code[0x09a4] == 0x7eu8 && code[0x09a5] == 0x6fu8 && code[0x09a6] == 0xb8u8 && code[0x09a7] == 0x40u8 && code[0x09a8] == 0x03u8 && code[0x09a9] == 0x00u8 && code[0x09aa] == 0x00u8,
        code[0x09ab] == 0xc5u8 && code[0x09ac] == 0x05u8 && code[0x09ad] == 0xefu8 && code[0x09ae] == 0xfeu8,
        code[0x09af] == 0xc4u8 && code[0x09b0] == 0xc1u8 && code[0x09b1] == 0x2du8 && code[0x09b2] == 0x73u8 && code[0x09b3] == 0xf7u8 && code[0x09b4] == 0x01u8,
        code[0x09b5] == 0xc4u8 && code[0x09b6] == 0xc1u8 && code[0x09b7] == 0x05u8 && code[0x09b8] == 0x73u8 && code[0x09b9] == 0xd7u8 && code[0x09ba] == 0x3fu8,
        code[0x09bb] == 0xc4u8 && code[0x09bc] == 0x41u8 && code[0x09bd] == 0x2du8 && code[0x09be] == 0xebu8 && code[0x09bf] == 0xd7u8,
        code[0x09c0] == 0xc4u8 && code[0x09c1] == 0x41u8 && code[0x09c2] == 0x7eu8 && code[0x09c3] == 0x6fu8 && code[0x09c4] == 0xb8u8 && code[0x09c5] == 0x00u8 && code[0x09c6] == 0x04u8 && code[0x09c7] == 0x00u8 && code[0x09c8] == 0x00u8,
        code[0x09c9] == 0xc5u8 && code[0x09ca] == 0x05u8 && code[0x09cb] == 0xefu8 && code[0x09cc] == 0xffu8,
        code[0x09cd] == 0xc4u8 && code[0x09ce] == 0xc1u8 && code[0x09cf] == 0x25u8 && code[0x09d0] == 0x73u8 && code[0x09d1] == 0xf7u8 && code[0x09d2] == 0x06u8,
        code[0x09d3] == 0xc4u8 && code[0x09d4] == 0xc1u8 && code[0x09d5] == 0x05u8 && code[0x09d6] == 0x73u8 && code[0x09d7] == 0xd7u8 && code[0x09d8] == 0x3au8,
        code[0x09d9] == 0xc4u8 && code[0x09da] == 0x41u8 && code[0x09db] == 0x25u8 && code[0x09dc] == 0xebu8 && code[0x09dd] == 0xdfu8,
        code[0x09de] == 0xc4u8 && code[0x09df] == 0x41u8 && code[0x09e0] == 0x7eu8 && code[0x09e1] == 0x6fu8 && code[0x09e2] == 0xb8u8 && code[0x09e3] == 0xc0u8 && code[0x09e4] == 0x04u8 && code[0x09e5] == 0x00u8 && code[0x09e6] == 0x00u8,
        code[0x09e7] == 0xc4u8 && code[0x09e8] == 0x41u8 && code[0x09e9] == 0x05u8 && code[0x09ea] == 0xefu8 && code[0x09eb] == 0xf8u8,
        code[0x09ec] == 0xc4u8 && code[0x09ed] == 0xc1u8 && code[0x09ee] == 0x1du8 && code[0x09ef] == 0x73u8 && code[0x09f0] == 0xf7u8 && code[0x09f1] == 0x19u8,
        code[0x09f2] == 0xc4u8 && code[0x09f3] == 0xc1u8 && code[0x09f4] == 0x05u8 && code[0x09f5] == 0x73u8 && code[0x09f6] == 0xd7u8 && code[0x09f7] == 0x27u8,
        code[0x09f8] == 0xc4u8 && code[0x09f9] == 0x41u8 && code[0x09fa] == 0x1du8 && code[0x09fb] == 0xebu8 && code[0x09fc] == 0xe7u8,
        code[0x09fd] == 0xc4u8 && code[0x09fe] == 0x41u8 && code[0x09ff] == 0x7eu8 && code[0x0a00] == 0x6fu8 && code[0x0a01] == 0xb8u8 && code[0x0a02] == 0x80u8 && code[0x0a03] == 0x05u8 && code[0x0a04] == 0x00u8 && code[0x0a05] == 0x00u8,
        code[0x0a06] == 0xc4u8 && code[0x0a07] == 0x41u8 && code[0x0a08] == 0x05u8 && code[0x0a09] == 0xefu8 && code[0x0a0a] == 0xf9u8,
        code[0x0a0b] == 0xc4u8 && code[0x0a0c] == 0xc1u8 && code[0x0a0d] == 0x15u8 && code[0x0a0e] == 0x73u8 && code[0x0a0f] == 0xf7u8 && code[0x0a10] == 0x08u8,
        code[0x0a11] == 0xc4u8 && code[0x0a12] == 0xc1u8 && code[0x0a13] == 0x05u8 && code[0x0a14] == 0x73u8 && code[0x0a15] == 0xd7u8 && code[0x0a16] == 0x38u8,
        code[0x0a17] == 0xc4u8 && code[0x0a18] == 0x41u8 && code[0x0a19] == 0x15u8 && code[0x0a1a] == 0xebu8 && code[0x0a1b] == 0xefu8,
        code[0x0a1c] == 0xc4u8 && code[0x0a1d] == 0x41u8 && code[0x0a1e] == 0x7eu8 && code[0x0a1f] == 0x6fu8 && code[0x0a20] == 0xb8u8 && code[0x0a21] == 0xa0u8 && code[0x0a22] == 0x05u8 && code[0x0a23] == 0x00u8 && code[0x0a24] == 0x00u8,
        code[0x0a25] == 0xc5u8 && code[0x0a26] == 0x05u8 && code[0x0a27] == 0xefu8 && code[0x0a28] == 0xfdu8,
        code[0x0a29] == 0xc4u8 && code[0x0a2a] == 0xc1u8 && code[0x0a2b] == 0x0du8 && code[0x0a2c] == 0x73u8 && code[0x0a2d] == 0xf7u8 && code[0x0a2e] == 0x12u8,
        code[0x0a2f] == 0xc4u8 && code[0x0a30] == 0xc1u8 && code[0x0a31] == 0x05u8 && code[0x0a32] == 0x73u8 && code[0x0a33] == 0xd7u8 && code[0x0a34] == 0x2eu8,
        code[0x0a35] == 0xc4u8 && code[0x0a36] == 0x41u8 && code[0x0a37] == 0x0du8 && code[0x0a38] == 0xebu8 && code[0x0a39] == 0xf7u8,
        code[0x0a3a] == 0xc4u8 && code[0x0a3b] == 0x41u8 && code[0x0a3c] == 0x25u8 && code[0x0a3d] == 0xdfu8 && code[0x0a3e] == 0xfcu8,
        code[0x0a3f] == 0xc4u8 && code[0x0a40] == 0x41u8 && code[0x0a41] == 0x2du8 && code[0x0a42] == 0xefu8 && code[0x0a43] == 0xffu8,
        code[0x0a44] == 0xc4u8 && code[0x0a45] == 0x41u8 && code[0x0a46] == 0x7eu8 && code[0x0a47] == 0x7fu8 && code[0x0a48] == 0xb8u8 && code[0x0a49] == 0x40u8 && code[0x0a4a] == 0x01u8 && code[0x0a4b] == 0x00u8 && code[0x0a4c] == 0x00u8,
        code[0x0a4d] == 0xc4u8 && code[0x0a4e] == 0x41u8 && code[0x0a4f] == 0x1du8 && code[0x0a50] == 0xdfu8 && code[0x0a51] == 0xfdu8,
        code[0x0a52] == 0xc4u8 && code[0x0a53] == 0x41u8 && code[0x0a54] == 0x25u8 && code[0x0a55] == 0xefu8 && code[0x0a56] == 0xffu8,
        code[0x0a57] == 0xc4u8 && code[0x0a58] == 0x41u8 && code[0x0a59] == 0x7eu8 && code[0x0a5a] == 0x7fu8 && code[0x0a5b] == 0xb8u8 && code[0x0a5c] == 0x60u8 && code[0x0a5d] == 0x01u8 && code[0x0a5e] == 0x00u8 && code[0x0a5f] == 0x00u8,
        code[0x0a60] == 0xc4u8 && code[0x0a61] == 0x41u8 && code[0x0a62] == 0x15u8 && code[0x0a63] == 0xdfu8 && code[0x0a64] == 0xfeu8,
        code[0x0a65] == 0xc4u8 && code[0x0a66] == 0x41u8 && code[0x0a67] == 0x1du8 && code[0x0a68] == 0xefu8 && code[0x0a69] == 0xffu8,
        code[0x0a6a] == 0xc4u8 && code[0x0a6b] == 0x41u8 && code[0x0a6c] == 0x7eu8 && code[0x0a6d] == 0x7fu8 && code[0x0a6e] == 0xb8u8 && code[0x0a6f] == 0x80u8 && code[0x0a70] == 0x01u8 && code[0x0a71] == 0x00u8 && code[0x0a72] == 0x00u8,
        code[0x0a73] == 0xc4u8 && code[0x0a74] == 0x41u8 && code[0x0a75] == 0x0du8 && code[0x0a76] == 0xdfu8 && code[0x0a77] == 0xfau8,
        code[0x0a78] == 0xc4u8 && code[0x0a79] == 0x41u8 && code[0x0a7a] == 0x15u8 && code[0x0a7b] == 0xefu8 && code[0x0a7c] == 0xffu8,
        code[0x0a7d] == 0xc4u8 && code[0x0a7e] == 0x41u8 && code[0x0a7f] == 0x7eu8 && code[0x0a80] == 0x7fu8 && code[0x0a81] == 0xb8u8 && code[0x0a82] == 0xa0u8 && code[0x0a83] == 0x01u8 && code[0x0a84] == 0x00u8 && code[0x0a85] == 0x00u8,
        code[0x0a86] == 0xc4u8 && code[0x0a87] == 0x41u8 && code[0x0a88] == 0x2du8 && code[0x0a89] == 0xdfu8 && code[0x0a8a] == 0xfbu8,
        code[0x0a8b] == 0xc4u8 && code[0x0a8c] == 0x41u8 && code[0x0a8d] == 0x0du8 && code[0x0a8e] == 0xefu8 && code[0x0a8f] == 0xffu8,
        code[0x0a90] == 0xc4u8 && code[0x0a91] == 0x41u8 && code[0x0a92] == 0x7eu8 && code[0x0a93] == 0x7fu8 && code[0x0a94] == 0xb8u8 && code[0x0a95] == 0xc0u8 && code[0x0a96] == 0x01u8 && code[0x0a97] == 0x00u8 && code[0x0a98] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x09a2, 0x0a99) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x40u8, 0x03u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x2du8,
        0x73u8, 0xf7u8, 0x01u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x3fu8, 0xc4u8, 0x41u8, 0x2du8, 0xebu8, 0xd7u8, 0xc4u8, 0x41u8,
        0x7eu8, 0x6fu8, 0xb8u8, 0x00u8, 0x04u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8, 0xf7u8,
        0x06u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x3au8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8,
        0xb8u8, 0xc0u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8, 0x19u8,
        0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x27u8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8,
        0x80u8, 0x05u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x08u8, 0xc4u8,
        0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x38u8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xa0u8,
        0x05u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfdu8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x12u8, 0xc4u8, 0xc1u8, 0x05u8,
        0x73u8, 0xd7u8, 0x2eu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8,
        0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x40u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8,
        0xc4u8, 0x41u8, 0x25u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x60u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x15u8, 0xdfu8, 0xfeu8, 0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x80u8, 0x01u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0xa0u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8,
        0x7eu8, 0x7fu8, 0xb8u8, 0xc0u8, 0x01u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ row `y = 2` (`40` instructions, writing `out[10..15]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row2_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x09a2u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0a3au64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[10 + x],
{
    lemma_keccak_odd_row2_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(832u32) == 832i64) by (bit_vector);
    assert(0x40u8 == ((832u32) & 0xffu32) as u8 && 0x03u8 == (((832u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((832u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((832u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1024u32) == 1024i64) by (bit_vector);
    assert(0x00u8 == ((1024u32) & 0xffu32) as u8 && 0x04u8 == (((1024u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1024u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1024u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1216u32) == 1216i64) by (bit_vector);
    assert(0xc0u8 == ((1216u32) & 0xffu32) as u8 && 0x04u8 == (((1216u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1216u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1216u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1408u32) == 1408i64) by (bit_vector);
    assert(0x80u8 == ((1408u32) & 0xffu32) as u8 && 0x05u8 == (((1408u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1408u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1408u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1440u32) == 1440i64) by (bit_vector);
    assert(0xa0u8 == ((1440u32) & 0xffu32) as u8 && 0x05u8 == (((1440u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1440u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1440u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 832 + l * 8) as u64) == in_state[l][1] by { assert(((r8_ptr as int) + 832 + l * 8) as u64 == ((r8_ptr as int) + 800 + 1 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x09a2, s0.rip, false, 15u8, REG_R8, 832i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x09ab, s0.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x09af, s0.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 10u8, 15u8, 1u8);
    lemma_decode_vex3_shift_imm(code, 0x09b5, s0.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 63u8);
    lemma_decode_vex3_bin_rr(code, 0x09bb, s0.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 10u8, 10u8, 15u8);
    let s5 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s0, 0x09a2, r8_ptr, 832i64, 2u8, 4usize, 6u8, 10u8, 1u8, 63u8, [in_state[0][1], in_state[1][1], in_state[2][1], in_state[3][1]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s5, 0, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 1024 + l * 8) as u64) == in_state[l][7] by { assert(((r8_ptr as int) + 1024 + l * 8) as u64 == ((r8_ptr as int) + 800 + 7 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x09c0, s5.rip, false, 15u8, REG_R8, 1024i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x09c9, s5.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x09cd, s5.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x09d3, s5.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 58u8);
    lemma_decode_vex3_bin_rr(code, 0x09d9, s5.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s10 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s5, 0x09c0, r8_ptr, 1024i64, 2u8, 4usize, 7u8, 11u8, 6u8, 58u8, [in_state[0][7], in_state[1][7], in_state[2][7], in_state[3][7]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s10, 5, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s10.mem, ((r8_ptr as int) + 1216 + l * 8) as u64) == in_state[l][13] by { assert(((r8_ptr as int) + 1216 + l * 8) as u64 == ((r8_ptr as int) + 800 + 13 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s10.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x09de, s10.rip, false, 15u8, REG_R8, 1216i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x09e7, s10.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x09ec, s10.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 25u8);
    lemma_decode_vex3_shift_imm(code, 0x09f2, s10.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 39u8);
    lemma_decode_vex3_bin_rr(code, 0x09f8, s10.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s15 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 10, s10, 0x09de, r8_ptr, 1216i64, 2u8, 5usize, 8u8, 12u8, 25u8, 39u8, [in_state[0][13], in_state[1][13], in_state[2][13], in_state[3][13]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s10, s15, 10, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1408 + l * 8) as u64) == in_state[l][19] by { assert(((r8_ptr as int) + 1408 + l * 8) as u64 == ((r8_ptr as int) + 800 + 19 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s15.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x09fd, s15.rip, false, 15u8, REG_R8, 1408i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0a06, s15.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x0a0b, s15.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x0a11, s15.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 56u8);
    lemma_decode_vex3_bin_rr(code, 0x0a17, s15.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s20 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 15, s15, 0x09fd, r8_ptr, 1408i64, 2u8, 5usize, 9u8, 13u8, 8u8, 56u8, [in_state[0][19], in_state[1][19], in_state[2][19], in_state[3][19]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s15, s20, 15, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s20.mem, ((r8_ptr as int) + 1440 + l * 8) as u64) == in_state[l][20] by { assert(((r8_ptr as int) + 1440 + l * 8) as u64 == ((r8_ptr as int) + 800 + 20 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 5u8), l) == spec_theta_d(in_state[l], 0) by { assert((5 + 0int) as u8 == 5u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0a1c, s20.rip, false, 15u8, REG_R8, 1440i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0a25, s20.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 5u8);
    lemma_decode_vex3_shift_imm(code, 0x0a29, s20.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 18u8);
    lemma_decode_vex3_shift_imm(code, 0x0a2f, s20.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 46u8);
    lemma_decode_vex3_bin_rr(code, 0x0a35, s20.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s25 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 20, s20, 0x0a1c, r8_ptr, 1440i64, 2u8, 4usize, 5u8, 14u8, 18u8, 46u8, [in_state[0][20], in_state[1][20], in_state[2][20], in_state[3][20]], [spec_theta_d(in_state[0], 0), spec_theta_d(in_state[1], 0), spec_theta_d(in_state[2], 0), spec_theta_d(in_state[3], 0)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[10 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        if x == 0 { assert(spec_keccak_rho_offset(1) == 1u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[10]); }
        if x == 1 { assert(spec_keccak_rho_offset(7) == 6u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[11]); }
        if x == 2 { assert(spec_keccak_rho_offset(13) == 25u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[12]); }
        if x == 3 { assert(spec_keccak_rho_offset(19) == 8u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[13]); }
        if x == 4 { assert(spec_keccak_rho_offset(20) == 18u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[14]); }
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row2_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 15 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0a3au64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[10 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0a99u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 320) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 320 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[10 + x],
{
    lemma_keccak_odd_row2_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(320u32) == 320i64) by (bit_vector);
    assert(0x40u8 == ((320u32) & 0xffu32) as u8 && 0x01u8 == (((320u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((320u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((320u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(352u32) == 352i64) by (bit_vector);
    assert(0x60u8 == ((352u32) & 0xffu32) as u8 && 0x01u8 == (((352u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((352u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((352u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(384u32) == 384i64) by (bit_vector);
    assert(0x80u8 == ((384u32) & 0xffu32) as u8 && 0x01u8 == (((384u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((384u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((384u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(416u32) == 416i64) by (bit_vector);
    assert(0xa0u8 == ((416u32) & 0xffu32) as u8 && 0x01u8 == (((416u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((416u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((416u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(448u32) == 448i64) by (bit_vector);
    assert(0xc0u8 == ((448u32) & 0xffu32) as u8 && 0x01u8 == (((448u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((448u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((448u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][10] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][11] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][12] by { assert((10 + 2int) as u8 == 12u8); };
    lemma_decode_vex3_bin_rr(code, 0x0a3a, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    lemma_decode_vex3_bin_rr(code, 0x0a3f, s0.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0a44, s0.rip.wrapping_add(10u64), true, 15u8, REG_R8, 320i64, 2u8);
    let s3 = lemma_keccak_chi_store3(code, code_base, exts, idx + 0, s0, 0x0a3a, r8_ptr, 320i64, 2u8, 10u8, 11u8, 12u8, [b_pi[0][10], b_pi[1][10], b_pi[2][10], b_pi[3][10]], [b_pi[0][11], b_pi[1][11], b_pi[2][11], b_pi[3][11]], [b_pi[0][12], b_pi[1][12], b_pi[2][12], b_pi[3][12]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s3, 0, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 11u8), l) == b_pi[l][11] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 12u8), l) == b_pi[l][12] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 13u8), l) == b_pi[l][13] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x0a4d, s3.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x0a52, s3.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0a57, s3.rip.wrapping_add(10u64), true, 15u8, REG_R8, 352i64, 2u8);
    let s6 = lemma_keccak_chi_store3(code, code_base, exts, idx + 3, s3, 0x0a4d, r8_ptr, 352i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][11], b_pi[1][11], b_pi[2][11], b_pi[3][11]], [b_pi[0][12], b_pi[1][12], b_pi[2][12], b_pi[3][12]], [b_pi[0][13], b_pi[1][13], b_pi[2][13], b_pi[3][13]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s6, 3, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 12u8), l) == b_pi[l][12] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 13u8), l) == b_pi[l][13] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 14u8), l) == b_pi[l][14] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x0a60, s6.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x0a65, s6.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0a6a, s6.rip.wrapping_add(10u64), true, 15u8, REG_R8, 384i64, 2u8);
    let s9 = lemma_keccak_chi_store3(code, code_base, exts, idx + 6, s6, 0x0a60, r8_ptr, 384i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][12], b_pi[1][12], b_pi[2][12], b_pi[3][12]], [b_pi[0][13], b_pi[1][13], b_pi[2][13], b_pi[3][13]], [b_pi[0][14], b_pi[1][14], b_pi[2][14], b_pi[3][14]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s9, 6, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 13u8), l) == b_pi[l][13] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 14u8), l) == b_pi[l][14] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 10u8), l) == b_pi[l][10] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x0a73, s9.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x0a78, s9.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0a7d, s9.rip.wrapping_add(10u64), true, 15u8, REG_R8, 416i64, 2u8);
    let s12 = lemma_keccak_chi_store3(code, code_base, exts, idx + 9, s9, 0x0a73, r8_ptr, 416i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][13], b_pi[1][13], b_pi[2][13], b_pi[3][13]], [b_pi[0][14], b_pi[1][14], b_pi[2][14], b_pi[3][14]], [b_pi[0][10], b_pi[1][10], b_pi[2][10], b_pi[3][10]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s12, 9, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 14u8), l) == b_pi[l][14] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == b_pi[l][10] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == b_pi[l][11] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x0a86, s12.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x0a8b, s12.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0a90, s12.rip.wrapping_add(10u64), true, 15u8, REG_R8, 448i64, 2u8);
    let s15 = lemma_keccak_chi_store3(code, code_base, exts, idx + 12, s12, 0x0a86, r8_ptr, 448i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][14], b_pi[1][14], b_pi[2][14], b_pi[3][14]], [b_pi[0][10], b_pi[1][10], b_pi[2][10], b_pi[3][10]], [b_pi[0][11], b_pi[1][11], b_pi[2][11], b_pi[3][11]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s15, 12, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 320 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[10 + x] by {
        reveal(spec_keccak_chi);
        if x == 0 { assert(320 + 0 * 32 == 320); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 320 + l * 8) as u64) == spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 320 + l * 8) as u64)); }
        else if x == 1 { assert(320 + 1 * 32 == 352); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 352 + l * 8) as u64) == spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 352 + l * 8) as u64)); }
        else if x == 2 { assert(320 + 2 * 32 == 384); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 384 + l * 8) as u64) == spec_read_u64_mem(s9.mem, ((r8_ptr as int) + 384 + l * 8) as u64)); }
        else if x == 3 { assert(320 + 3 * 32 == 416); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 416 + l * 8) as u64) == spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 416 + l * 8) as u64)); }
        else { assert(320 + 4 * 32 == 448); }
    };
    s15
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_row2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x09a2u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0a99u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 320) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 320 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[10 + x],
{
    let s25 = lemma_keccak_odd_row2_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s40 = lemma_keccak_odd_row2_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s40, 25, 15);
    s40
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row3_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x0a99] == 0xc4u8 && code[0x0a9a] == 0x41u8 && code[0x0a9b] == 0x7eu8 && code[0x0a9c] == 0x6fu8 && code[0x0a9d] == 0xb8u8 && code[0x0a9e] == 0xa0u8 && code[0x0a9f] == 0x03u8 && code[0x0aa0] == 0x00u8 && code[0x0aa1] == 0x00u8,
        code[0x0aa2] == 0xc4u8 && code[0x0aa3] == 0x41u8 && code[0x0aa4] == 0x05u8 && code[0x0aa5] == 0xefu8 && code[0x0aa6] == 0xf9u8,
        code[0x0aa7] == 0xc4u8 && code[0x0aa8] == 0xc1u8 && code[0x0aa9] == 0x2du8 && code[0x0aaa] == 0x73u8 && code[0x0aab] == 0xf7u8 && code[0x0aac] == 0x1bu8,
        code[0x0aad] == 0xc4u8 && code[0x0aae] == 0xc1u8 && code[0x0aaf] == 0x05u8 && code[0x0ab0] == 0x73u8 && code[0x0ab1] == 0xd7u8 && code[0x0ab2] == 0x25u8,
        code[0x0ab3] == 0xc4u8 && code[0x0ab4] == 0x41u8 && code[0x0ab5] == 0x2du8 && code[0x0ab6] == 0xebu8 && code[0x0ab7] == 0xd7u8,
        code[0x0ab8] == 0xc4u8 && code[0x0ab9] == 0x41u8 && code[0x0aba] == 0x7eu8 && code[0x0abb] == 0x6fu8 && code[0x0abc] == 0xb8u8 && code[0x0abd] == 0xc0u8 && code[0x0abe] == 0x03u8 && code[0x0abf] == 0x00u8 && code[0x0ac0] == 0x00u8,
        code[0x0ac1] == 0xc5u8 && code[0x0ac2] == 0x05u8 && code[0x0ac3] == 0xefu8 && code[0x0ac4] == 0xfdu8,
        code[0x0ac5] == 0xc4u8 && code[0x0ac6] == 0xc1u8 && code[0x0ac7] == 0x25u8 && code[0x0ac8] == 0x73u8 && code[0x0ac9] == 0xf7u8 && code[0x0aca] == 0x24u8,
        code[0x0acb] == 0xc4u8 && code[0x0acc] == 0xc1u8 && code[0x0acd] == 0x05u8 && code[0x0ace] == 0x73u8 && code[0x0acf] == 0xd7u8 && code[0x0ad0] == 0x1cu8,
        code[0x0ad1] == 0xc4u8 && code[0x0ad2] == 0x41u8 && code[0x0ad3] == 0x25u8 && code[0x0ad4] == 0xebu8 && code[0x0ad5] == 0xdfu8,
        code[0x0ad6] == 0xc4u8 && code[0x0ad7] == 0x41u8 && code[0x0ad8] == 0x7eu8 && code[0x0ad9] == 0x6fu8 && code[0x0ada] == 0xb8u8 && code[0x0adb] == 0x80u8 && code[0x0adc] == 0x04u8 && code[0x0add] == 0x00u8 && code[0x0ade] == 0x00u8,
        code[0x0adf] == 0xc5u8 && code[0x0ae0] == 0x05u8 && code[0x0ae1] == 0xefu8 && code[0x0ae2] == 0xfeu8,
        code[0x0ae3] == 0xc4u8 && code[0x0ae4] == 0xc1u8 && code[0x0ae5] == 0x1du8 && code[0x0ae6] == 0x73u8 && code[0x0ae7] == 0xf7u8 && code[0x0ae8] == 0x0au8,
        code[0x0ae9] == 0xc4u8 && code[0x0aea] == 0xc1u8 && code[0x0aeb] == 0x05u8 && code[0x0aec] == 0x73u8 && code[0x0aed] == 0xd7u8 && code[0x0aee] == 0x36u8,
        code[0x0aef] == 0xc4u8 && code[0x0af0] == 0x41u8 && code[0x0af1] == 0x1du8 && code[0x0af2] == 0xebu8 && code[0x0af3] == 0xe7u8,
        code[0x0af4] == 0xc4u8 && code[0x0af5] == 0x41u8 && code[0x0af6] == 0x7eu8 && code[0x0af7] == 0x6fu8 && code[0x0af8] == 0xb8u8 && code[0x0af9] == 0x40u8 && code[0x0afa] == 0x05u8 && code[0x0afb] == 0x00u8 && code[0x0afc] == 0x00u8,
        code[0x0afd] == 0xc5u8 && code[0x0afe] == 0x05u8 && code[0x0aff] == 0xefu8 && code[0x0b00] == 0xffu8,
        code[0x0b01] == 0xc4u8 && code[0x0b02] == 0xc1u8 && code[0x0b03] == 0x15u8 && code[0x0b04] == 0x73u8 && code[0x0b05] == 0xf7u8 && code[0x0b06] == 0x0fu8,
        code[0x0b07] == 0xc4u8 && code[0x0b08] == 0xc1u8 && code[0x0b09] == 0x05u8 && code[0x0b0a] == 0x73u8 && code[0x0b0b] == 0xd7u8 && code[0x0b0c] == 0x31u8,
        code[0x0b0d] == 0xc4u8 && code[0x0b0e] == 0x41u8 && code[0x0b0f] == 0x15u8 && code[0x0b10] == 0xebu8 && code[0x0b11] == 0xefu8,
        code[0x0b12] == 0xc4u8 && code[0x0b13] == 0x41u8 && code[0x0b14] == 0x7eu8 && code[0x0b15] == 0x6fu8 && code[0x0b16] == 0xb8u8 && code[0x0b17] == 0x00u8 && code[0x0b18] == 0x06u8 && code[0x0b19] == 0x00u8 && code[0x0b1a] == 0x00u8,
        code[0x0b1b] == 0xc4u8 && code[0x0b1c] == 0x41u8 && code[0x0b1d] == 0x05u8 && code[0x0b1e] == 0xefu8 && code[0x0b1f] == 0xf8u8,
        code[0x0b20] == 0xc4u8 && code[0x0b21] == 0xc1u8 && code[0x0b22] == 0x0du8 && code[0x0b23] == 0x73u8 && code[0x0b24] == 0xf7u8 && code[0x0b25] == 0x38u8,
        code[0x0b26] == 0xc4u8 && code[0x0b27] == 0xc1u8 && code[0x0b28] == 0x05u8 && code[0x0b29] == 0x73u8 && code[0x0b2a] == 0xd7u8 && code[0x0b2b] == 0x08u8,
        code[0x0b2c] == 0xc4u8 && code[0x0b2d] == 0x41u8 && code[0x0b2e] == 0x0du8 && code[0x0b2f] == 0xebu8 && code[0x0b30] == 0xf7u8,
        code[0x0b31] == 0xc4u8 && code[0x0b32] == 0x41u8 && code[0x0b33] == 0x25u8 && code[0x0b34] == 0xdfu8 && code[0x0b35] == 0xfcu8,
        code[0x0b36] == 0xc4u8 && code[0x0b37] == 0x41u8 && code[0x0b38] == 0x2du8 && code[0x0b39] == 0xefu8 && code[0x0b3a] == 0xffu8,
        code[0x0b3b] == 0xc4u8 && code[0x0b3c] == 0x41u8 && code[0x0b3d] == 0x7eu8 && code[0x0b3e] == 0x7fu8 && code[0x0b3f] == 0xb8u8 && code[0x0b40] == 0xe0u8 && code[0x0b41] == 0x01u8 && code[0x0b42] == 0x00u8 && code[0x0b43] == 0x00u8,
        code[0x0b44] == 0xc4u8 && code[0x0b45] == 0x41u8 && code[0x0b46] == 0x1du8 && code[0x0b47] == 0xdfu8 && code[0x0b48] == 0xfdu8,
        code[0x0b49] == 0xc4u8 && code[0x0b4a] == 0x41u8 && code[0x0b4b] == 0x25u8 && code[0x0b4c] == 0xefu8 && code[0x0b4d] == 0xffu8,
        code[0x0b4e] == 0xc4u8 && code[0x0b4f] == 0x41u8 && code[0x0b50] == 0x7eu8 && code[0x0b51] == 0x7fu8 && code[0x0b52] == 0xb8u8 && code[0x0b53] == 0x00u8 && code[0x0b54] == 0x02u8 && code[0x0b55] == 0x00u8 && code[0x0b56] == 0x00u8,
        code[0x0b57] == 0xc4u8 && code[0x0b58] == 0x41u8 && code[0x0b59] == 0x15u8 && code[0x0b5a] == 0xdfu8 && code[0x0b5b] == 0xfeu8,
        code[0x0b5c] == 0xc4u8 && code[0x0b5d] == 0x41u8 && code[0x0b5e] == 0x1du8 && code[0x0b5f] == 0xefu8 && code[0x0b60] == 0xffu8,
        code[0x0b61] == 0xc4u8 && code[0x0b62] == 0x41u8 && code[0x0b63] == 0x7eu8 && code[0x0b64] == 0x7fu8 && code[0x0b65] == 0xb8u8 && code[0x0b66] == 0x20u8 && code[0x0b67] == 0x02u8 && code[0x0b68] == 0x00u8 && code[0x0b69] == 0x00u8,
        code[0x0b6a] == 0xc4u8 && code[0x0b6b] == 0x41u8 && code[0x0b6c] == 0x0du8 && code[0x0b6d] == 0xdfu8 && code[0x0b6e] == 0xfau8,
        code[0x0b6f] == 0xc4u8 && code[0x0b70] == 0x41u8 && code[0x0b71] == 0x15u8 && code[0x0b72] == 0xefu8 && code[0x0b73] == 0xffu8,
        code[0x0b74] == 0xc4u8 && code[0x0b75] == 0x41u8 && code[0x0b76] == 0x7eu8 && code[0x0b77] == 0x7fu8 && code[0x0b78] == 0xb8u8 && code[0x0b79] == 0x40u8 && code[0x0b7a] == 0x02u8 && code[0x0b7b] == 0x00u8 && code[0x0b7c] == 0x00u8,
        code[0x0b7d] == 0xc4u8 && code[0x0b7e] == 0x41u8 && code[0x0b7f] == 0x2du8 && code[0x0b80] == 0xdfu8 && code[0x0b81] == 0xfbu8,
        code[0x0b82] == 0xc4u8 && code[0x0b83] == 0x41u8 && code[0x0b84] == 0x0du8 && code[0x0b85] == 0xefu8 && code[0x0b86] == 0xffu8,
        code[0x0b87] == 0xc4u8 && code[0x0b88] == 0x41u8 && code[0x0b89] == 0x7eu8 && code[0x0b8a] == 0x7fu8 && code[0x0b8b] == 0xb8u8 && code[0x0b8c] == 0x60u8 && code[0x0b8d] == 0x02u8 && code[0x0b8e] == 0x00u8 && code[0x0b8f] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x0a99, 0x0b90) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xa0u8, 0x03u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8,
        0x2du8, 0x73u8, 0xf7u8, 0x1bu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x25u8, 0xc4u8, 0x41u8, 0x2du8, 0xebu8, 0xd7u8, 0xc4u8,
        0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xc0u8, 0x03u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfdu8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8,
        0xf7u8, 0x24u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x1cu8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8,
        0x6fu8, 0xb8u8, 0x80u8, 0x04u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8, 0x0au8,
        0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x36u8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8,
        0x40u8, 0x05u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x0fu8, 0xc4u8, 0xc1u8,
        0x05u8, 0x73u8, 0xd7u8, 0x31u8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x00u8, 0x06u8,
        0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x38u8, 0xc4u8, 0xc1u8, 0x05u8,
        0x73u8, 0xd7u8, 0x08u8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8,
        0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xe0u8, 0x01u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8,
        0xc4u8, 0x41u8, 0x25u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x15u8, 0xdfu8, 0xfeu8, 0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x20u8, 0x02u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0x40u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8,
        0x7eu8, 0x7fu8, 0xb8u8, 0x60u8, 0x02u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ row `y = 3` (`40` instructions, writing `out[15..20]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row3_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0a99u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0b31u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[15 + x],
{
    lemma_keccak_odd_row3_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(928u32) == 928i64) by (bit_vector);
    assert(0xa0u8 == ((928u32) & 0xffu32) as u8 && 0x03u8 == (((928u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((928u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((928u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(960u32) == 960i64) by (bit_vector);
    assert(0xc0u8 == ((960u32) & 0xffu32) as u8 && 0x03u8 == (((960u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((960u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((960u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1152u32) == 1152i64) by (bit_vector);
    assert(0x80u8 == ((1152u32) & 0xffu32) as u8 && 0x04u8 == (((1152u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1152u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1152u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1344u32) == 1344i64) by (bit_vector);
    assert(0x40u8 == ((1344u32) & 0xffu32) as u8 && 0x05u8 == (((1344u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1344u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1344u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1536u32) == 1536i64) by (bit_vector);
    assert(0x00u8 == ((1536u32) & 0xffu32) as u8 && 0x06u8 == (((1536u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1536u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1536u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 928 + l * 8) as u64) == in_state[l][4] by { assert(((r8_ptr as int) + 928 + l * 8) as u64 == ((r8_ptr as int) + 800 + 4 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0a99, s0.rip, false, 15u8, REG_R8, 928i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0aa2, s0.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x0aa7, s0.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 10u8, 15u8, 27u8);
    lemma_decode_vex3_shift_imm(code, 0x0aad, s0.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 37u8);
    lemma_decode_vex3_bin_rr(code, 0x0ab3, s0.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 10u8, 10u8, 15u8);
    let s5 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s0, 0x0a99, r8_ptr, 928i64, 2u8, 5usize, 9u8, 10u8, 27u8, 37u8, [in_state[0][4], in_state[1][4], in_state[2][4], in_state[3][4]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s5, 0, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 960 + l * 8) as u64) == in_state[l][5] by { assert(((r8_ptr as int) + 960 + l * 8) as u64 == ((r8_ptr as int) + 800 + 5 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 5u8), l) == spec_theta_d(in_state[l], 0) by { assert((5 + 0int) as u8 == 5u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0ab8, s5.rip, false, 15u8, REG_R8, 960i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0ac1, s5.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 5u8);
    lemma_decode_vex3_shift_imm(code, 0x0ac5, s5.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 36u8);
    lemma_decode_vex3_shift_imm(code, 0x0acb, s5.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 28u8);
    lemma_decode_vex3_bin_rr(code, 0x0ad1, s5.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s10 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s5, 0x0ab8, r8_ptr, 960i64, 2u8, 4usize, 5u8, 11u8, 36u8, 28u8, [in_state[0][5], in_state[1][5], in_state[2][5], in_state[3][5]], [spec_theta_d(in_state[0], 0), spec_theta_d(in_state[1], 0), spec_theta_d(in_state[2], 0), spec_theta_d(in_state[3], 0)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s10, 5, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s10.mem, ((r8_ptr as int) + 1152 + l * 8) as u64) == in_state[l][11] by { assert(((r8_ptr as int) + 1152 + l * 8) as u64 == ((r8_ptr as int) + 800 + 11 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s10.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0ad6, s10.rip, false, 15u8, REG_R8, 1152i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0adf, s10.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x0ae3, s10.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 10u8);
    lemma_decode_vex3_shift_imm(code, 0x0ae9, s10.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 54u8);
    lemma_decode_vex3_bin_rr(code, 0x0aef, s10.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s15 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 10, s10, 0x0ad6, r8_ptr, 1152i64, 2u8, 4usize, 6u8, 12u8, 10u8, 54u8, [in_state[0][11], in_state[1][11], in_state[2][11], in_state[3][11]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s10, s15, 10, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1344 + l * 8) as u64) == in_state[l][17] by { assert(((r8_ptr as int) + 1344 + l * 8) as u64 == ((r8_ptr as int) + 800 + 17 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s15.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0af4, s15.rip, false, 15u8, REG_R8, 1344i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0afd, s15.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x0b01, s15.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 15u8);
    lemma_decode_vex3_shift_imm(code, 0x0b07, s15.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 49u8);
    lemma_decode_vex3_bin_rr(code, 0x0b0d, s15.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s20 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 15, s15, 0x0af4, r8_ptr, 1344i64, 2u8, 4usize, 7u8, 13u8, 15u8, 49u8, [in_state[0][17], in_state[1][17], in_state[2][17], in_state[3][17]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s15, s20, 15, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s20.mem, ((r8_ptr as int) + 1536 + l * 8) as u64) == in_state[l][23] by { assert(((r8_ptr as int) + 1536 + l * 8) as u64 == ((r8_ptr as int) + 800 + 23 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0b12, s20.rip, false, 15u8, REG_R8, 1536i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0b1b, s20.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x0b20, s20.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 56u8);
    lemma_decode_vex3_shift_imm(code, 0x0b26, s20.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 8u8);
    lemma_decode_vex3_bin_rr(code, 0x0b2c, s20.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s25 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 20, s20, 0x0b12, r8_ptr, 1536i64, 2u8, 5usize, 8u8, 14u8, 56u8, 8u8, [in_state[0][23], in_state[1][23], in_state[2][23], in_state[3][23]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[15 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        if x == 0 { assert(spec_keccak_rho_offset(4) == 27u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[15]); }
        if x == 1 { assert(spec_keccak_rho_offset(5) == 36u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[16]); }
        if x == 2 { assert(spec_keccak_rho_offset(11) == 10u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[17]); }
        if x == 3 { assert(spec_keccak_rho_offset(17) == 15u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[18]); }
        if x == 4 { assert(spec_keccak_rho_offset(23) == 56u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[19]); }
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row3_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 15 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0b31u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[15 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0b90u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 480) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 480 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[15 + x],
{
    lemma_keccak_odd_row3_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(480u32) == 480i64) by (bit_vector);
    assert(0xe0u8 == ((480u32) & 0xffu32) as u8 && 0x01u8 == (((480u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((480u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((480u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(512u32) == 512i64) by (bit_vector);
    assert(0x00u8 == ((512u32) & 0xffu32) as u8 && 0x02u8 == (((512u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((512u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((512u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(544u32) == 544i64) by (bit_vector);
    assert(0x20u8 == ((544u32) & 0xffu32) as u8 && 0x02u8 == (((544u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((544u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((544u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(576u32) == 576i64) by (bit_vector);
    assert(0x40u8 == ((576u32) & 0xffu32) as u8 && 0x02u8 == (((576u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((576u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((576u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(608u32) == 608i64) by (bit_vector);
    assert(0x60u8 == ((608u32) & 0xffu32) as u8 && 0x02u8 == (((608u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((608u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((608u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][15] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][16] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][17] by { assert((10 + 2int) as u8 == 12u8); };
    lemma_decode_vex3_bin_rr(code, 0x0b31, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    lemma_decode_vex3_bin_rr(code, 0x0b36, s0.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0b3b, s0.rip.wrapping_add(10u64), true, 15u8, REG_R8, 480i64, 2u8);
    let s3 = lemma_keccak_chi_store3(code, code_base, exts, idx + 0, s0, 0x0b31, r8_ptr, 480i64, 2u8, 10u8, 11u8, 12u8, [b_pi[0][15], b_pi[1][15], b_pi[2][15], b_pi[3][15]], [b_pi[0][16], b_pi[1][16], b_pi[2][16], b_pi[3][16]], [b_pi[0][17], b_pi[1][17], b_pi[2][17], b_pi[3][17]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s3, 0, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 11u8), l) == b_pi[l][16] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 12u8), l) == b_pi[l][17] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 13u8), l) == b_pi[l][18] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x0b44, s3.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x0b49, s3.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0b4e, s3.rip.wrapping_add(10u64), true, 15u8, REG_R8, 512i64, 2u8);
    let s6 = lemma_keccak_chi_store3(code, code_base, exts, idx + 3, s3, 0x0b44, r8_ptr, 512i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][16], b_pi[1][16], b_pi[2][16], b_pi[3][16]], [b_pi[0][17], b_pi[1][17], b_pi[2][17], b_pi[3][17]], [b_pi[0][18], b_pi[1][18], b_pi[2][18], b_pi[3][18]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s6, 3, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 12u8), l) == b_pi[l][17] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 13u8), l) == b_pi[l][18] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 14u8), l) == b_pi[l][19] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x0b57, s6.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x0b5c, s6.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0b61, s6.rip.wrapping_add(10u64), true, 15u8, REG_R8, 544i64, 2u8);
    let s9 = lemma_keccak_chi_store3(code, code_base, exts, idx + 6, s6, 0x0b57, r8_ptr, 544i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][17], b_pi[1][17], b_pi[2][17], b_pi[3][17]], [b_pi[0][18], b_pi[1][18], b_pi[2][18], b_pi[3][18]], [b_pi[0][19], b_pi[1][19], b_pi[2][19], b_pi[3][19]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s9, 6, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 13u8), l) == b_pi[l][18] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 14u8), l) == b_pi[l][19] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 10u8), l) == b_pi[l][15] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x0b6a, s9.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x0b6f, s9.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0b74, s9.rip.wrapping_add(10u64), true, 15u8, REG_R8, 576i64, 2u8);
    let s12 = lemma_keccak_chi_store3(code, code_base, exts, idx + 9, s9, 0x0b6a, r8_ptr, 576i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][18], b_pi[1][18], b_pi[2][18], b_pi[3][18]], [b_pi[0][19], b_pi[1][19], b_pi[2][19], b_pi[3][19]], [b_pi[0][15], b_pi[1][15], b_pi[2][15], b_pi[3][15]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s12, 9, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 14u8), l) == b_pi[l][19] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == b_pi[l][15] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == b_pi[l][16] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x0b7d, s12.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x0b82, s12.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0b87, s12.rip.wrapping_add(10u64), true, 15u8, REG_R8, 608i64, 2u8);
    let s15 = lemma_keccak_chi_store3(code, code_base, exts, idx + 12, s12, 0x0b7d, r8_ptr, 608i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][19], b_pi[1][19], b_pi[2][19], b_pi[3][19]], [b_pi[0][15], b_pi[1][15], b_pi[2][15], b_pi[3][15]], [b_pi[0][16], b_pi[1][16], b_pi[2][16], b_pi[3][16]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s15, 12, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 480 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[15 + x] by {
        reveal(spec_keccak_chi);
        if x == 0 { assert(480 + 0 * 32 == 480); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 480 + l * 8) as u64) == spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 480 + l * 8) as u64)); }
        else if x == 1 { assert(480 + 1 * 32 == 512); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 512 + l * 8) as u64) == spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 512 + l * 8) as u64)); }
        else if x == 2 { assert(480 + 2 * 32 == 544); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 544 + l * 8) as u64) == spec_read_u64_mem(s9.mem, ((r8_ptr as int) + 544 + l * 8) as u64)); }
        else if x == 3 { assert(480 + 3 * 32 == 576); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 576 + l * 8) as u64) == spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 576 + l * 8) as u64)); }
        else { assert(480 + 4 * 32 == 608); }
    };
    s15
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_row3(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0a99u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0b90u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 480) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 480 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[15 + x],
{
    let s25 = lemma_keccak_odd_row3_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s40 = lemma_keccak_odd_row3_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s40, 25, 15);
    s40
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row4_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x0b90] == 0xc4u8 && code[0x0b91] == 0x41u8 && code[0x0b92] == 0x7eu8 && code[0x0b93] == 0x6fu8 && code[0x0b94] == 0xb8u8 && code[0x0b95] == 0x60u8 && code[0x0b96] == 0x03u8 && code[0x0b97] == 0x00u8 && code[0x0b98] == 0x00u8,
        code[0x0b99] == 0xc5u8 && code[0x0b9a] == 0x05u8 && code[0x0b9b] == 0xefu8 && code[0x0b9c] == 0xffu8,
        code[0x0b9d] == 0xc4u8 && code[0x0b9e] == 0xc1u8 && code[0x0b9f] == 0x2du8 && code[0x0ba0] == 0x73u8 && code[0x0ba1] == 0xf7u8 && code[0x0ba2] == 0x3eu8,
        code[0x0ba3] == 0xc4u8 && code[0x0ba4] == 0xc1u8 && code[0x0ba5] == 0x05u8 && code[0x0ba6] == 0x73u8 && code[0x0ba7] == 0xd7u8 && code[0x0ba8] == 0x02u8,
        code[0x0ba9] == 0xc4u8 && code[0x0baa] == 0x41u8 && code[0x0bab] == 0x2du8 && code[0x0bac] == 0xebu8 && code[0x0bad] == 0xd7u8,
        code[0x0bae] == 0xc4u8 && code[0x0baf] == 0x41u8 && code[0x0bb0] == 0x7eu8 && code[0x0bb1] == 0x6fu8 && code[0x0bb2] == 0xb8u8 && code[0x0bb3] == 0x20u8 && code[0x0bb4] == 0x04u8 && code[0x0bb5] == 0x00u8 && code[0x0bb6] == 0x00u8,
        code[0x0bb7] == 0xc4u8 && code[0x0bb8] == 0x41u8 && code[0x0bb9] == 0x05u8 && code[0x0bba] == 0xefu8 && code[0x0bbb] == 0xf8u8,
        code[0x0bbc] == 0xc4u8 && code[0x0bbd] == 0xc1u8 && code[0x0bbe] == 0x25u8 && code[0x0bbf] == 0x73u8 && code[0x0bc0] == 0xf7u8 && code[0x0bc1] == 0x37u8,
        code[0x0bc2] == 0xc4u8 && code[0x0bc3] == 0xc1u8 && code[0x0bc4] == 0x05u8 && code[0x0bc5] == 0x73u8 && code[0x0bc6] == 0xd7u8 && code[0x0bc7] == 0x09u8,
        code[0x0bc8] == 0xc4u8 && code[0x0bc9] == 0x41u8 && code[0x0bca] == 0x25u8 && code[0x0bcb] == 0xebu8 && code[0x0bcc] == 0xdfu8,
        code[0x0bcd] == 0xc4u8 && code[0x0bce] == 0x41u8 && code[0x0bcf] == 0x7eu8 && code[0x0bd0] == 0x6fu8 && code[0x0bd1] == 0xb8u8 && code[0x0bd2] == 0xe0u8 && code[0x0bd3] == 0x04u8 && code[0x0bd4] == 0x00u8 && code[0x0bd5] == 0x00u8,
        code[0x0bd6] == 0xc4u8 && code[0x0bd7] == 0x41u8 && code[0x0bd8] == 0x05u8 && code[0x0bd9] == 0xefu8 && code[0x0bda] == 0xf9u8,
        code[0x0bdb] == 0xc4u8 && code[0x0bdc] == 0xc1u8 && code[0x0bdd] == 0x1du8 && code[0x0bde] == 0x73u8 && code[0x0bdf] == 0xf7u8 && code[0x0be0] == 0x27u8,
        code[0x0be1] == 0xc4u8 && code[0x0be2] == 0xc1u8 && code[0x0be3] == 0x05u8 && code[0x0be4] == 0x73u8 && code[0x0be5] == 0xd7u8 && code[0x0be6] == 0x19u8,
        code[0x0be7] == 0xc4u8 && code[0x0be8] == 0x41u8 && code[0x0be9] == 0x1du8 && code[0x0bea] == 0xebu8 && code[0x0beb] == 0xe7u8,
        code[0x0bec] == 0xc4u8 && code[0x0bed] == 0x41u8 && code[0x0bee] == 0x7eu8 && code[0x0bef] == 0x6fu8 && code[0x0bf0] == 0xb8u8 && code[0x0bf1] == 0x00u8 && code[0x0bf2] == 0x05u8 && code[0x0bf3] == 0x00u8 && code[0x0bf4] == 0x00u8,
        code[0x0bf5] == 0xc5u8 && code[0x0bf6] == 0x05u8 && code[0x0bf7] == 0xefu8 && code[0x0bf8] == 0xfdu8,
        code[0x0bf9] == 0xc4u8 && code[0x0bfa] == 0xc1u8 && code[0x0bfb] == 0x15u8 && code[0x0bfc] == 0x73u8 && code[0x0bfd] == 0xf7u8 && code[0x0bfe] == 0x29u8,
        code[0x0bff] == 0xc4u8 && code[0x0c00] == 0xc1u8 && code[0x0c01] == 0x05u8 && code[0x0c02] == 0x73u8 && code[0x0c03] == 0xd7u8 && code[0x0c04] == 0x17u8,
        code[0x0c05] == 0xc4u8 && code[0x0c06] == 0x41u8 && code[0x0c07] == 0x15u8 && code[0x0c08] == 0xebu8 && code[0x0c09] == 0xefu8,
        code[0x0c0a] == 0xc4u8 && code[0x0c0b] == 0x41u8 && code[0x0c0c] == 0x7eu8 && code[0x0c0d] == 0x6fu8 && code[0x0c0e] == 0xb8u8 && code[0x0c0f] == 0xc0u8 && code[0x0c10] == 0x05u8 && code[0x0c11] == 0x00u8 && code[0x0c12] == 0x00u8,
        code[0x0c13] == 0xc5u8 && code[0x0c14] == 0x05u8 && code[0x0c15] == 0xefu8 && code[0x0c16] == 0xfeu8,
        code[0x0c17] == 0xc4u8 && code[0x0c18] == 0xc1u8 && code[0x0c19] == 0x0du8 && code[0x0c1a] == 0x73u8 && code[0x0c1b] == 0xf7u8 && code[0x0c1c] == 0x02u8,
        code[0x0c1d] == 0xc4u8 && code[0x0c1e] == 0xc1u8 && code[0x0c1f] == 0x05u8 && code[0x0c20] == 0x73u8 && code[0x0c21] == 0xd7u8 && code[0x0c22] == 0x3eu8,
        code[0x0c23] == 0xc4u8 && code[0x0c24] == 0x41u8 && code[0x0c25] == 0x0du8 && code[0x0c26] == 0xebu8 && code[0x0c27] == 0xf7u8,
        code[0x0c28] == 0xc4u8 && code[0x0c29] == 0x41u8 && code[0x0c2a] == 0x25u8 && code[0x0c2b] == 0xdfu8 && code[0x0c2c] == 0xfcu8,
        code[0x0c2d] == 0xc4u8 && code[0x0c2e] == 0x41u8 && code[0x0c2f] == 0x2du8 && code[0x0c30] == 0xefu8 && code[0x0c31] == 0xffu8,
        code[0x0c32] == 0xc4u8 && code[0x0c33] == 0x41u8 && code[0x0c34] == 0x7eu8 && code[0x0c35] == 0x7fu8 && code[0x0c36] == 0xb8u8 && code[0x0c37] == 0x80u8 && code[0x0c38] == 0x02u8 && code[0x0c39] == 0x00u8 && code[0x0c3a] == 0x00u8,
        code[0x0c3b] == 0xc4u8 && code[0x0c3c] == 0x41u8 && code[0x0c3d] == 0x1du8 && code[0x0c3e] == 0xdfu8 && code[0x0c3f] == 0xfdu8,
        code[0x0c40] == 0xc4u8 && code[0x0c41] == 0x41u8 && code[0x0c42] == 0x25u8 && code[0x0c43] == 0xefu8 && code[0x0c44] == 0xffu8,
        code[0x0c45] == 0xc4u8 && code[0x0c46] == 0x41u8 && code[0x0c47] == 0x7eu8 && code[0x0c48] == 0x7fu8 && code[0x0c49] == 0xb8u8 && code[0x0c4a] == 0xa0u8 && code[0x0c4b] == 0x02u8 && code[0x0c4c] == 0x00u8 && code[0x0c4d] == 0x00u8,
        code[0x0c4e] == 0xc4u8 && code[0x0c4f] == 0x41u8 && code[0x0c50] == 0x15u8 && code[0x0c51] == 0xdfu8 && code[0x0c52] == 0xfeu8,
        code[0x0c53] == 0xc4u8 && code[0x0c54] == 0x41u8 && code[0x0c55] == 0x1du8 && code[0x0c56] == 0xefu8 && code[0x0c57] == 0xffu8,
        code[0x0c58] == 0xc4u8 && code[0x0c59] == 0x41u8 && code[0x0c5a] == 0x7eu8 && code[0x0c5b] == 0x7fu8 && code[0x0c5c] == 0xb8u8 && code[0x0c5d] == 0xc0u8 && code[0x0c5e] == 0x02u8 && code[0x0c5f] == 0x00u8 && code[0x0c60] == 0x00u8,
        code[0x0c61] == 0xc4u8 && code[0x0c62] == 0x41u8 && code[0x0c63] == 0x0du8 && code[0x0c64] == 0xdfu8 && code[0x0c65] == 0xfau8,
        code[0x0c66] == 0xc4u8 && code[0x0c67] == 0x41u8 && code[0x0c68] == 0x15u8 && code[0x0c69] == 0xefu8 && code[0x0c6a] == 0xffu8,
        code[0x0c6b] == 0xc4u8 && code[0x0c6c] == 0x41u8 && code[0x0c6d] == 0x7eu8 && code[0x0c6e] == 0x7fu8 && code[0x0c6f] == 0xb8u8 && code[0x0c70] == 0xe0u8 && code[0x0c71] == 0x02u8 && code[0x0c72] == 0x00u8 && code[0x0c73] == 0x00u8,
        code[0x0c74] == 0xc4u8 && code[0x0c75] == 0x41u8 && code[0x0c76] == 0x2du8 && code[0x0c77] == 0xdfu8 && code[0x0c78] == 0xfbu8,
        code[0x0c79] == 0xc4u8 && code[0x0c7a] == 0x41u8 && code[0x0c7b] == 0x0du8 && code[0x0c7c] == 0xefu8 && code[0x0c7d] == 0xffu8,
        code[0x0c7e] == 0xc4u8 && code[0x0c7f] == 0x41u8 && code[0x0c80] == 0x7eu8 && code[0x0c81] == 0x7fu8 && code[0x0c82] == 0xb8u8 && code[0x0c83] == 0x00u8 && code[0x0c84] == 0x03u8 && code[0x0c85] == 0x00u8 && code[0x0c86] == 0x00u8,
{
    assert(code.len() == 3417 && code.subrange(0x0b90, 0x0c87) =~= seq![
        0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0x60u8, 0x03u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xffu8, 0xc4u8, 0xc1u8, 0x2du8,
        0x73u8, 0xf7u8, 0x3eu8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x02u8, 0xc4u8, 0x41u8, 0x2du8, 0xebu8, 0xd7u8, 0xc4u8, 0x41u8,
        0x7eu8, 0x6fu8, 0xb8u8, 0x20u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf8u8, 0xc4u8, 0xc1u8, 0x25u8, 0x73u8,
        0xf7u8, 0x37u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x09u8, 0xc4u8, 0x41u8, 0x25u8, 0xebu8, 0xdfu8, 0xc4u8, 0x41u8, 0x7eu8,
        0x6fu8, 0xb8u8, 0xe0u8, 0x04u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x05u8, 0xefu8, 0xf9u8, 0xc4u8, 0xc1u8, 0x1du8, 0x73u8, 0xf7u8,
        0x27u8, 0xc4u8, 0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x19u8, 0xc4u8, 0x41u8, 0x1du8, 0xebu8, 0xe7u8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8,
        0xb8u8, 0x00u8, 0x05u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfdu8, 0xc4u8, 0xc1u8, 0x15u8, 0x73u8, 0xf7u8, 0x29u8, 0xc4u8,
        0xc1u8, 0x05u8, 0x73u8, 0xd7u8, 0x17u8, 0xc4u8, 0x41u8, 0x15u8, 0xebu8, 0xefu8, 0xc4u8, 0x41u8, 0x7eu8, 0x6fu8, 0xb8u8, 0xc0u8,
        0x05u8, 0x00u8, 0x00u8, 0xc5u8, 0x05u8, 0xefu8, 0xfeu8, 0xc4u8, 0xc1u8, 0x0du8, 0x73u8, 0xf7u8, 0x02u8, 0xc4u8, 0xc1u8, 0x05u8,
        0x73u8, 0xd7u8, 0x3eu8, 0xc4u8, 0x41u8, 0x0du8, 0xebu8, 0xf7u8, 0xc4u8, 0x41u8, 0x25u8, 0xdfu8, 0xfcu8, 0xc4u8, 0x41u8, 0x2du8,
        0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0x80u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x1du8, 0xdfu8, 0xfdu8,
        0xc4u8, 0x41u8, 0x25u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xa0u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8,
        0x15u8, 0xdfu8, 0xfeu8, 0xc4u8, 0x41u8, 0x1du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8, 0xc0u8, 0x02u8, 0x00u8,
        0x00u8, 0xc4u8, 0x41u8, 0x0du8, 0xdfu8, 0xfau8, 0xc4u8, 0x41u8, 0x15u8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8, 0x7eu8, 0x7fu8, 0xb8u8,
        0xe0u8, 0x02u8, 0x00u8, 0x00u8, 0xc4u8, 0x41u8, 0x2du8, 0xdfu8, 0xfbu8, 0xc4u8, 0x41u8, 0x0du8, 0xefu8, 0xffu8, 0xc4u8, 0x41u8,
        0x7eu8, 0x7fu8, 0xb8u8, 0x00u8, 0x03u8, 0x00u8, 0x00u8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// Keccak ρ+π+χ row `y = 4` (`40` instructions, writing `out[20..25]`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_odd_row4_p1(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 25 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0b90u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 25) == Some(s_out),
        s_out.regs == s0.regs, s_out.mem == s0.mem, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0c28u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[20 + x],
{
    lemma_keccak_odd_row4_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(864u32) == 864i64) by (bit_vector);
    assert(0x60u8 == ((864u32) & 0xffu32) as u8 && 0x03u8 == (((864u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((864u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((864u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1056u32) == 1056i64) by (bit_vector);
    assert(0x20u8 == ((1056u32) & 0xffu32) as u8 && 0x04u8 == (((1056u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1056u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1056u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1248u32) == 1248i64) by (bit_vector);
    assert(0xe0u8 == ((1248u32) & 0xffu32) as u8 && 0x04u8 == (((1248u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1248u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1248u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1280u32) == 1280i64) by (bit_vector);
    assert(0x00u8 == ((1280u32) & 0xffu32) as u8 && 0x05u8 == (((1280u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1280u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1280u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(1472u32) == 1472i64) by (bit_vector);
    assert(0xc0u8 == ((1472u32) & 0xffu32) as u8 && 0x05u8 == (((1472u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((1472u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((1472u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 864 + l * 8) as u64) == in_state[l][2] by { assert(((r8_ptr as int) + 864 + l * 8) as u64 == ((r8_ptr as int) + 800 + 2 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 7u8), l) == spec_theta_d(in_state[l], 2) by { assert((5 + 2int) as u8 == 7u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0b90, s0.rip, false, 15u8, REG_R8, 864i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0b99, s0.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 7u8);
    lemma_decode_vex3_shift_imm(code, 0x0b9d, s0.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 10u8, 15u8, 62u8);
    lemma_decode_vex3_shift_imm(code, 0x0ba3, s0.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0ba9, s0.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 10u8, 10u8, 15u8);
    let s5 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 0, s0, 0x0b90, r8_ptr, 864i64, 2u8, 4usize, 7u8, 10u8, 62u8, 2u8, [in_state[0][2], in_state[1][2], in_state[2][2], in_state[3][2]], [spec_theta_d(in_state[0], 2), spec_theta_d(in_state[1], 2), spec_theta_d(in_state[2], 2), spec_theta_d(in_state[3], 2)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s5, 0, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 1056 + l * 8) as u64) == in_state[l][8] by { assert(((r8_ptr as int) + 1056 + l * 8) as u64 == ((r8_ptr as int) + 800 + 8 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s5.ymm, 8u8), l) == spec_theta_d(in_state[l], 3) by { assert((5 + 3int) as u8 == 8u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0bae, s5.rip, false, 15u8, REG_R8, 1056i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0bb7, s5.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 8u8);
    lemma_decode_vex3_shift_imm(code, 0x0bbc, s5.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 11u8, 15u8, 55u8);
    lemma_decode_vex3_shift_imm(code, 0x0bc2, s5.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 9u8);
    lemma_decode_vex3_bin_rr(code, 0x0bc8, s5.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 11u8, 11u8, 15u8);
    let s10 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 5, s5, 0x0bae, r8_ptr, 1056i64, 2u8, 5usize, 8u8, 11u8, 55u8, 9u8, [in_state[0][8], in_state[1][8], in_state[2][8], in_state[3][8]], [spec_theta_d(in_state[0], 3), spec_theta_d(in_state[1], 3), spec_theta_d(in_state[2], 3), spec_theta_d(in_state[3], 3)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s10, 5, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s10.mem, ((r8_ptr as int) + 1248 + l * 8) as u64) == in_state[l][14] by { assert(((r8_ptr as int) + 1248 + l * 8) as u64 == ((r8_ptr as int) + 800 + 14 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s10.ymm, 9u8), l) == spec_theta_d(in_state[l], 4) by { assert((5 + 4int) as u8 == 9u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0bcd, s10.rip, false, 15u8, REG_R8, 1248i64, 2u8);
    lemma_decode_vex3_bin_rr(code, 0x0bd6, s10.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 9u8);
    lemma_decode_vex3_shift_imm(code, 0x0bdb, s10.rip.wrapping_add(14u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 12u8, 15u8, 39u8);
    lemma_decode_vex3_shift_imm(code, 0x0be1, s10.rip.wrapping_add(20u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 25u8);
    lemma_decode_vex3_bin_rr(code, 0x0be7, s10.rip.wrapping_add(26u64), true, 0xebu8, SimdAluOp::Vpor, 12u8, 12u8, 15u8);
    let s15 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 10, s10, 0x0bcd, r8_ptr, 1248i64, 2u8, 5usize, 9u8, 12u8, 39u8, 25u8, [in_state[0][14], in_state[1][14], in_state[2][14], in_state[3][14]], [spec_theta_d(in_state[0], 4), spec_theta_d(in_state[1], 4), spec_theta_d(in_state[2], 4), spec_theta_d(in_state[3], 4)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s10, s15, 10, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 1280 + l * 8) as u64) == in_state[l][15] by { assert(((r8_ptr as int) + 1280 + l * 8) as u64 == ((r8_ptr as int) + 800 + 15 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s15.ymm, 5u8), l) == spec_theta_d(in_state[l], 0) by { assert((5 + 0int) as u8 == 5u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0bec, s15.rip, false, 15u8, REG_R8, 1280i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0bf5, s15.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 5u8);
    lemma_decode_vex3_shift_imm(code, 0x0bf9, s15.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 13u8, 15u8, 41u8);
    lemma_decode_vex3_shift_imm(code, 0x0bff, s15.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 23u8);
    lemma_decode_vex3_bin_rr(code, 0x0c05, s15.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 13u8, 13u8, 15u8);
    let s20 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 15, s15, 0x0bec, r8_ptr, 1280i64, 2u8, 4usize, 5u8, 13u8, 41u8, 23u8, [in_state[0][15], in_state[1][15], in_state[2][15], in_state[3][15]], [spec_theta_d(in_state[0], 0), spec_theta_d(in_state[1], 0), spec_theta_d(in_state[2], 0), spec_theta_d(in_state[3], 0)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s15, s20, 15, 5);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_read_u64_mem(s20.mem, ((r8_ptr as int) + 1472 + l * 8) as u64) == in_state[l][21] by { assert(((r8_ptr as int) + 1472 + l * 8) as u64 == ((r8_ptr as int) + 800 + 21 * 32 + l * 8) as u64); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s20.ymm, 6u8), l) == spec_theta_d(in_state[l], 1) by { assert((5 + 1int) as u8 == 6u8); };
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0c0a, s20.rip, false, 15u8, REG_R8, 1472i64, 2u8);
    lemma_decode_vex2_bin_rr(code, 0x0c13, s20.rip.wrapping_add(9u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 15u8, 6u8);
    lemma_decode_vex3_shift_imm(code, 0x0c17, s20.rip.wrapping_add(13u64), 0x73u8, 6u8, SimdShiftImmOp::Vpsllq, 14u8, 15u8, 2u8);
    lemma_decode_vex3_shift_imm(code, 0x0c1d, s20.rip.wrapping_add(19u64), 0x73u8, 2u8, SimdShiftImmOp::Vpsrlq, 15u8, 15u8, 62u8);
    lemma_decode_vex3_bin_rr(code, 0x0c23, s20.rip.wrapping_add(25u64), true, 0xebu8, SimdAluOp::Vpor, 14u8, 14u8, 15u8);
    let s25 = lemma_keccak_rho_pi5(code, code_base, exts, idx + 20, s20, 0x0c0a, r8_ptr, 1472i64, 2u8, 4usize, 6u8, 14u8, 2u8, 62u8, [in_state[0][21], in_state[1][21], in_state[2][21], in_state[3][21]], [spec_theta_d(in_state[0], 1), spec_theta_d(in_state[1], 1), spec_theta_d(in_state[2], 1), spec_theta_d(in_state[3], 1)]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s20, s25, 20, 5);
    assert forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[20 + x] by {
        reveal(spec_keccak_theta); reveal(spec_keccak_rho); reveal(spec_keccak_pi);
        if x == 0 { assert(spec_keccak_rho_offset(2) == 62u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 10u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[20]); }
        if x == 1 { assert(spec_keccak_rho_offset(8) == 55u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 11u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[21]); }
        if x == 2 { assert(spec_keccak_rho_offset(14) == 39u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 12u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[22]); }
        if x == 3 { assert(spec_keccak_rho_offset(15) == 41u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 13u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[23]); }
        if x == 4 { assert(spec_keccak_rho_offset(21) == 2u64); assert(spec_ymm_u64(spec_read_ymm_concrete(s25.ymm, 14u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[24]); }
    }
    s25
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_keccak_odd_row4_p2(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 15 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0c28u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (10 + x) as u8), l) == spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l])))[20 + x],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 15) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0c87u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 640) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 640 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[20 + x],
{
    lemma_keccak_odd_row4_code(code);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | 0u8 | 1u8)) as u8) by (bit_vector);
    assert(0x05u8 == (((if true { 0u8 } else { 0x80u8 }) | ((15u8 ^ 0x0fu8) << 3u8) | (if true { 4u8 } else { 0u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0xc1u8 == (0x80u8 | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8) as u8) by (bit_vector);
    assert(0x2du8 == (((10u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x05u8 == (((15u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x41u8 == (((if true { 0u8 } else { 0x80u8 }) | 0x40u8 | (if true { 0u8 } else { 0x20u8 }) | 1u8)) as u8) by (bit_vector);
    assert(0x25u8 == (((11u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x1du8 == (((12u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x15u8 == (((13u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(0x0du8 == (((14u8 ^ 0x0fu8) << 3u8) | 4u8 | 1u8) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(640u32) == 640i64) by (bit_vector);
    assert(0x80u8 == ((640u32) & 0xffu32) as u8 && 0x02u8 == (((640u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((640u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((640u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(672u32) == 672i64) by (bit_vector);
    assert(0xa0u8 == ((672u32) & 0xffu32) as u8 && 0x02u8 == (((672u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((672u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((672u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(704u32) == 704i64) by (bit_vector);
    assert(0xc0u8 == ((704u32) & 0xffu32) as u8 && 0x02u8 == (((704u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((704u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((704u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(736u32) == 736i64) by (bit_vector);
    assert(0xe0u8 == ((736u32) & 0xffu32) as u8 && 0x02u8 == (((736u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((736u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((736u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_i64(768u32) == 768i64) by (bit_vector);
    assert(0x00u8 == ((768u32) & 0xffu32) as u8 && 0x03u8 == (((768u32) >> 8u32) & 0xffu32) as u8 && 0x00u8 == (((768u32) >> 16u32) & 0xffu32) as u8 && 0x00u8 == (((768u32) >> 24u32) & 0xffu32) as u8) by (bit_vector);
    let ghost b_pi = [spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[0]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[1]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[2]))), spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[3])))];
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 10u8), l) == b_pi[l][20] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 11u8), l) == b_pi[l][21] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, 12u8), l) == b_pi[l][22] by { assert((10 + 2int) as u8 == 12u8); };
    lemma_decode_vex3_bin_rr(code, 0x0c28, s0.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 11u8, 12u8);
    lemma_decode_vex3_bin_rr(code, 0x0c2d, s0.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 10u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0c32, s0.rip.wrapping_add(10u64), true, 15u8, REG_R8, 640i64, 2u8);
    let s3 = lemma_keccak_chi_store3(code, code_base, exts, idx + 0, s0, 0x0c28, r8_ptr, 640i64, 2u8, 10u8, 11u8, 12u8, [b_pi[0][20], b_pi[1][20], b_pi[2][20], b_pi[3][20]], [b_pi[0][21], b_pi[1][21], b_pi[2][21], b_pi[3][21]], [b_pi[0][22], b_pi[1][22], b_pi[2][22], b_pi[3][22]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s0, s3, 0, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 11u8), l) == b_pi[l][21] by { assert((10 + 1int) as u8 == 11u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 12u8), l) == b_pi[l][22] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s3.ymm, 13u8), l) == b_pi[l][23] by { assert((10 + 3int) as u8 == 13u8); };
    lemma_decode_vex3_bin_rr(code, 0x0c3b, s3.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 12u8, 13u8);
    lemma_decode_vex3_bin_rr(code, 0x0c40, s3.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 11u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0c45, s3.rip.wrapping_add(10u64), true, 15u8, REG_R8, 672i64, 2u8);
    let s6 = lemma_keccak_chi_store3(code, code_base, exts, idx + 3, s3, 0x0c3b, r8_ptr, 672i64, 2u8, 11u8, 12u8, 13u8, [b_pi[0][21], b_pi[1][21], b_pi[2][21], b_pi[3][21]], [b_pi[0][22], b_pi[1][22], b_pi[2][22], b_pi[3][22]], [b_pi[0][23], b_pi[1][23], b_pi[2][23], b_pi[3][23]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s6, 3, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 12u8), l) == b_pi[l][22] by { assert((10 + 2int) as u8 == 12u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 13u8), l) == b_pi[l][23] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s6.ymm, 14u8), l) == b_pi[l][24] by { assert((10 + 4int) as u8 == 14u8); };
    lemma_decode_vex3_bin_rr(code, 0x0c4e, s6.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 13u8, 14u8);
    lemma_decode_vex3_bin_rr(code, 0x0c53, s6.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 12u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0c58, s6.rip.wrapping_add(10u64), true, 15u8, REG_R8, 704i64, 2u8);
    let s9 = lemma_keccak_chi_store3(code, code_base, exts, idx + 6, s6, 0x0c4e, r8_ptr, 704i64, 2u8, 12u8, 13u8, 14u8, [b_pi[0][22], b_pi[1][22], b_pi[2][22], b_pi[3][22]], [b_pi[0][23], b_pi[1][23], b_pi[2][23], b_pi[3][23]], [b_pi[0][24], b_pi[1][24], b_pi[2][24], b_pi[3][24]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s9, 6, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 13u8), l) == b_pi[l][23] by { assert((10 + 3int) as u8 == 13u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 14u8), l) == b_pi[l][24] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s9.ymm, 10u8), l) == b_pi[l][20] by { assert((10 + 0int) as u8 == 10u8); };
    lemma_decode_vex3_bin_rr(code, 0x0c61, s9.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 14u8, 10u8);
    lemma_decode_vex3_bin_rr(code, 0x0c66, s9.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 13u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0c6b, s9.rip.wrapping_add(10u64), true, 15u8, REG_R8, 736i64, 2u8);
    let s12 = lemma_keccak_chi_store3(code, code_base, exts, idx + 9, s9, 0x0c61, r8_ptr, 736i64, 2u8, 13u8, 14u8, 10u8, [b_pi[0][23], b_pi[1][23], b_pi[2][23], b_pi[3][23]], [b_pi[0][24], b_pi[1][24], b_pi[2][24], b_pi[3][24]], [b_pi[0][20], b_pi[1][20], b_pi[2][20], b_pi[3][20]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s9, s12, 9, 3);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 14u8), l) == b_pi[l][24] by { assert((10 + 4int) as u8 == 14u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 10u8), l) == b_pi[l][20] by { assert((10 + 0int) as u8 == 10u8); };
    assert forall|l: int| 0 <= l < 4 implies #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s12.ymm, 11u8), l) == b_pi[l][21] by { assert((10 + 1int) as u8 == 11u8); };
    lemma_decode_vex3_bin_rr(code, 0x0c74, s12.rip, true, 0xdfu8, SimdAluOp::Vpandn, 15u8, 10u8, 11u8);
    lemma_decode_vex3_bin_rr(code, 0x0c79, s12.rip.wrapping_add(5u64), true, 0xefu8, SimdAluOp::Vpxor, 15u8, 14u8, 15u8);
    lemma_decode_vex3_vmovdqu_base_disp(code, 0x0c7e, s12.rip.wrapping_add(10u64), true, 15u8, REG_R8, 768i64, 2u8);
    let s15 = lemma_keccak_chi_store3(code, code_base, exts, idx + 12, s12, 0x0c74, r8_ptr, 768i64, 2u8, 14u8, 10u8, 11u8, [b_pi[0][24], b_pi[1][24], b_pi[2][24], b_pi[3][24]], [b_pi[0][20], b_pi[1][20], b_pi[2][20], b_pi[3][20]], [b_pi[0][21], b_pi[1][21], b_pi[2][21], b_pi[3][21]]);
    lemma_exec_seq(code, code_base, exts, idx, s0, s12, s15, 12, 3);
    assert forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 implies #[trigger] spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 640 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[20 + x] by {
        reveal(spec_keccak_chi);
        if x == 0 { assert(640 + 0 * 32 == 640); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 640 + l * 8) as u64) == spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 640 + l * 8) as u64)); }
        else if x == 1 { assert(640 + 1 * 32 == 672); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 672 + l * 8) as u64) == spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 672 + l * 8) as u64)); }
        else if x == 2 { assert(640 + 2 * 32 == 704); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 704 + l * 8) as u64) == spec_read_u64_mem(s9.mem, ((r8_ptr as int) + 704 + l * 8) as u64)); }
        else if x == 3 { assert(640 + 3 * 32 == 736); assert(spec_read_u64_mem(s15.mem, ((r8_ptr as int) + 736 + l * 8) as u64) == spec_read_u64_mem(s12.mem, ((r8_ptr as int) + 736 + l * 8) as u64)); }
        else { assert(640 + 4 * 32 == 768); }
    };
    s15
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_odd_row4(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 40 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0b90u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s0.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 40) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0c87u64),
        forall|x: int, l: int| 0 <= x < 5 && 0 <= l < 4 ==> #[trigger] spec_ymm_u64(spec_read_ymm_concrete(s_out.ymm, (5 + x) as u8), l) == spec_theta_d(in_state[l], x),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 640) as u64, 160),
        forall|l: int, x: int| 0 <= l < 4 && 0 <= x < 5 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 640 + x * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[20 + x],
{
    let s25 = lemma_keccak_odd_row4_p1(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s40 = lemma_keccak_odd_row4_p2(code, code_base, exts, idx + 25, s25, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s25, s40, 25, 15);
    s40
}

// ============================================================================
// Outer Loops & Top-Level Theorem for `uws_keccak_f1600_x4_avx2`
// ============================================================================

/// Read one 25-word Keccak state (`200` bytes) starting at `base`.
pub open spec fn spec_read_keccak_state_25(mem: Map<u64, u8>, base: u64) -> Seq<u64> {
    Seq::new(25, |w: int| spec_read_u64_mem(mem, ((base as int) + w * 8) as u64))
}

/// Evaluate `[r8 + idx*8 + disp]` for `vmovq` load/store.
#[verifier::spinoff_prover]
proof fn lemma_eval_addr_sib8_disp(s: SpecConcreteState, base: u8, index: u8, disp: i64, ft: u64)
    requires
        s.regs.len() == 128,
        base < 16u8,
        index < 16u8,
        0 <= disp && disp <= 600,
        spec_reg64(s, index) < 25,
        (spec_reg64(s, base) as nat) + 800 <= (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(base), index: Some((index, 8u8)), disp, rip_rel: false }, ft)
            == Some(((spec_reg64(s, base) as int) + (spec_reg64(s, index) as int) * 8 + (disp as int)) as u64),
{
    let bv = spec_reg64(s, base);
    let iv = spec_reg64(s, index);
    assert(bv.wrapping_add(iv.wrapping_mul(8u64)).wrapping_add(disp as u64)
        == ((bv as int) + (iv as int) * 8 + (disp as int)) as u64);
}

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_rsi_disp(s: SpecConcreteState, disp: i64, ft: u64)
    requires s.regs.len() == 128, 0 <= disp && disp <= 24,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(REG_RSI), index: None, disp, rip_rel: false }, ft)
            == Some(((spec_reg64(s, REG_RSI) as int) + (disp as int)) as u64),
{
    let bv = spec_reg64(s, REG_RSI);
    assert(bv.wrapping_add(disp as u64) == ((bv as int) + (disp as int)) as u64) by (bit_vector)
        requires 0 <= disp && disp <= 24;
}

#[verifier::spinoff_prover]
proof fn lemma_eval_addr_r8_rbx1(s: SpecConcreteState, ft: u64)
    requires
        s.regs.len() == 128,
        spec_reg64(s, REG_RBX) < 1600,
        (spec_reg64(s, REG_R8) as nat) + 1600 <= (u64::MAX as nat) + 1,
    ensures
        spec_eval_addr_concrete(s, MemAddr { base: Some(REG_R8), index: Some((REG_RBX, 1u8)), disp: 0i64, rip_rel: false }, ft)
            == Some((spec_reg64(s, REG_R8) + spec_reg64(s, REG_RBX)) as u64),
{
    let bv = spec_reg64(s, REG_R8);
    let iv = spec_reg64(s, REG_RBX);
    assert(iv.wrapping_mul(1u64) == iv);
    assert(bv.wrapping_add(iv).wrapping_add(0u64) == bv.wrapping_add(iv));
}

/// Even round composition (`244` instructions, `0x0095..0x0687`).
#[verifier::spinoff_prover]
proof fn lemma_keccak_round_even(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, rc_ptr: u64, ir: int, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 244 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0095u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == rc_ptr,
        0 <= spec_reg64(s0, REG_R12) && spec_reg64(s0, REG_R12) <= 22 && (spec_reg64(s0, REG_R12) as int) == ir,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_mem_range_readable(s0, rc_ptr, 192),
        spec_ranges_disjoint(r8_ptr, 1600, rc_ptr, 192),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s0.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j],
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == in_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 244) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0687u64),
        spec_mem_eq_outside(s0.mem, s_out.mem, ((r8_ptr as int) + 800) as u64, 800),
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[w],
{
    let s1 = lemma_keccak_even_theta(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s2 = lemma_keccak_even_row0(code, code_base, exts, idx + 45, s1, r8_ptr, rc_ptr, ir, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 45, 39);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 implies #[trigger] spec_read_u64_mem(s2.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == in_state[l][w] by {
        lemma_mem_read_u64_frame(s0.mem, s2.mem, ((r8_ptr as int) + 800) as u64, 160, ((r8_ptr as int) + w * 32 + l * 8) as u64);
    }
    let s3 = lemma_keccak_even_row1(code, code_base, exts, idx + 84, s2, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 84, 40);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 implies #[trigger] spec_read_u64_mem(s3.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == in_state[l][w] by {
        lemma_mem_read_u64_frame(s2.mem, s3.mem, ((r8_ptr as int) + 960) as u64, 160, ((r8_ptr as int) + w * 32 + l * 8) as u64);
    }
    let s4 = lemma_keccak_even_row2(code, code_base, exts, idx + 124, s3, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s4, 124, 40);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 implies #[trigger] spec_read_u64_mem(s4.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == in_state[l][w] by {
        lemma_mem_read_u64_frame(s3.mem, s4.mem, ((r8_ptr as int) + 1120) as u64, 160, ((r8_ptr as int) + w * 32 + l * 8) as u64);
    }
    let s5 = lemma_keccak_even_row3(code, code_base, exts, idx + 164, s4, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s5, 164, 40);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == in_state[l][w] by {
        lemma_mem_read_u64_frame(s4.mem, s5.mem, ((r8_ptr as int) + 1280) as u64, 160, ((r8_ptr as int) + w * 32 + l * 8) as u64);
    }
    let s6 = lemma_keccak_even_row4(code, code_base, exts, idx + 204, s5, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s6, 204, 40);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25
        implies #[trigger] spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64)
            == spec_keccak_round(in_state[l], ir)[w] by {
        let a = ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64;
        if w < 5 {
            lemma_mem_read_u64_frame(s5.mem, s6.mem, ((r8_ptr as int) + 1440) as u64, 160, a);
            lemma_mem_read_u64_frame(s4.mem, s5.mem, ((r8_ptr as int) + 1280) as u64, 160, a);
            lemma_mem_read_u64_frame(s3.mem, s4.mem, ((r8_ptr as int) + 1120) as u64, 160, a);
            lemma_mem_read_u64_frame(s2.mem, s3.mem, ((r8_ptr as int) + 960) as u64, 160, a);
            assert(spec_read_u64_mem(s2.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[0 + w]);
        } else if w < 10 {
            lemma_mem_read_u64_frame(s5.mem, s6.mem, ((r8_ptr as int) + 1440) as u64, 160, a);
            lemma_mem_read_u64_frame(s4.mem, s5.mem, ((r8_ptr as int) + 1280) as u64, 160, a);
            lemma_mem_read_u64_frame(s3.mem, s4.mem, ((r8_ptr as int) + 1120) as u64, 160, a);
            assert(spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 960 + (w - 5) * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[5 + (w - 5)]);
        } else if w < 15 {
            lemma_mem_read_u64_frame(s5.mem, s6.mem, ((r8_ptr as int) + 1440) as u64, 160, a);
            lemma_mem_read_u64_frame(s4.mem, s5.mem, ((r8_ptr as int) + 1280) as u64, 160, a);
            assert(spec_read_u64_mem(s4.mem, ((r8_ptr as int) + 1120 + (w - 10) * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[10 + (w - 10)]);
        } else if w < 20 {
            lemma_mem_read_u64_frame(s5.mem, s6.mem, ((r8_ptr as int) + 1440) as u64, 160, a);
            assert(spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 1280 + (w - 15) * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[15 + (w - 15)]);
        } else {
            assert(spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 1440 + (w - 20) * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[20 + (w - 20)]);
        }
        if w >= 5 {
            assert(spec_keccak_round(in_state[l], ir)[w]
                == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[w]) by {
                reveal(spec_keccak_round);
                reveal(spec_keccak_iota);
            };
        }
    }
    s6
}

/// Odd round composition (`244` instructions, `0x0687..0x0c87`).
#[verifier::spinoff_prover]
proof fn lemma_keccak_round_odd(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, rc_ptr: u64, ir: int, in_state: [Seq<u64>; 4],
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 244 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0687u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == rc_ptr,
        0 <= spec_reg64(s0, REG_R12) && spec_reg64(s0, REG_R12) <= 22 && (spec_reg64(s0, REG_R12) as int) == ir - 1,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_mem_range_readable(s0, rc_ptr, 192),
        spec_ranges_disjoint(r8_ptr, 1600, rc_ptr, 192),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s0.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j],
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 244) == Some(s_out),
        s_out.regs == s0.regs, s_out.flags == s0.flags, spec_perms_eq(s0, s_out),
        s_out.ymm.len() == 512,
        s_out.rip == code_base.wrapping_add(0x0c87u64),
        spec_mem_eq_outside(s0.mem, s_out.mem, r8_ptr, 800),
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[w],
{
    let s1 = lemma_keccak_odd_theta(code, code_base, exts, idx, s0, r8_ptr, in_state);
    let s2 = lemma_keccak_odd_row0(code, code_base, exts, idx + 45, s1, r8_ptr, rc_ptr, ir, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 45, 39);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 implies #[trigger] spec_read_u64_mem(s2.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w] by {
        lemma_mem_read_u64_frame(s0.mem, s2.mem, r8_ptr, 160, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64);
    }
    let s3 = lemma_keccak_odd_row1(code, code_base, exts, idx + 84, s2, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s3, 84, 40);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 implies #[trigger] spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w] by {
        lemma_mem_read_u64_frame(s2.mem, s3.mem, ((r8_ptr as int) + 160) as u64, 160, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64);
    }
    let s4 = lemma_keccak_odd_row2(code, code_base, exts, idx + 124, s3, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s3, s4, 124, 40);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 implies #[trigger] spec_read_u64_mem(s4.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w] by {
        lemma_mem_read_u64_frame(s3.mem, s4.mem, ((r8_ptr as int) + 320) as u64, 160, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64);
    }
    let s5 = lemma_keccak_odd_row3(code, code_base, exts, idx + 164, s4, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s5, 164, 40);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64) == in_state[l][w] by {
        lemma_mem_read_u64_frame(s4.mem, s5.mem, ((r8_ptr as int) + 480) as u64, 160, ((r8_ptr as int) + 800 + w * 32 + l * 8) as u64);
    }
    let s6 = lemma_keccak_odd_row4(code, code_base, exts, idx + 204, s5, r8_ptr, in_state);
    lemma_exec_seq(code, code_base, exts, idx, s0, s5, s6, 204, 40);
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25
        implies #[trigger] spec_read_u64_mem(s6.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64)
            == spec_keccak_round(in_state[l], ir)[w] by {
        let a = ((r8_ptr as int) + w * 32 + l * 8) as u64;
        if w < 5 {
            lemma_mem_read_u64_frame(s5.mem, s6.mem, ((r8_ptr as int) + 640) as u64, 160, a);
            lemma_mem_read_u64_frame(s4.mem, s5.mem, ((r8_ptr as int) + 480) as u64, 160, a);
            lemma_mem_read_u64_frame(s3.mem, s4.mem, ((r8_ptr as int) + 320) as u64, 160, a);
            lemma_mem_read_u64_frame(s2.mem, s3.mem, ((r8_ptr as int) + 160) as u64, 160, a);
            assert(spec_read_u64_mem(s2.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == spec_keccak_round(in_state[l], ir)[0 + w]);
        } else if w < 10 {
            lemma_mem_read_u64_frame(s5.mem, s6.mem, ((r8_ptr as int) + 640) as u64, 160, a);
            lemma_mem_read_u64_frame(s4.mem, s5.mem, ((r8_ptr as int) + 480) as u64, 160, a);
            lemma_mem_read_u64_frame(s3.mem, s4.mem, ((r8_ptr as int) + 320) as u64, 160, a);
            assert(spec_read_u64_mem(s3.mem, ((r8_ptr as int) + 160 + (w - 5) * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[5 + (w - 5)]);
        } else if w < 15 {
            lemma_mem_read_u64_frame(s5.mem, s6.mem, ((r8_ptr as int) + 640) as u64, 160, a);
            lemma_mem_read_u64_frame(s4.mem, s5.mem, ((r8_ptr as int) + 480) as u64, 160, a);
            assert(spec_read_u64_mem(s4.mem, ((r8_ptr as int) + 320 + (w - 10) * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[10 + (w - 10)]);
        } else if w < 20 {
            lemma_mem_read_u64_frame(s5.mem, s6.mem, ((r8_ptr as int) + 640) as u64, 160, a);
            assert(spec_read_u64_mem(s5.mem, ((r8_ptr as int) + 480 + (w - 15) * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[15 + (w - 15)]);
        } else {
            assert(spec_read_u64_mem(s6.mem, ((r8_ptr as int) + 640 + (w - 20) * 32 + l * 8) as u64) == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[20 + (w - 20)]);
        }
        if w >= 5 {
            assert(spec_keccak_round(in_state[l], ir)[w]
                == spec_keccak_chi(spec_keccak_pi(spec_keccak_rho(spec_keccak_theta(in_state[l]))))[w]) by {
                reveal(spec_keccak_round);
                reveal(spec_keccak_iota);
            };
        }
    }
    s6
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_double_round_loop_code(code: Seq<u8>)
    requires code == spec_keccak_code(),
    ensures
        code.len() == 3417,
        code[0x0c87] == 0x49u8 && code[0x0c88] == 0x83u8 && code[0x0c89] == 0xc4u8 && code[0x0c8a] == 0x02u8,
        code[0x0c8b] == 0x49u8 && code[0x0c8c] == 0x83u8 && code[0x0c8d] == 0xfcu8 && code[0x0c8e] == 0x18u8,
        code[0x0c8f] == 0x0fu8 && code[0x0c90] == 0x82u8 && code[0x0c91] == 0x00u8 && code[0x0c92] == 0xf4u8 && code[0x0c93] == 0xffu8 && code[0x0c94] == 0xffu8,
{
    assert(code.len() == 3417 && code.subrange(0x0c87, 0x0c95) =~= seq![
        0x49u8, 0x83u8, 0xc4u8, 0x02u8, 0x49u8, 0x83u8, 0xfcu8, 0x18u8, 0x0fu8, 0x82u8, 0x00u8, 0xf4u8, 0xffu8, 0xffu8,
    ]) by {
        reveal(spec_keccak_code);
    };
}

/// 12-iteration double-round loop (`12 * 491 = 5892` steps, `0x0095..0x0c95`).
#[verifier::spinoff_prover]
proof fn lemma_keccak_double_round_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, rc_ptr: u64,
    orig_state: [Seq<u64>; 4], iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        iter < 12,
        idx + (12 - iter) * 491 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0095u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RDX) == rc_ptr,
        spec_reg64(s0, REG_R12) == (iter * 2) as u64,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_mem_range_readable(s0, rc_ptr, 192),
        spec_ranges_disjoint(r8_ptr, 1600, rc_ptr, 192),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s0.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j],
        forall|l: int| 0 <= l < 4 ==> (#[trigger] orig_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == spec_keccak_rounds(orig_state[l], iter * 2)[w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((12 - iter) * 491) as nat) == Some(s_out),
        s_out.regs.len() == 128, s_out.ymm.len() == 512,
        spec_perms_eq(s0, s_out),
        s_out.rip == code_base.wrapping_add(0x0c95u64),
        forall|r: u8| r < 16u8 && r != REG_R12 ==> spec_reg64(s_out, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s_out.mem, r8_ptr, 1600),
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == spec_keccak_f1600(orig_state[l])[w],
    decreases 12 - iter,
{
    lemma_keccak_double_round_loop_code(code);
    let ir = (iter * 2) as int;
    let st0 = [
        spec_keccak_rounds(orig_state[0], iter * 2),
        spec_keccak_rounds(orig_state[1], iter * 2),
        spec_keccak_rounds(orig_state[2], iter * 2),
        spec_keccak_rounds(orig_state[3], iter * 2),
    ];
    assert forall|l: int| 0 <= l < 4 implies (#[trigger] st0[l]).len() == 25 by {
        lemma_keccak_rounds_len(orig_state[l], iter * 2);
    }
    let s1 = lemma_keccak_round_even(code, code_base, exts, idx, s0, r8_ptr, rc_ptr, ir, st0);
    assert forall|j: int| 0 <= j < 24 implies #[trigger] spec_read_u64_mem(s1.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j] by {
        lemma_mem_read_u64_frame(s0.mem, s1.mem, ((r8_ptr as int) + 800) as u64, 800, (rc_ptr + (j * 8) as u64) as u64);
    }
    let st1 = [
        spec_keccak_round(st0[0], ir),
        spec_keccak_round(st0[1], ir),
        spec_keccak_round(st0[2], ir),
        spec_keccak_round(st0[3], ir),
    ];
    assert forall|l: int| 0 <= l < 4 implies (#[trigger] st1[l]).len() == 25 by {
        reveal(spec_keccak_round);
        reveal(spec_keccak_theta);
        reveal(spec_keccak_rho);
        reveal(spec_keccak_pi);
        reveal(spec_keccak_chi);
        reveal(spec_keccak_iota);
    }
    let s2 = lemma_keccak_round_odd(code, code_base, exts, idx + 244, s1, r8_ptr, rc_ptr, ir + 1, st1);
    lemma_exec_seq(code, code_base, exts, idx, s0, s1, s2, 244, 244);

    // 0x0c87: add r12, 2; 0x0c8b: cmp r12, 0x18; 0x0c8f: jb 0x0095
    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0c87, s2.rip, 0u8, AluOp::Add, REG_R12, 2u8);
    assert(spec_sign_extend(2u64, Width::W8, Width::W64) == 2u64) by (bit_vector);
    let s3 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 488) as int], s2, 4usize, AluOp::Add, Width::W64, true, REG_R12, Operand::Imm(2u64), 2u64, None);
    lemma_add64_math_any((iter * 2) as u64, 2u64, s2.flags.cf, s2.flags.df);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 488);
    assert(spec_reg64(s3, REG_R12) == ((iter + 1) * 2) as u64);

    lemma_decode_alu_ri64_s8(code, 0x0c8b, s3.rip, 7u8, AluOp::Cmp, REG_R12, 24u8);
    assert(spec_sign_extend(24u64, Width::W8, Width::W64) == 24u64) by (bit_vector);
    assert((24u64 & 0xffff_ffff_ffff_ffffu64) == 24u64) by (bit_vector);
    let s4 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 489) as int], s3, 4usize, AluOp::Cmp, Width::W64, true, REG_R12, Operand::Imm(24u64), 24u64);
    assert(s4.flags.cf == (spec_reg64(s3, REG_R12) < 24u64)) by {
        reveal(spec_compute_alu);
        let a = spec_reg64(s3, REG_R12);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a && (24u64 & 0xffff_ffff_ffff_ffffu64) == 24u64) by (bit_vector);
    };
    assert(s4.flags.cf == (iter < 11));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 489);

    assert(0x00u8 == (0xffff_f400u32 & 0xffu32) as u8 && 0xf4u8 == ((0xffff_f400u32 >> 8u32) & 0xffu32) as u8
        && 0xffu8 == ((0xffff_f400u32 >> 16u32) & 0xffu32) as u8 && 0xffu8 == ((0xffff_f400u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_read_u32_le_hs(code, 0x0c91, 0xffff_f400u32);
    lemma_decode_jb_rel32(code, 0x0c8f, s4.rip, 0xffff_f400u32);
    assert(spec_sext_u32_to_u64(0xffff_f400u32) == 0xffff_ffff_ffff_f400u64) by (bit_vector);
    assert(s4.rip.wrapping_add(6u64).wrapping_add(0xffff_ffff_ffff_f400u64) == code_base.wrapping_add(0x0095u64));
    let s5 = lemma_step_jb(code, code_base, exts[(idx + 490) as int], s4, 6usize, code_base.wrapping_add(0x0095u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s4, s5, 490);
    assert(s2.regs == s0.regs);
    assert forall|r: u8| r < 16u8 && r != REG_R12 implies spec_reg64(s5, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s5, r) == spec_reg64(s3, r));
        assert(spec_reg64(s3, r) == spec_reg64(s2, r));
    }

    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25
        implies #[trigger] spec_read_u64_mem(s5.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64)
            == spec_keccak_rounds(orig_state[l], (iter + 1) * 2)[w] by {
        lemma_keccak_rounds_step(orig_state[l], iter * 2);
        lemma_keccak_rounds_step(orig_state[l], iter * 2 + 1);
    }
    if iter == 11 {
        s5
    } else {
        assert forall|j: int| 0 <= j < 24 implies #[trigger] spec_read_u64_mem(s5.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j] by {
            lemma_mem_read_u64_frame(s1.mem, s5.mem, r8_ptr, 800, (rc_ptr + (j * 8) as u64) as u64);
        }
        let s_end = lemma_keccak_double_round_loop(code, code_base, exts, idx + 491, s5, r8_ptr, rc_ptr, orig_state, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s5, s_end, 491, ((11 - iter) * 491) as nat);
        s_end
    }
}

/// Load loop (`25 * 12 = 300` steps, `0x0052..0x0092`): transpose 4x25 `u64` states into `ws[0..800]`.
#[verifier::spinoff_prover]
proof fn lemma_read_u64_mem_eq_outside(m1: Map<u64, u8>, m2: Map<u64, u8>, base: u64, len: nat, a: u64)
    requires
        spec_mem_eq_outside(m1, m2, base, len),
        (a as nat) + 8 <= (u64::MAX as nat) + 1,
        spec_ranges_disjoint(a, 8, base, len),
    ensures
        spec_read_u64_mem(m2, a) == spec_read_u64_mem(m1, a),
{
    assert(m2[a] == m1[a]);
    assert(m2[(a + 1) as u64] == m1[(a + 1) as u64]);
    assert(m2[(a + 2) as u64] == m1[(a + 2) as u64]);
    assert(m2[(a + 3) as u64] == m1[(a + 3) as u64]);
    assert(m2[(a + 4) as u64] == m1[(a + 4) as u64]);
    assert(m2[(a + 5) as u64] == m1[(a + 5) as u64]);
    assert(m2[(a + 6) as u64] == m1[(a + 6) as u64]);
    assert(m2[(a + 7) as u64] == m1[(a + 7) as u64]);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_load_pair(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, states_ptr: u64, r8_ptr: u64, in_state: [Seq<u64>; 4], iter: nat, lane: nat,
) -> (s2: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        iter < 25,
        lane < 4,
        idx + 2 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add((0x0052 + (if lane == 0 { 0int } else { 9 + ((lane - 1) as int) * 14 })) as u64),
        spec_reg64(s0, REG_RCX) == states_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RBX) == iter as u64,
        spec_reg64(s0, REG_RSI) == (r8_ptr + (iter * 32) as u64) as u64,
        spec_mem_range_readable(s0, states_ptr, 800),
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_ranges_disjoint(states_ptr, 800, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        spec_read_u64_mem(s0.mem, ((states_ptr as int) + (lane as int) * 200 + (iter as int) * 8) as u64) == in_state[lane as int][iter as int],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs == s0.regs, s2.ymm.len() == 512,
        spec_perms_eq(s0, s2),
        s2.rip == code_base.wrapping_add((0x0052 + 9 + (lane as int) * 14) as u64),
        spec_mem_eq_outside(s0.mem, s2.mem, ((r8_ptr as int) + (iter as int) * 32 + (lane as int) * 8) as u64, 8),
        spec_read_u64_mem(s2.mem, ((r8_ptr as int) + (iter as int) * 32 + (lane as int) * 8) as u64) == in_state[lane as int][iter as int],
{
    assert(code.len() == 3417 && code.subrange(0x0052, 0x0092) =~= seq![
        0xc5u8, 0xfau8, 0x7eu8, 0x04u8, 0xd9u8, 0xc5u8, 0xf9u8, 0xd6u8, 0x06u8, 0xc5u8, 0xfau8, 0x7eu8, 0x84u8, 0xd9u8, 0xc8u8, 0x00u8,
        0x00u8, 0x00u8, 0xc5u8, 0xf9u8, 0xd6u8, 0x46u8, 0x08u8, 0xc5u8, 0xfau8, 0x7eu8, 0x84u8, 0xd9u8, 0x90u8, 0x01u8, 0x00u8, 0x00u8,
        0xc5u8, 0xf9u8, 0xd6u8, 0x46u8, 0x10u8, 0xc5u8, 0xfau8, 0x7eu8, 0x84u8, 0xd9u8, 0x58u8, 0x02u8, 0x00u8, 0x00u8, 0xc5u8, 0xf9u8,
        0xd6u8, 0x46u8, 0x18u8, 0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0xffu8, 0xc3u8, 0x48u8, 0x83u8, 0xfbu8, 0x19u8, 0x72u8, 0xc0u8,
    ]) by { reveal(spec_keccak_code); };
    let w = iter as int;
    let rsi = (r8_ptr + (iter * 32) as u64) as u64;
    let src_ea = ((states_ptr as int) + (lane as int) * 200 + w * 8) as u64;
    let dst_ea = (rsi + (lane * 8) as u64) as u64;
    lemma_mem_range_readable_subrange(s0, states_ptr, 800, src_ea, 8);
    let (s1, st_off, st_disp, use_st_disp): (SpecConcreteState, int, i8, bool) = if lane == 0 {
        lemma_decode_vmovq_load_sib_disp32(code, 0x0052, s0.rip, 0u8, REG_RCX, REG_RBX, 0u32, false);
        lemma_eval_addr_sib8_disp(s0, REG_RCX, REG_RBX, 0i64, s0.rip.wrapping_add(5u64));
        (lemma_step_vmovq_load(code, code_base, exts[idx as int], s0, 5usize, 0u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RBX, 8u8)), disp: 0i64, rip_rel: false }, src_ea), 0x0057, 0i8, false)
    } else if lane == 1 {
        assert(0xc8u8 == (200u32 & 0xffu32) as u8 && 0x00u8 == ((200u32 >> 8u32) & 0xffu32) as u8
            && 0x00u8 == ((200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
        assert(spec_sext_u32_to_i64(200u32) == 200i64) by (bit_vector);
        lemma_decode_vmovq_load_sib_disp32(code, 0x005b, s0.rip, 0u8, REG_RCX, REG_RBX, 200u32, true);
        lemma_eval_addr_sib8_disp(s0, REG_RCX, REG_RBX, 200i64, s0.rip.wrapping_add(9u64));
        (lemma_step_vmovq_load(code, code_base, exts[idx as int], s0, 9usize, 0u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RBX, 8u8)), disp: 200i64, rip_rel: false }, src_ea), 0x0064, 8i8, true)
    } else if lane == 2 {
        assert(0x90u8 == (400u32 & 0xffu32) as u8 && 0x01u8 == ((400u32 >> 8u32) & 0xffu32) as u8
            && 0x00u8 == ((400u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((400u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
        assert(spec_sext_u32_to_i64(400u32) == 400i64) by (bit_vector);
        lemma_decode_vmovq_load_sib_disp32(code, 0x0069, s0.rip, 0u8, REG_RCX, REG_RBX, 400u32, true);
        lemma_eval_addr_sib8_disp(s0, REG_RCX, REG_RBX, 400i64, s0.rip.wrapping_add(9u64));
        (lemma_step_vmovq_load(code, code_base, exts[idx as int], s0, 9usize, 0u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RBX, 8u8)), disp: 400i64, rip_rel: false }, src_ea), 0x0072, 16i8, true)
    } else {
        assert(0x58u8 == (600u32 & 0xffu32) as u8 && 0x02u8 == ((600u32 >> 8u32) & 0xffu32) as u8
            && 0x00u8 == ((600u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((600u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
        assert(spec_sext_u32_to_i64(600u32) == 600i64) by (bit_vector);
        lemma_decode_vmovq_load_sib_disp32(code, 0x0077, s0.rip, 0u8, REG_RCX, REG_RBX, 600u32, true);
        lemma_eval_addr_sib8_disp(s0, REG_RCX, REG_RBX, 600i64, s0.rip.wrapping_add(9u64));
        (lemma_step_vmovq_load(code, code_base, exts[idx as int], s0, 9usize, 0u8, MemAddr { base: Some(REG_RCX), index: Some((REG_RBX, 8u8)), disp: 600i64, rip_rel: false }, src_ea), 0x0080, 24i8, true)
    };
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    let st_len: usize = if use_st_disp { 5usize } else { 4usize };
    lemma_decode_vmovq_store_base_disp(code, st_off, s1.rip, REG_RSI, st_disp, use_st_disp, 0u8);
    lemma_eval_addr_rsi_disp(s1, st_disp as i64, s1.rip.wrapping_add(st_len as u64));
    lemma_mem_range_rws_subrange(s1, r8_ptr, 1600, dst_ea, 8);
    let s2 = lemma_step_vmovq_store(code, code_base, exts[(idx + 1) as int], s1, st_len, MemAddr { base: Some(REG_RSI), index: None, disp: st_disp as i64, rip_rel: false }, 0u8, dst_ea);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(dst_ea == ((r8_ptr as int) + w * 32 + (lane as int) * 8) as u64);
    assert(spec_mem_eq_outside(s0.mem, s2.mem, dst_ea, 8));
    lemma_read_write_mem64_same(s1.mem, dst_ea, in_state[lane as int][w]);
    s2
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_load_4lanes(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, states_ptr: u64, r8_ptr: u64, in_state: [Seq<u64>; 4], iter: nat,
) -> (s8: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        iter < 25,
        idx + 8 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0052u64),
        spec_reg64(s0, REG_RCX) == states_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RBX) == iter as u64,
        spec_reg64(s0, REG_RSI) == (r8_ptr + (iter * 32) as u64) as u64,
        spec_mem_range_readable(s0, states_ptr, 800),
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_ranges_disjoint(states_ptr, 800, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((states_ptr as int) + l * 200 + w * 8) as u64) == in_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 8) == Some(s8),
        s8.regs == s0.regs, s8.ymm.len() == 512,
        spec_perms_eq(s0, s8),
        s8.rip == code_base.wrapping_add(0x0085u64),
        spec_mem_eq_outside(s0.mem, s8.mem, ((r8_ptr as int) + (iter as int) * 32) as u64, 32),
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_read_u64_mem(s8.mem, ((r8_ptr as int) + (iter as int) * 32 + l * 8) as u64) == in_state[l][iter as int],
{
    let w = iter as int;
    let s2 = lemma_keccak_load_pair(code, code_base, exts, idx, s0, states_ptr, r8_ptr, in_state, iter, 0);
    lemma_read_u64_mem_eq_outside(s0.mem, s2.mem, ((r8_ptr as int) + w * 32) as u64, 8, ((states_ptr as int) + 200 + w * 8) as u64);
    let s4 = lemma_keccak_load_pair(code, code_base, exts, idx + 2, s2, states_ptr, r8_ptr, in_state, iter, 1);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s4, 2, 2);
    lemma_read_u64_mem_eq_outside(s2.mem, s4.mem, ((r8_ptr as int) + w * 32 + 8) as u64, 8, ((states_ptr as int) + 400 + w * 8) as u64);
    lemma_read_u64_mem_eq_outside(s0.mem, s2.mem, ((r8_ptr as int) + w * 32) as u64, 8, ((states_ptr as int) + 400 + w * 8) as u64);
    let s6 = lemma_keccak_load_pair(code, code_base, exts, idx + 4, s4, states_ptr, r8_ptr, in_state, iter, 2);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s6, 4, 2);
    lemma_read_u64_mem_eq_outside(s4.mem, s6.mem, ((r8_ptr as int) + w * 32 + 16) as u64, 8, ((states_ptr as int) + 600 + w * 8) as u64);
    lemma_read_u64_mem_eq_outside(s2.mem, s4.mem, ((r8_ptr as int) + w * 32 + 8) as u64, 8, ((states_ptr as int) + 600 + w * 8) as u64);
    lemma_read_u64_mem_eq_outside(s0.mem, s2.mem, ((r8_ptr as int) + w * 32) as u64, 8, ((states_ptr as int) + 600 + w * 8) as u64);
    let s8 = lemma_keccak_load_pair(code, code_base, exts, idx + 6, s6, states_ptr, r8_ptr, in_state, iter, 3);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s8, 6, 2);

    assert(spec_mem_eq_outside(s0.mem, s8.mem, ((r8_ptr as int) + w * 32) as u64, 32)) by {
        assert forall|a: u64| !((((r8_ptr as int) + w * 32) as nat) <= (a as nat) && (a as nat) < (((r8_ptr as int) + w * 32) as nat) + 32)
            implies #[trigger] s8.mem[a] == s0.mem[a] by {
            assert(s8.mem[a] == s6.mem[a] && s6.mem[a] == s4.mem[a] && s4.mem[a] == s2.mem[a] && s2.mem[a] == s0.mem[a]);
        }
    };
    assert forall|l: int| 0 <= l < 4
        implies #[trigger] spec_read_u64_mem(s8.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == in_state[l][w] by {
        let a = ((r8_ptr as int) + w * 32 + l * 8) as u64;
        if l == 0 {
            lemma_read_u64_mem_eq_outside(s2.mem, s4.mem, ((r8_ptr as int) + w * 32 + 8) as u64, 8, a);
            lemma_read_u64_mem_eq_outside(s4.mem, s6.mem, ((r8_ptr as int) + w * 32 + 16) as u64, 8, a);
            lemma_read_u64_mem_eq_outside(s6.mem, s8.mem, ((r8_ptr as int) + w * 32 + 24) as u64, 8, a);
        } else if l == 1 {
            lemma_read_u64_mem_eq_outside(s4.mem, s6.mem, ((r8_ptr as int) + w * 32 + 16) as u64, 8, a);
            lemma_read_u64_mem_eq_outside(s6.mem, s8.mem, ((r8_ptr as int) + w * 32 + 24) as u64, 8, a);
        } else if l == 2 {
            lemma_read_u64_mem_eq_outside(s6.mem, s8.mem, ((r8_ptr as int) + w * 32 + 24) as u64, 8, a);
        }
    };
    s8
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_load_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, states_ptr: u64, r8_ptr: u64, in_state: [Seq<u64>; 4], iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        iter < 25,
        idx + (25 - iter) * 12 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0052u64),
        spec_reg64(s0, REG_RCX) == states_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RBX) == iter as u64,
        spec_reg64(s0, REG_RSI) == (r8_ptr + (iter * 32) as u64) as u64,
        spec_mem_range_readable(s0, states_ptr, 800),
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_ranges_disjoint(states_ptr, 800, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((states_ptr as int) + l * 200 + w * 8) as u64) == in_state[l][w],
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < (iter as int) ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == in_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((25 - iter) * 12) as nat) == Some(s_out),
        s_out.regs.len() == 128, s_out.ymm.len() == 512,
        spec_perms_eq(s0, s_out),
        s_out.rip == code_base.wrapping_add(0x0092u64),
        forall|r: u8| r < 16u8 && r != REG_RBX && r != REG_RSI ==> spec_reg64(s_out, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s_out.mem, r8_ptr, 800),
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == in_state[l][w],
    decreases 25 - iter,
{
    assert(code.len() == 3417 && code.subrange(0x0085, 0x0092) =~= seq![
        0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0xffu8, 0xc3u8, 0x48u8, 0x83u8, 0xfbu8, 0x19u8, 0x72u8, 0xc0u8,
    ]) by { reveal(spec_keccak_code); };
    let w = iter as int;
    let s8 = lemma_keccak_load_4lanes(code, code_base, exts, idx, s0, states_ptr, r8_ptr, in_state, iter);

    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0085, s8.rip, 0u8, AluOp::Add, REG_RSI, 32u8);
    assert(spec_sign_extend(32u64, Width::W8, Width::W64) == 32u64) by (bit_vector);
    let s9 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 8) as int], s8, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(32u64), 32u64, None);
    assert(spec_reg64(s9, REG_RSI) == (r8_ptr + ((iter + 1) * 32) as u64) as u64) by {
        let _a = spec_reg64(s8, REG_RSI);
        assert((spec_reg64(s9, REG_RSI) as nat) + b2n(s9.flags.cf) * p64() == (_a as nat) + 32);
        assert(p64() == 0x1_0000_0000_0000_0000nat);
        assert((r8_ptr as nat) + 800 < p64());
        assert((_a as nat) == (r8_ptr as nat) + iter * 32);
        assert((_a as nat) + 32 == (r8_ptr as nat) + (iter + 1) * 32);
        assert((_a as nat) + 32 < p64());
        assert(!s9.flags.cf && (spec_reg64(s9, REG_RSI) as nat) == (r8_ptr as nat) + (iter + 1) * 32);
    };
    assert(spec_reg64(s9, REG_RBX) == iter as u64 && spec_reg64(s9, REG_RCX) == states_ptr && spec_reg64(s9, REG_R8) == r8_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_decode_inc_r64(code, 0x0089, s9.rip, REG_RBX);
    let s10 = lemma_step_inc_r64(code, code_base, exts[(idx + 9) as int], s9, 3usize, REG_RBX);
    lemma_read_write_reg64_same(s9.regs, REG_RBX, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s9.regs, REG_RBX, REG_RSI, Width::W64, true, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s9.regs, REG_RBX, REG_RCX, Width::W64, true, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s9.regs, REG_RBX, REG_R8, Width::W64, true, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
    assert(spec_reg64(s10, REG_RBX) == (iter + 1) as u64
        && spec_reg64(s10, REG_RSI) == spec_reg64(s9, REG_RSI)
        && spec_reg64(s10, REG_RCX) == states_ptr && spec_reg64(s10, REG_R8) == r8_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_decode_alu_ri64_s8(code, 0x008c, s10.rip, 7u8, AluOp::Cmp, REG_RBX, 25u8);
    assert(spec_sign_extend(25u64, Width::W8, Width::W64) == 25u64 && (25u64 & 0xffff_ffff_ffff_ffffu64) == 25u64) by (bit_vector);
    let s11 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 10) as int], s10, 4usize, AluOp::Cmp, Width::W64, true, REG_RBX, Operand::Imm(25u64), 25u64);
    assert(s11.flags.cf == (spec_reg64(s10, REG_RBX) < 25u64)) by {
        reveal(spec_compute_alu);
        let a = spec_reg64(s10, REG_RBX);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a && (25u64 & 0xffff_ffff_ffff_ffffu64) == 25u64) by (bit_vector);
    };
    assert(s11.flags.cf == (iter < 24));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    lemma_decode_jb_rel8(code, 0x0090, s11.rip, 0xc0u8);
    assert(spec_sext_u8_to_u64(0xc0u8) == 0xffff_ffff_ffff_ffc0u64) by (bit_vector);
    assert(s11.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ffc0u64) == code_base.wrapping_add(0x0052u64));
    let s12 = lemma_step_jb(code, code_base, exts[(idx + 11) as int], s11, 2usize, code_base.wrapping_add(0x0052u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);

    assert forall|r: u8| r < 16u8 && r != REG_RBX && r != REG_RSI implies spec_reg64(s12, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s12, r) == spec_reg64(s11, r) && spec_reg64(s11, r) == spec_reg64(s10, r));
        lemma_read_write_reg64_diff(s9.regs, REG_RBX, r, Width::W64, true, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
        assert(spec_reg64(s9, r) == spec_reg64(s8, r) && s8.regs == s0.regs);
    };
    assert(spec_mem_eq_outside(s0.mem, s12.mem, r8_ptr, 800));
    assert forall|l: int, ww: int| 0 <= l < 4 && 0 <= ww < 25
        implies #[trigger] spec_read_u64_mem(s12.mem, ((states_ptr as int) + l * 200 + ww * 8) as u64) == in_state[l][ww] by {
        lemma_read_u64_mem_eq_outside(s0.mem, s12.mem, r8_ptr, 800, ((states_ptr as int) + l * 200 + ww * 8) as u64);
    };
    assert forall|l: int, ww: int| 0 <= l < 4 && 0 <= ww < (iter as int) + 1
        implies #[trigger] spec_read_u64_mem(s12.mem, ((r8_ptr as int) + ww * 32 + l * 8) as u64) == in_state[l][ww] by {
        if ww < w {
            lemma_read_u64_mem_eq_outside(s0.mem, s8.mem, ((r8_ptr as int) + w * 32) as u64, 32, ((r8_ptr as int) + ww * 32 + l * 8) as u64);
        }
    };
    if iter == 24 {
        s12
    } else {
        let s_end = lemma_keccak_load_loop(code, code_base, exts, idx + 12, s12, states_ptr, r8_ptr, in_state, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s12, s_end, 12, ((24 - iter) * 12) as nat);
        s_end
    }
}

/// Store loop (`25 * 12 = 300` steps, `0x0c9b..0x0cdb`): transpose `ws[0..800]` back into `states[0..800]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_store_pair(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, states_ptr: u64, r8_ptr: u64, out_state: [Seq<u64>; 4], iter: nat, lane: nat,
) -> (s2: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        iter < 25,
        lane < 4,
        idx + 2 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add((0x0c9b + (if lane == 0 { 0int } else { 9 + ((lane - 1) as int) * 14 })) as u64),
        spec_reg64(s0, REG_RCX) == states_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RBX) == iter as u64,
        spec_reg64(s0, REG_RSI) == (r8_ptr + (iter * 32) as u64) as u64,
        spec_mem_range_rws(s0, states_ptr, 800),
        spec_mem_range_readable(s0, r8_ptr, 800),
        (r8_ptr as nat) + 800 < p64(),
        spec_ranges_disjoint(states_ptr, 800, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] out_state[l]).len() == 25,
        spec_read_u64_mem(s0.mem, ((r8_ptr as int) + (iter as int) * 32 + (lane as int) * 8) as u64) == out_state[lane as int][iter as int],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 2) == Some(s2),
        s2.regs == s0.regs, s2.ymm.len() == 512,
        spec_perms_eq(s0, s2),
        s2.rip == code_base.wrapping_add((0x0c9b + 9 + (lane as int) * 14) as u64),
        spec_mem_eq_outside(s0.mem, s2.mem, ((states_ptr as int) + (lane as int) * 200 + (iter as int) * 8) as u64, 8),
        spec_read_u64_mem(s2.mem, ((states_ptr as int) + (lane as int) * 200 + (iter as int) * 8) as u64) == out_state[lane as int][iter as int],
{
    assert(code.len() == 3417 && code.subrange(0x0c9b, 0x0cdb) =~= seq![
        0xc5u8, 0xfau8, 0x7eu8, 0x06u8, 0xc5u8, 0xf9u8, 0xd6u8, 0x04u8, 0xd9u8, 0xc5u8, 0xfau8, 0x7eu8, 0x46u8, 0x08u8, 0xc5u8, 0xf9u8,
        0xd6u8, 0x84u8, 0xd9u8, 0xc8u8, 0x00u8, 0x00u8, 0x00u8, 0xc5u8, 0xfau8, 0x7eu8, 0x46u8, 0x10u8, 0xc5u8, 0xf9u8, 0xd6u8, 0x84u8,
        0xd9u8, 0x90u8, 0x01u8, 0x00u8, 0x00u8, 0xc5u8, 0xfau8, 0x7eu8, 0x46u8, 0x18u8, 0xc5u8, 0xf9u8, 0xd6u8, 0x84u8, 0xd9u8, 0x58u8,
        0x02u8, 0x00u8, 0x00u8, 0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0xffu8, 0xc3u8, 0x48u8, 0x83u8, 0xfbu8, 0x19u8, 0x72u8, 0xc0u8,
    ]) by { reveal(spec_keccak_code); };
    let w = iter as int;
    let rsi = (r8_ptr + (iter * 32) as u64) as u64;
    let src_ea = (rsi + (lane * 8) as u64) as u64;
    let dst_ea = ((states_ptr as int) + (lane as int) * 200 + w * 8) as u64;
    let ld_off: int = if lane == 0 { 0x0c9b } else { 0x0c9b + 9 + ((lane - 1) as int) * 14 };
    let ld_disp: i8 = (lane * 8) as i8;
    let use_ld_disp: bool = lane != 0;
    let ld_len: usize = if use_ld_disp { 5usize } else { 4usize };
    lemma_decode_vmovq_load_base_disp(code, ld_off, s0.rip, 0u8, REG_RSI, ld_disp, use_ld_disp);
    lemma_eval_addr_rsi_disp(s0, ld_disp as i64, s0.rip.wrapping_add(ld_len as u64));
    lemma_mem_range_readable_subrange(s0, r8_ptr, 800, src_ea, 8);
    let s1 = lemma_step_vmovq_load(code, code_base, exts[idx as int], s0, ld_len, 0u8, MemAddr { base: Some(REG_RSI), index: None, disp: ld_disp as i64, rip_rel: false }, src_ea);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);
    lemma_mem_range_rws_subrange(s1, states_ptr, 800, dst_ea, 8);
    let s2 = if lane == 0 {
        lemma_decode_vmovq_store_sib_disp32(code, 0x0c9f, s1.rip, REG_RCX, REG_RBX, 0u32, false, 0u8);
        lemma_eval_addr_sib8_disp(s1, REG_RCX, REG_RBX, 0i64, s1.rip.wrapping_add(5u64));
        lemma_step_vmovq_store(code, code_base, exts[(idx + 1) as int], s1, 5usize, MemAddr { base: Some(REG_RCX), index: Some((REG_RBX, 8u8)), disp: 0i64, rip_rel: false }, 0u8, dst_ea)
    } else if lane == 1 {
        assert(0xc8u8 == (200u32 & 0xffu32) as u8 && 0x00u8 == ((200u32 >> 8u32) & 0xffu32) as u8
            && 0x00u8 == ((200u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((200u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
        assert(spec_sext_u32_to_i64(200u32) == 200i64) by (bit_vector);
        lemma_decode_vmovq_store_sib_disp32(code, 0x0ca9, s1.rip, REG_RCX, REG_RBX, 200u32, true, 0u8);
        lemma_eval_addr_sib8_disp(s1, REG_RCX, REG_RBX, 200i64, s1.rip.wrapping_add(9u64));
        lemma_step_vmovq_store(code, code_base, exts[(idx + 1) as int], s1, 9usize, MemAddr { base: Some(REG_RCX), index: Some((REG_RBX, 8u8)), disp: 200i64, rip_rel: false }, 0u8, dst_ea)
    } else if lane == 2 {
        assert(0x90u8 == (400u32 & 0xffu32) as u8 && 0x01u8 == ((400u32 >> 8u32) & 0xffu32) as u8
            && 0x00u8 == ((400u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((400u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
        assert(spec_sext_u32_to_i64(400u32) == 400i64) by (bit_vector);
        lemma_decode_vmovq_store_sib_disp32(code, 0x0cb7, s1.rip, REG_RCX, REG_RBX, 400u32, true, 0u8);
        lemma_eval_addr_sib8_disp(s1, REG_RCX, REG_RBX, 400i64, s1.rip.wrapping_add(9u64));
        lemma_step_vmovq_store(code, code_base, exts[(idx + 1) as int], s1, 9usize, MemAddr { base: Some(REG_RCX), index: Some((REG_RBX, 8u8)), disp: 400i64, rip_rel: false }, 0u8, dst_ea)
    } else {
        assert(0x58u8 == (600u32 & 0xffu32) as u8 && 0x02u8 == ((600u32 >> 8u32) & 0xffu32) as u8
            && 0x00u8 == ((600u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((600u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
        assert(spec_sext_u32_to_i64(600u32) == 600i64) by (bit_vector);
        lemma_decode_vmovq_store_sib_disp32(code, 0x0cc5, s1.rip, REG_RCX, REG_RBX, 600u32, true, 0u8);
        lemma_eval_addr_sib8_disp(s1, REG_RCX, REG_RBX, 600i64, s1.rip.wrapping_add(9u64));
        lemma_step_vmovq_store(code, code_base, exts[(idx + 1) as int], s1, 9usize, MemAddr { base: Some(REG_RCX), index: Some((REG_RBX, 8u8)), disp: 600i64, rip_rel: false }, 0u8, dst_ea)
    };
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);
    assert(src_ea == ((r8_ptr as int) + w * 32 + (lane as int) * 8) as u64);
    assert(spec_mem_eq_outside(s0.mem, s2.mem, dst_ea, 8));
    lemma_read_write_mem64_same(s1.mem, dst_ea, out_state[lane as int][w]);
    s2
}

#[verifier::spinoff_prover]
proof fn lemma_keccak_store_4lanes(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, states_ptr: u64, r8_ptr: u64, out_state: [Seq<u64>; 4], iter: nat,
) -> (s8: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        iter < 25,
        idx + 8 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0c9bu64),
        spec_reg64(s0, REG_RCX) == states_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RBX) == iter as u64,
        spec_reg64(s0, REG_RSI) == (r8_ptr + (iter * 32) as u64) as u64,
        spec_mem_range_rws(s0, states_ptr, 800),
        spec_mem_range_readable(s0, r8_ptr, 800),
        (r8_ptr as nat) + 800 < p64(),
        spec_ranges_disjoint(states_ptr, 800, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] out_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == out_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, 8) == Some(s8),
        s8.regs == s0.regs, s8.ymm.len() == 512,
        spec_perms_eq(s0, s8),
        s8.rip == code_base.wrapping_add(0x0cceu64),
        forall|a: u64|
            !(((states_ptr as int) + (iter as int) * 8) as nat <= (a as nat) && (a as nat) < (((states_ptr as int) + (iter as int) * 8) as nat) + 8)
            && !(((states_ptr as int) + 200 + (iter as int) * 8) as nat <= (a as nat) && (a as nat) < (((states_ptr as int) + 200 + (iter as int) * 8) as nat) + 8)
            && !(((states_ptr as int) + 400 + (iter as int) * 8) as nat <= (a as nat) && (a as nat) < (((states_ptr as int) + 400 + (iter as int) * 8) as nat) + 8)
            && !(((states_ptr as int) + 600 + (iter as int) * 8) as nat <= (a as nat) && (a as nat) < (((states_ptr as int) + 600 + (iter as int) * 8) as nat) + 8)
            ==> #[trigger] s8.mem[a] == s0.mem[a],
        forall|l: int| 0 <= l < 4 ==> #[trigger] spec_read_u64_mem(s8.mem, ((states_ptr as int) + l * 200 + (iter as int) * 8) as u64) == out_state[l][iter as int],
{
    let w = iter as int;
    let s2 = lemma_keccak_store_pair(code, code_base, exts, idx, s0, states_ptr, r8_ptr, out_state, iter, 0);
    lemma_read_u64_mem_eq_outside(s0.mem, s2.mem, ((states_ptr as int) + w * 8) as u64, 8, ((r8_ptr as int) + w * 32 + 8) as u64);
    let s4 = lemma_keccak_store_pair(code, code_base, exts, idx + 2, s2, states_ptr, r8_ptr, out_state, iter, 1);
    lemma_exec_seq(code, code_base, exts, idx, s0, s2, s4, 2, 2);
    lemma_read_u64_mem_eq_outside(s2.mem, s4.mem, ((states_ptr as int) + 200 + w * 8) as u64, 8, ((r8_ptr as int) + w * 32 + 16) as u64);
    lemma_read_u64_mem_eq_outside(s0.mem, s2.mem, ((states_ptr as int) + w * 8) as u64, 8, ((r8_ptr as int) + w * 32 + 16) as u64);
    let s6 = lemma_keccak_store_pair(code, code_base, exts, idx + 4, s4, states_ptr, r8_ptr, out_state, iter, 2);
    lemma_exec_seq(code, code_base, exts, idx, s0, s4, s6, 4, 2);
    lemma_read_u64_mem_eq_outside(s4.mem, s6.mem, ((states_ptr as int) + 400 + w * 8) as u64, 8, ((r8_ptr as int) + w * 32 + 24) as u64);
    lemma_read_u64_mem_eq_outside(s2.mem, s4.mem, ((states_ptr as int) + 200 + w * 8) as u64, 8, ((r8_ptr as int) + w * 32 + 24) as u64);
    lemma_read_u64_mem_eq_outside(s0.mem, s2.mem, ((states_ptr as int) + w * 8) as u64, 8, ((r8_ptr as int) + w * 32 + 24) as u64);
    let s8 = lemma_keccak_store_pair(code, code_base, exts, idx + 6, s6, states_ptr, r8_ptr, out_state, iter, 3);
    lemma_exec_seq(code, code_base, exts, idx, s0, s6, s8, 6, 2);

    assert forall|a: u64|
        !(((states_ptr as int) + w * 8) as nat <= (a as nat) && (a as nat) < (((states_ptr as int) + w * 8) as nat) + 8)
        && !(((states_ptr as int) + 200 + w * 8) as nat <= (a as nat) && (a as nat) < (((states_ptr as int) + 200 + w * 8) as nat) + 8)
        && !(((states_ptr as int) + 400 + w * 8) as nat <= (a as nat) && (a as nat) < (((states_ptr as int) + 400 + w * 8) as nat) + 8)
        && !(((states_ptr as int) + 600 + w * 8) as nat <= (a as nat) && (a as nat) < (((states_ptr as int) + 600 + w * 8) as nat) + 8)
        implies #[trigger] s8.mem[a] == s0.mem[a] by {
        assert(s8.mem[a] == s6.mem[a] && s6.mem[a] == s4.mem[a] && s4.mem[a] == s2.mem[a] && s2.mem[a] == s0.mem[a]);
    };
    assert forall|l: int| 0 <= l < 4
        implies #[trigger] spec_read_u64_mem(s8.mem, ((states_ptr as int) + l * 200 + w * 8) as u64) == out_state[l][w] by {
        let a = ((states_ptr as int) + l * 200 + w * 8) as u64;
        if l == 0 {
            lemma_read_u64_mem_eq_outside(s2.mem, s4.mem, ((states_ptr as int) + 200 + w * 8) as u64, 8, a);
            lemma_read_u64_mem_eq_outside(s4.mem, s6.mem, ((states_ptr as int) + 400 + w * 8) as u64, 8, a);
            lemma_read_u64_mem_eq_outside(s6.mem, s8.mem, ((states_ptr as int) + 600 + w * 8) as u64, 8, a);
        } else if l == 1 {
            lemma_read_u64_mem_eq_outside(s4.mem, s6.mem, ((states_ptr as int) + 400 + w * 8) as u64, 8, a);
            lemma_read_u64_mem_eq_outside(s6.mem, s8.mem, ((states_ptr as int) + 600 + w * 8) as u64, 8, a);
        } else if l == 2 {
            lemma_read_u64_mem_eq_outside(s6.mem, s8.mem, ((states_ptr as int) + 600 + w * 8) as u64, 8, a);
        }
    };
    s8
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_store_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, states_ptr: u64, r8_ptr: u64, out_state: [Seq<u64>; 4], iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        iter < 25,
        idx + (25 - iter) * 12 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0c9bu64),
        spec_reg64(s0, REG_RCX) == states_ptr,
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RBX) == iter as u64,
        spec_reg64(s0, REG_RSI) == (r8_ptr + (iter * 32) as u64) as u64,
        spec_mem_range_rws(s0, states_ptr, 800),
        spec_mem_range_readable(s0, r8_ptr, 800),
        (r8_ptr as nat) + 800 < p64(),
        spec_ranges_disjoint(states_ptr, 800, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] out_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s0.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64) == out_state[l][w],
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < (iter as int) ==> #[trigger] spec_read_u64_mem(s0.mem, ((states_ptr as int) + l * 200 + w * 8) as u64) == out_state[l][w],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((25 - iter) * 12) as nat) == Some(s_out),
        s_out.regs.len() == 128, s_out.ymm.len() == 512,
        spec_perms_eq(s0, s_out),
        s_out.rip == code_base.wrapping_add(0x0cdbu64),
        forall|r: u8| r < 16u8 && r != REG_RBX && r != REG_RSI ==> spec_reg64(s_out, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s_out.mem, states_ptr, 800),
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25 ==> #[trigger] spec_read_u64_mem(s_out.mem, ((states_ptr as int) + l * 200 + w * 8) as u64) == out_state[l][w],
    decreases 25 - iter,
{
    assert(code.len() == 3417 && code.subrange(0x0cce, 0x0cdb) =~= seq![
        0x48u8, 0x83u8, 0xc6u8, 0x20u8, 0x48u8, 0xffu8, 0xc3u8, 0x48u8, 0x83u8, 0xfbu8, 0x19u8, 0x72u8, 0xc0u8,
    ]) by { reveal(spec_keccak_code); };
    let w = iter as int;
    let s8 = lemma_keccak_store_4lanes(code, code_base, exts, idx, s0, states_ptr, r8_ptr, out_state, iter);

    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0cce, s8.rip, 0u8, AluOp::Add, REG_RSI, 32u8);
    assert(spec_sign_extend(32u64, Width::W8, Width::W64) == 32u64) by (bit_vector);
    assert(spec_reg64(s8, REG_RSI) == (r8_ptr + (iter * 32) as u64) as u64);
    let s9 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 8) as int], s8, 4usize, AluOp::Add, Width::W64, true, REG_RSI, Operand::Imm(32u64), 32u64, None);
    assert(spec_reg64(s9, REG_RSI) == (r8_ptr + ((iter + 1) * 32) as u64) as u64) by {
        let _a = spec_reg64(s8, REG_RSI);
        assert((spec_reg64(s9, REG_RSI) as nat) + b2n(s9.flags.cf) * p64() == (_a as nat) + 32);
        assert(p64() == 0x1_0000_0000_0000_0000nat);
        assert((r8_ptr as nat) + 800 < p64());
        assert((_a as nat) == (r8_ptr as nat) + iter * 32);
        assert((_a as nat) + 32 == (r8_ptr as nat) + (iter + 1) * 32);
        assert((_a as nat) + 32 < p64());
        assert(!s9.flags.cf && (spec_reg64(s9, REG_RSI) as nat) == (r8_ptr as nat) + (iter + 1) * 32);
    };
    assert(spec_reg64(s9, REG_RBX) == iter as u64 && spec_reg64(s9, REG_RCX) == states_ptr && spec_reg64(s9, REG_R8) == r8_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s8, s9, 8);
    lemma_decode_inc_r64(code, 0x0cd2, s9.rip, REG_RBX);
    let s10 = lemma_step_inc_r64(code, code_base, exts[(idx + 9) as int], s9, 3usize, REG_RBX);
    lemma_read_write_reg64_same(s9.regs, REG_RBX, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s9.regs, REG_RBX, REG_RSI, Width::W64, true, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s9.regs, REG_RBX, REG_RCX, Width::W64, true, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
    lemma_read_write_reg64_diff(s9.regs, REG_RBX, REG_R8, Width::W64, true, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
    assert(spec_reg64(s10, REG_RBX) == (iter + 1) as u64
        && spec_reg64(s10, REG_RSI) == spec_reg64(s9, REG_RSI)
        && spec_reg64(s10, REG_RCX) == states_ptr && spec_reg64(s10, REG_R8) == r8_ptr);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s9, s10, 9);
    lemma_decode_alu_ri64_s8(code, 0x0cd5, s10.rip, 7u8, AluOp::Cmp, REG_RBX, 25u8);
    assert(spec_sign_extend(25u64, Width::W8, Width::W64) == 25u64 && (25u64 & 0xffff_ffff_ffff_ffffu64) == 25u64) by (bit_vector);
    let s11 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 10) as int], s10, 4usize, AluOp::Cmp, Width::W64, true, REG_RBX, Operand::Imm(25u64), 25u64);
    assert(s11.flags.cf == (spec_reg64(s10, REG_RBX) < 25u64)) by {
        reveal(spec_compute_alu);
        let a = spec_reg64(s10, REG_RBX);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a && (25u64 & 0xffff_ffff_ffff_ffffu64) == 25u64) by (bit_vector);
    };
    assert(s11.flags.cf == (iter < 24));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s10, s11, 10);
    lemma_decode_jb_rel8(code, 0x0cd9, s11.rip, 0xc0u8);
    assert(spec_sext_u8_to_u64(0xc0u8) == 0xffff_ffff_ffff_ffc0u64) by (bit_vector);
    assert(s11.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ffc0u64) == code_base.wrapping_add(0x0c9bu64));
    let s12 = lemma_step_jb(code, code_base, exts[(idx + 11) as int], s11, 2usize, code_base.wrapping_add(0x0c9bu64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s11, s12, 11);

    assert forall|r: u8| r < 16u8 && r != REG_RBX && r != REG_RSI implies spec_reg64(s12, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s12, r) == spec_reg64(s11, r) && spec_reg64(s11, r) == spec_reg64(s10, r));
        lemma_read_write_reg64_diff(s9.regs, REG_RBX, r, Width::W64, true, spec_reg64(s9, REG_RBX).wrapping_add(1u64));
        assert(spec_reg64(s9, r) == spec_reg64(s8, r) && s8.regs == s0.regs);
    };
    assert(spec_mem_eq_outside(s0.mem, s12.mem, states_ptr, 800));
    assert forall|l: int, ww: int| 0 <= l < 4 && 0 <= ww < 25
        implies #[trigger] spec_read_u64_mem(s12.mem, ((r8_ptr as int) + ww * 32 + l * 8) as u64) == out_state[l][ww] by {
        lemma_read_u64_mem_eq_outside(s0.mem, s12.mem, states_ptr, 800, ((r8_ptr as int) + ww * 32 + l * 8) as u64);
    };
    assert forall|l: int, ww: int| 0 <= l < 4 && 0 <= ww < (iter as int) + 1
        implies #[trigger] spec_read_u64_mem(s12.mem, ((states_ptr as int) + l * 200 + ww * 8) as u64) == out_state[l][ww] by {
        let a = ((states_ptr as int) + l * 200 + ww * 8) as u64;
        assert(s12.mem == s8.mem);
        if ww < w {
            assert(s8.mem[a] == s0.mem[a] && s8.mem[(a + 1) as u64] == s0.mem[(a + 1) as u64]
                && s8.mem[(a + 2) as u64] == s0.mem[(a + 2) as u64] && s8.mem[(a + 3) as u64] == s0.mem[(a + 3) as u64]
                && s8.mem[(a + 4) as u64] == s0.mem[(a + 4) as u64] && s8.mem[(a + 5) as u64] == s0.mem[(a + 5) as u64]
                && s8.mem[(a + 6) as u64] == s0.mem[(a + 6) as u64] && s8.mem[(a + 7) as u64] == s0.mem[(a + 7) as u64]);
            assert(spec_read_u64_mem(s12.mem, a) == spec_read_u64_mem(s0.mem, a));
        } else {
            assert(ww == w);
            assert(spec_read_u64_mem(s8.mem, ((states_ptr as int) + l * 200 + w * 8) as u64) == out_state[l][w]);
        }
    };
    if iter == 24 {
        s12
    } else {
        let s_end = lemma_keccak_store_loop(code, code_base, exts, idx + 12, s12, states_ptr, r8_ptr, out_state, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s12, s_end, 12, ((24 - iter) * 12) as nat);
        s_end
    }
}

/// Scrub loop (`200 * 4 = 800` steps, `0x0ce0..0x0cf1`): zero all `1,600` bytes of `ws`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_scrub_loop(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, r8_ptr: u64, iter: nat,
) -> (s_out: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        iter < 200,
        idx + (200 - iter) * 4 <= exts.len(),
        s0.regs.len() == 128, s0.ymm.len() == 512,
        s0.rip == code_base.wrapping_add(0x0ce0u64),
        spec_reg64(s0, REG_R8) == r8_ptr,
        spec_reg64(s0, REG_RAX) == 0u64,
        spec_reg64(s0, REG_RBX) == (iter * 8) as u64,
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_mem_zeroed(s0.mem, r8_ptr, iter * 8),
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s0, ((200 - iter) * 4) as nat) == Some(s_out),
        s_out.regs.len() == 128, s_out.ymm == s0.ymm,
        spec_perms_eq(s0, s_out),
        s_out.rip == code_base.wrapping_add(0x0cf1u64),
        forall|r: u8| r < 16u8 && r != REG_RBX ==> spec_reg64(s_out, r) == spec_reg64(s0, r),
        spec_mem_eq_outside(s0.mem, s_out.mem, r8_ptr, 1600),
        spec_mem_zeroed(s_out.mem, r8_ptr, 1600),
    decreases 200 - iter,
{
    assert(code.len() == 3417 && code.subrange(0x0ce0, 0x0cf1) =~= seq![
        0x49u8, 0x89u8, 0x04u8, 0x18u8, 0x48u8, 0x83u8, 0xc3u8, 0x08u8, 0x48u8, 0x81u8, 0xfbu8, 0x40u8, 0x06u8, 0x00u8, 0x00u8, 0x72u8,
        0xefu8,
    ]) by {
        reveal(spec_keccak_code);
    };
    let ea = (r8_ptr + (iter * 8) as u64) as u64;
    lemma_decode_mov_mr64_sib(code, 0x0ce0, s0.rip, REG_R8, REG_RBX, REG_RAX);
    lemma_eval_addr_r8_rbx1(s0, s0.rip.wrapping_add(4u64));
    lemma_mem_range_writable_subrange(s0, r8_ptr, 1600, ea, 8);
    let s1 = lemma_step_mov_mr64(code, code_base, exts[idx as int], s0, 4usize, MemAddr { base: Some(REG_R8), index: Some((REG_RBX, 1u8)), disp: 0i64, rip_rel: false }, ea, REG_RAX);
    lemma_exec_one(code, code_base, exts, idx, s0, s1);

    assert((0u8 & 7u8) == 0u8 && (7u8 & 7u8) == 7u8) by (bit_vector);
    lemma_decode_alu_ri64_s8(code, 0x0ce4, s1.rip, 0u8, AluOp::Add, REG_RBX, 8u8);
    assert(spec_sign_extend(8u64, Width::W8, Width::W64) == 8u64) by (bit_vector);
    let s2 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 1) as int], s1, 4usize, AluOp::Add, Width::W64, true, REG_RBX, Operand::Imm(8u64), 8u64, None);
    assert(spec_reg64(s2, REG_RBX) == ((iter + 1) * 8) as u64);
    assert(spec_reg64(s2, REG_R8) == r8_ptr && spec_reg64(s2, REG_RAX) == 0u64);
    lemma_exec_snoc(code, code_base, exts, idx, s0, s1, s2, 1);

    assert(0x40u8 == (0x0640u32 & 0xffu32) as u8 && 0x06u8 == ((0x0640u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x0640u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x0640u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0ce8, s2.rip, REG_RBX, 7u8, 0x0640u32);
    assert(spec_sext_u32_to_u64(0x0640u32) == 0x0640u64) by (bit_vector);
    assert((0x0640u64 & 0xffff_ffff_ffff_ffffu64) == 0x0640u64) by (bit_vector);
    let s3 = lemma_step_cmp_test_reg(code, code_base, exts[(idx + 2) as int], s2, 7usize, AluOp::Cmp, Width::W64, true, REG_RBX, Operand::Imm(0x0640u64), 0x0640u64);
    assert(s3.flags.cf == (spec_reg64(s2, REG_RBX) < 0x0640u64)) by {
        reveal(spec_compute_alu);
        let a = spec_reg64(s2, REG_RBX);
        assert((a & 0xffff_ffff_ffff_ffffu64) == a && (0x0640u64 & 0xffff_ffff_ffff_ffffu64) == 0x0640u64) by (bit_vector);
    };
    assert(s3.flags.cf == (iter < 199));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s2, s3, 2);

    lemma_decode_jb_rel8(code, 0x0cef, s3.rip, 0xefu8);
    assert(spec_sext_u8_to_u64(0xefu8) == 0xffff_ffff_ffff_ffefu64) by (bit_vector);
    assert(s3.rip.wrapping_add(2u64).wrapping_add(0xffff_ffff_ffff_ffefu64) == code_base.wrapping_add(0x0ce0u64));
    let s4 = lemma_step_jb(code, code_base, exts[(idx + 3) as int], s3, 2usize, code_base.wrapping_add(0x0ce0u64));
    lemma_exec_snoc(code, code_base, exts, idx, s0, s3, s4, 3);

    assert forall|r: u8| r < 16u8 && r != REG_RBX implies spec_reg64(s4, r) == spec_reg64(s0, r) by {
        assert(spec_reg64(s4, r) == spec_reg64(s3, r) && spec_reg64(s3, r) == spec_reg64(s2, r));
        assert(spec_reg64(s2, r) == spec_reg64(s1, r) && spec_reg64(s1, r) == spec_reg64(s0, r));
    };
    assert forall|k: nat| k < (iter + 1) * 8 implies #[trigger] s4.mem[((r8_ptr as nat) + k) as u64] == 0u8 by {
        if k >= iter * 8 {
            lemma_extract_byte_zero((k - iter * 8) as int);
        }
    }
    if iter == 199 {
        s4
    } else {
        let s_end = lemma_keccak_scrub_loop(code, code_base, exts, idx + 4, s4, r8_ptr, iter + 1);
        lemma_exec_seq(code, code_base, exts, idx, s0, s4, s_end, 4, ((199 - iter) * 4) as nat);
        s_end
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_prologue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, s0: SpecConcreteState, ret_addr: u64,
) -> (s14: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        exts.len() >= 14,
        spec_win64_entry(s0, code_base, ret_addr, 184),
        spec_mem_range_no_sink(s0, ((spec_reg64(s0, REG_RSP) as nat) - 184) as u64, 184),
    ensures
        spec_exec_n_from(code, code_base, exts, 0, s0, 14) == Some(s14),
        s14.regs.len() == 128 && s14.ymm.len() == 512,
        s14.rip == code_base.wrapping_add(0x004cu64),
        spec_perms_eq(s0, s14),
        spec_reg64(s14, REG_RCX) == spec_reg64(s0, REG_RCX),
        spec_reg64(s14, REG_RDX) == spec_reg64(s0, REG_RDX),
        spec_reg64(s14, REG_R8) == spec_reg64(s0, REG_R8),
        spec_reg64(s14, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_sub(184u64),
        spec_reg64(s14, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s14, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s14, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s14, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s14, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mem_eq_outside(s0.mem, s14.mem, spec_reg64(s0, REG_RSP).wrapping_sub(184u64), 184),
        spec_read_u64_mem(s14.mem, (spec_reg64(s0, REG_RSP) - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s14.mem, (spec_reg64(s0, REG_RSP) - 16) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s14.mem, (spec_reg64(s0, REG_RSP) - 24) as u64) == spec_reg64(s0, REG_R12),
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s14.mem[((spec_reg64(s0, REG_RSP).wrapping_sub(184u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(184u64);
    assert(code.len() == 3417) by { reveal(spec_keccak_code); };
    assert(code.subrange(0x0000, 0x000b) =~= seq![
        0x53u8, 0x56u8, 0x41u8, 0x54u8, 0x48u8, 0x81u8, 0xecu8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8,
    ]) by { reveal(spec_keccak_code); };
    lemma_decode_push_r64(code, 0x0000, s0.rip, REG_RBX);
    lemma_mem_range_writable_subrange(s0, rsp_save, 184, (rsp0 - 8) as u64, 8);
    let s1 = lemma_step_push_reg(code, code_base, exts[0], s0, 1usize, REG_RBX);
    lemma_exec_one(code, code_base, exts, 0, s0, s1);
    lemma_decode_push_r64(code, 0x0001, s1.rip, REG_RSI);
    lemma_mem_range_writable_subrange(s1, rsp_save, 184, (rsp0 - 16) as u64, 8);
    let s2 = lemma_step_push_reg(code, code_base, exts[1], s1, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s1, s2, 1);
    lemma_decode_push_r64(code, 0x0002, s2.rip, REG_R12);
    lemma_mem_range_writable_subrange(s2, rsp_save, 184, (rsp0 - 24) as u64, 8);
    let s3 = lemma_step_push_reg(code, code_base, exts[2], s2, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s2, s3, 2);
    assert((5u8 & 7u8) == 5u8 && (0u8 & 7u8) == 0u8) by (bit_vector);
    assert(0xa0u8 == (0x00a0u32 & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x00a0u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x00a0u32) == 0x00a0u64) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0004, s3.rip, REG_RSP, 5u8, 0x00a0u32);
    let s4 = lemma_step_alu_reg_dst(code, code_base, exts[3], s3, 7usize, AluOp::Sub, Width::W64, true, REG_RSP, Operand::Imm(0x00a0u64), 0x00a0u64, None);
    lemma_exec_snoc(code, code_base, exts, 0, s0, s3, s4, 3);
    assert(code.subrange(0x000b, 0x004c) =~= seq![
        0xc5u8, 0xfau8, 0x7fu8, 0x34u8, 0x24u8,
        0xc5u8, 0xfau8, 0x7fu8, 0x7cu8, 0x24u8, 0x10u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x44u8, 0x24u8, 0x20u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x4cu8, 0x24u8, 0x30u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x54u8, 0x24u8, 0x40u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x5cu8, 0x24u8, 0x50u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x64u8, 0x24u8, 0x60u8,
        0xc5u8, 0x7au8, 0x7fu8, 0x6cu8, 0x24u8, 0x70u8,
        0xc5u8, 0x7au8, 0x7fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0x7au8, 0x7fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8,
    ]) by { reveal(spec_keccak_code); };
    lemma_mem_range_rws_subrange(s4, rsp_save, 184, rsp_save, 160);
    let s14 = lemma_save_xmm6_15(code, code_base, exts, 4, s4, 0x000b);
    lemma_exec_seq(code, code_base, exts, 0, s0, s4, s14, 4, 10);
    assert(spec_mem_eq_outside(s0.mem, s14.mem, rsp_save, 184)) by {
        assert forall|a: u64| !((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 184)
            implies #[trigger] s14.mem[a] == s0.mem[a] by {
            assert(s14.mem[a] == s4.mem[a] && s4.mem[a] == s3.mem[a] && s3.mem[a] == s2.mem[a] && s2.mem[a] == s1.mem[a] && s1.mem[a] == s0.mem[a]);
        }
    };
    assert(spec_read_u64_mem(s14.mem, (rsp0 - 8) as u64) == spec_reg64(s0, REG_RBX)) by {
        lemma_read_write_mem64_same(s0.mem, (rsp0 - 8) as u64, spec_reg64(s0, REG_RBX));
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s14.mem[((rsp0 - 8) + k) as u64] == s1.mem[((rsp0 - 8) + k) as u64] by {
            let a = ((rsp0 - 8) + k) as u64;
            assert(s14.mem[a] == s4.mem[a] && s4.mem[a] == s3.mem[a] && s3.mem[a] == s2.mem[a] && s2.mem[a] == s1.mem[a]);
        }
    };
    assert(spec_read_u64_mem(s14.mem, (rsp0 - 16) as u64) == spec_reg64(s0, REG_RSI)) by {
        lemma_read_write_mem64_same(s1.mem, (rsp0 - 16) as u64, spec_reg64(s1, REG_RSI));
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s14.mem[((rsp0 - 16) + k) as u64] == s2.mem[((rsp0 - 16) + k) as u64] by {
            let a = ((rsp0 - 16) + k) as u64;
            assert(s14.mem[a] == s4.mem[a] && s4.mem[a] == s3.mem[a] && s3.mem[a] == s2.mem[a]);
        }
    };
    assert(spec_read_u64_mem(s14.mem, (rsp0 - 24) as u64) == spec_reg64(s0, REG_R12)) by {
        lemma_read_write_mem64_same(s2.mem, (rsp0 - 24) as u64, spec_reg64(s2, REG_R12));
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s14.mem[((rsp0 - 24) + k) as u64] == s3.mem[((rsp0 - 24) + k) as u64] by {
            let a = ((rsp0 - 24) + k) as u64;
            assert(s14.mem[a] == s4.mem[a] && s4.mem[a] == s3.mem[a]);
        }
    };
    s14
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_epilogue(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>, idx: nat,
    s0: SpecConcreteState, s_sc: SpecConcreteState, ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        idx + 22 <= exts.len(),
        s0.regs.len() == 128 && s0.ymm.len() == 512,
        s_sc.regs.len() == 128 && s_sc.ymm.len() == 512,
        s_sc.rip == code_base.wrapping_add(0x0cf1u64),
        (spec_reg64(s0, REG_RSP) as nat) >= 184,
        (spec_reg64(s0, REG_RSP) as nat) + 8 <= (u64::MAX as nat) + 1,
        spec_reg64(s_sc, REG_RSP) == spec_reg64(s0, REG_RSP).wrapping_sub(184u64),
        spec_reg64(s_sc, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_sc, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s_sc, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s_sc, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_sc, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mem_range_rws(s0, spec_reg64(s0, REG_RSP).wrapping_sub(184u64), 184),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RSP), 8),
        spec_read_u64_mem(s0.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        spec_perms_eq(s0, s_sc),
        spec_read_u64_mem(s_sc.mem, (spec_reg64(s0, REG_RSP) - 8) as u64) == spec_reg64(s0, REG_RBX),
        spec_read_u64_mem(s_sc.mem, (spec_reg64(s0, REG_RSP) - 16) as u64) == spec_reg64(s0, REG_RSI),
        spec_read_u64_mem(s_sc.mem, (spec_reg64(s0, REG_RSP) - 24) as u64) == spec_reg64(s0, REG_R12),
        spec_read_u64_mem(s_sc.mem, spec_reg64(s0, REG_RSP)) == ret_addr,
        forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 ==> #[trigger] s_sc.mem[((spec_reg64(s0, REG_RSP).wrapping_sub(184u64) as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k],
    ensures
        spec_exec_n_from(code, code_base, exts, idx, s_sc, 22) == Some(s_end),
        s_end.rip == ret_addr,
        s_end.mem == s_sc.mem,
        win64_callee_saved_gprs_eq(s0, s_end),
        win64_callee_saved_xmm_eq(s0, s_end),
        ymm_zero_residue(s_end),
        spec_perms_eq(s0, s_end),
{
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(184u64);
    assert(code.len() == 3417) by { reveal(spec_keccak_code); };
    assert(code.subrange(0x0cf1, 0x0d4d) =~= seq![
        0xc5u8, 0xfau8, 0x6fu8, 0x34u8, 0x24u8,
        0xc5u8, 0xfau8, 0x6fu8, 0x7cu8, 0x24u8, 0x10u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x44u8, 0x24u8, 0x20u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x4cu8, 0x24u8, 0x30u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x54u8, 0x24u8, 0x40u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x5cu8, 0x24u8, 0x50u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x64u8, 0x24u8, 0x60u8,
        0xc5u8, 0x7au8, 0x6fu8, 0x6cu8, 0x24u8, 0x70u8,
        0xc5u8, 0x7au8, 0x6fu8, 0xb4u8, 0x24u8, 0x80u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0x7au8, 0x6fu8, 0xbcu8, 0x24u8, 0x90u8, 0x00u8, 0x00u8, 0x00u8,
        0xc5u8, 0xf9u8, 0xefu8, 0xc0u8,
        0xc5u8, 0xf1u8, 0xefu8, 0xc9u8,
        0xc5u8, 0xe9u8, 0xefu8, 0xd2u8,
        0xc5u8, 0xe1u8, 0xefu8, 0xdbu8,
        0xc5u8, 0xd9u8, 0xefu8, 0xe4u8,
        0xc5u8, 0xd1u8, 0xefu8, 0xedu8,
        0xc5u8, 0xf8u8, 0x77u8,
    ]) by { reveal(spec_keccak_code); };
    lemma_mem_range_readable_subrange(s_sc, rsp_save, 184, rsp_save, 160);
    let s_rest = lemma_restore_scrub_vzeroupper(code, code_base, exts, idx, s_sc, 0x0cf1, s0);
    assert(code.subrange(0x0d4d, 0x0d59) =~= seq![
        0x48u8, 0x81u8, 0xc4u8, 0xa0u8, 0x00u8, 0x00u8, 0x00u8, 0x41u8, 0x5cu8, 0x5eu8, 0x5bu8, 0xc3u8,
    ]) by { reveal(spec_keccak_code); };
    assert(0xa0u8 == (0x00a0u32 & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 8u32) & 0xffu32) as u8
        && 0x00u8 == ((0x00a0u32 >> 16u32) & 0xffu32) as u8 && 0x00u8 == ((0x00a0u32 >> 24u32) & 0xffu32) as u8) by (bit_vector);
    assert(spec_sext_u32_to_u64(0x00a0u32) == 0x00a0u64) by (bit_vector);
    assert((0u8 & 7u8) == 0u8) by (bit_vector);
    lemma_decode_alu_r64_imm32(code, 0x0d4d, s_rest.rip, REG_RSP, 0u8, 0x00a0u32);
    let s_e1 = lemma_step_alu_reg_dst(code, code_base, exts[(idx + 17) as int], s_rest, 7usize, AluOp::Add, Width::W64, true, REG_RSP, Operand::Imm(0x00a0u64), 0x00a0u64, None);
    lemma_exec_snoc(code, code_base, exts, idx, s_sc, s_rest, s_e1, 17);
    lemma_decode_pop_r64(code, 0x0d54, s_e1.rip, REG_R12);
    lemma_mem_range_readable_subrange(s_e1, rsp_save, 184, (rsp0 - 24) as u64, 8);
    let s_e2 = lemma_step_pop_reg(code, code_base, exts[(idx + 18) as int], s_e1, 2usize, REG_R12);
    lemma_exec_snoc(code, code_base, exts, idx, s_sc, s_e1, s_e2, 18);
    lemma_decode_pop_r64(code, 0x0d56, s_e2.rip, REG_RSI);
    lemma_mem_range_readable_subrange(s_e2, rsp_save, 184, (rsp0 - 16) as u64, 8);
    let s_e3 = lemma_step_pop_reg(code, code_base, exts[(idx + 19) as int], s_e2, 1usize, REG_RSI);
    lemma_exec_snoc(code, code_base, exts, idx, s_sc, s_e2, s_e3, 19);
    lemma_decode_pop_r64(code, 0x0d57, s_e3.rip, REG_RBX);
    lemma_mem_range_readable_subrange(s_e3, rsp_save, 184, (rsp0 - 8) as u64, 8);
    let s_e4 = lemma_step_pop_reg(code, code_base, exts[(idx + 20) as int], s_e3, 1usize, REG_RBX);
    lemma_exec_snoc(code, code_base, exts, idx, s_sc, s_e3, s_e4, 20);
    lemma_decode_ret(code, 0x0d58, s_e4.rip);
    let s_end = lemma_step_ret(code, code_base, exts[(idx + 21) as int], s_e4, 1usize);
    lemma_exec_snoc(code, code_base, exts, idx, s_sc, s_e4, s_end, 21);
    s_end
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_run_load_rounds(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, s14: SpecConcreteState,
    states_ptr: u64, rc_ptr: u64, r8_ptr: u64, rsp_save: u64,
    in_state: [Seq<u64>; 4],
) -> (s_rnd: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        exts.len() >= 6209,
        s14.regs.len() == 128 && s14.ymm.len() == 512,
        s14.rip == code_base.wrapping_add(0x004cu64),
        spec_perms_eq(s0, s14),
        spec_reg64(s14, REG_RCX) == states_ptr,
        spec_reg64(s14, REG_RDX) == rc_ptr,
        spec_reg64(s14, REG_R8) == r8_ptr,
        spec_reg64(s14, REG_RSP) == rsp_save,
        spec_reg64(s14, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s14, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s14, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s14, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s14, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mem_range_rws(s0, states_ptr, 800),
        spec_mem_range_readable(s0, rc_ptr, 192),
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_ranges_disjoint(states_ptr, 800, r8_ptr, 1600),
        spec_ranges_disjoint(r8_ptr, 1600, rc_ptr, 192),
        spec_ranges_disjoint(states_ptr, 800, rc_ptr, 192),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]) == spec_read_keccak_state_25(s0.mem, ((states_ptr as int) + l * 200) as u64),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]) == spec_read_keccak_state_25(s14.mem, ((states_ptr as int) + l * 200) as u64),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s14.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j],
    ensures
        spec_exec_n_from(code, code_base, exts, 14, s14, 6195) == Some(s_rnd),
        s_rnd.regs.len() == 128 && s_rnd.ymm.len() == 512,
        s_rnd.rip == code_base.wrapping_add(0x0c95u64),
        spec_perms_eq(s0, s_rnd),
        spec_reg64(s_rnd, REG_RCX) == states_ptr,
        spec_reg64(s_rnd, REG_RDX) == rc_ptr,
        spec_reg64(s_rnd, REG_R8) == r8_ptr,
        spec_reg64(s_rnd, REG_RSP) == rsp_save,
        spec_reg64(s_rnd, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_rnd, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s_rnd, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s_rnd, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_rnd, REG_R15) == spec_reg64(s0, REG_R15),
        forall|a: u64|
            !((r8_ptr as nat) <= (a as nat) && (a as nat) < (r8_ptr as nat) + 1600)
                ==> #[trigger] s_rnd.mem[a] == s14.mem[a],
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25
            ==> #[trigger] spec_read_u64_mem(s_rnd.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64)
                == spec_keccak_f1600(in_state[l])[w],
{
    assert(code.len() == 3417) by { reveal(spec_keccak_code); };
    assert(code.subrange(0x004c, 0x0052) =~= seq![0x48u8, 0x31u8, 0xdbu8, 0x4cu8, 0x89u8, 0xc6u8]) by { reveal(spec_keccak_code); };
    assert(code.subrange(0x0092, 0x0095) =~= seq![0x4du8, 0x31u8, 0xe4u8]) by { reveal(spec_keccak_code); };
    lemma_decode_alu_rr64(code, 0x004c, s14.rip, 0x31u8, AluOp::Xor, REG_RBX, REG_RBX);
    let s15 = lemma_step_alu_reg_dst(code, code_base, exts[14], s14, 3usize, AluOp::Xor, Width::W64, true, REG_RBX, Operand::Reg(REG_RBX), spec_reg64(s14, REG_RBX), None);
    lemma_exec_one(code, code_base, exts, 14, s14, s15);
    lemma_decode_mov_rr64(code, 0x004f, s15.rip, REG_RSI, REG_R8);
    let s16 = lemma_step_mov_rr64(code, code_base, exts[15], s15, 3usize, REG_RSI, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 14, s14, s15, s16, 1);
    let s_ld = lemma_keccak_load_loop(code, code_base, exts, 16, s16, states_ptr, r8_ptr, in_state, 0);
    lemma_exec_seq(code, code_base, exts, 14, s14, s16, s_ld, 2, 300);

    lemma_decode_alu_rr64(code, 0x0092, s_ld.rip, 0x31u8, AluOp::Xor, REG_R12, REG_R12);
    let s_r0 = lemma_step_alu_reg_dst(code, code_base, exts[316], s_ld, 3usize, AluOp::Xor, Width::W64, true, REG_R12, Operand::Reg(REG_R12), spec_reg64(s_ld, REG_R12), None);
    lemma_exec_snoc(code, code_base, exts, 14, s14, s_ld, s_r0, 302);
    assert forall|j: int| 0 <= j < 24 implies #[trigger] spec_read_u64_mem(s_r0.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j] by {
        lemma_mem_read_u64_frame(s14.mem, s_r0.mem, r8_ptr, 1600, (rc_ptr + (j * 8) as u64) as u64);
    };
    assert forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25
        implies #[trigger] spec_read_u64_mem(s_r0.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64)
            == spec_keccak_rounds(in_state[l], 0)[w] by {
        lemma_keccak_rounds_zero_eq(in_state[l]);
    };
    let s_rnd = lemma_keccak_double_round_loop(code, code_base, exts, 317, s_r0, r8_ptr, rc_ptr, in_state, 0);
    lemma_exec_seq(code, code_base, exts, 14, s14, s_r0, s_rnd, 303, 5892);
    s_rnd
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keccak_run_store_scrub(
    code: Seq<u8>, code_base: u64, exts: Seq<ExtStepInput>,
    s0: SpecConcreteState, s_rnd: SpecConcreteState,
    states_ptr: u64, r8_ptr: u64, rsp_save: u64,
    in_state: [Seq<u64>; 4],
) -> (s_sc: SpecConcreteState)
    requires
        code == spec_keccak_code(),
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        exts.len() >= 7313,
        s_rnd.regs.len() == 128 && s_rnd.ymm.len() == 512,
        s_rnd.rip == code_base.wrapping_add(0x0c95u64),
        spec_perms_eq(s0, s_rnd),
        spec_reg64(s_rnd, REG_RCX) == states_ptr,
        spec_reg64(s_rnd, REG_R8) == r8_ptr,
        spec_reg64(s_rnd, REG_RSP) == rsp_save,
        spec_reg64(s_rnd, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_rnd, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s_rnd, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s_rnd, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_rnd, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mem_range_rws(s0, states_ptr, 800),
        spec_mem_range_rws(s0, r8_ptr, 1600),
        spec_ranges_disjoint(states_ptr, 800, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==> (#[trigger] in_state[l]).len() == 25,
        forall|l: int, w: int| 0 <= l < 4 && 0 <= w < 25
            ==> #[trigger] spec_read_u64_mem(s_rnd.mem, ((r8_ptr as int) + w * 32 + l * 8) as u64)
                == spec_keccak_f1600(in_state[l])[w],
    ensures
        spec_exec_n_from(code, code_base, exts, 6209, s_rnd, 1104) == Some(s_sc),
        s_sc.regs.len() == 128 && s_sc.ymm.len() == 512,
        s_sc.rip == code_base.wrapping_add(0x0cf1u64),
        spec_perms_eq(s0, s_sc),
        spec_reg64(s_sc, REG_RSP) == rsp_save,
        spec_reg64(s_sc, REG_RBP) == spec_reg64(s0, REG_RBP),
        spec_reg64(s_sc, REG_RDI) == spec_reg64(s0, REG_RDI),
        spec_reg64(s_sc, REG_R13) == spec_reg64(s0, REG_R13),
        spec_reg64(s_sc, REG_R14) == spec_reg64(s0, REG_R14),
        spec_reg64(s_sc, REG_R15) == spec_reg64(s0, REG_R15),
        spec_mem_zeroed(s_sc.mem, r8_ptr, 1600),
        forall|l: int| 0 <= l < 4 ==>
            #[trigger] spec_read_keccak_state_25(s_sc.mem, ((states_ptr as int) + l * 200) as u64)
                == spec_keccak_f1600(in_state[l]),
        forall|a: u64|
            !((states_ptr as nat) <= (a as nat) && (a as nat) < (states_ptr as nat) + 800)
            && !((r8_ptr as nat) <= (a as nat) && (a as nat) < (r8_ptr as nat) + 1600)
                ==> #[trigger] s_sc.mem[a] == s_rnd.mem[a],
{
    assert(code.len() == 3417) by { reveal(spec_keccak_code); };
    assert(code.subrange(0x0c95, 0x0c9bu64 as int) =~= seq![0x48u8, 0x31u8, 0xdbu8, 0x4cu8, 0x89u8, 0xc6u8]) by { reveal(spec_keccak_code); };
    assert(code.subrange(0x0cdb, 0x0ce0) =~= seq![0x31u8, 0xc0u8, 0x48u8, 0x31u8, 0xdbu8]) by { reveal(spec_keccak_code); };
    let out_state = [
        spec_keccak_f1600(in_state[0]),
        spec_keccak_f1600(in_state[1]),
        spec_keccak_f1600(in_state[2]),
        spec_keccak_f1600(in_state[3]),
    ];
    lemma_decode_alu_rr64(code, 0x0c95, s_rnd.rip, 0x31u8, AluOp::Xor, REG_RBX, REG_RBX);
    let s_st0 = lemma_step_alu_reg_dst(code, code_base, exts[6209], s_rnd, 3usize, AluOp::Xor, Width::W64, true, REG_RBX, Operand::Reg(REG_RBX), spec_reg64(s_rnd, REG_RBX), None);
    lemma_exec_one(code, code_base, exts, 6209, s_rnd, s_st0);
    lemma_decode_mov_rr64(code, 0x0c98, s_st0.rip, REG_RSI, REG_R8);
    let s_st1 = lemma_step_mov_rr64(code, code_base, exts[6210], s_st0, 3usize, REG_RSI, REG_R8);
    lemma_exec_snoc(code, code_base, exts, 6209, s_rnd, s_st0, s_st1, 1);
    assert forall|l: int| 0 <= l < 4 implies (#[trigger] out_state[l]).len() == 25 by {
        lemma_keccak_rounds_len(in_state[l], 24);
    };
    let s_st = lemma_keccak_store_loop(code, code_base, exts, 6211, s_st1, states_ptr, r8_ptr, out_state, 0);
    lemma_exec_seq(code, code_base, exts, 6209, s_rnd, s_st1, s_st, 2, 300);

    lemma_decode_xor_rr32(code, 0x0cdb, s_st.rip, REG_RAX, REG_RAX);
    let s_sc0 = lemma_step_alu_reg_dst(code, code_base, exts[6511], s_st, 2usize, AluOp::Xor, Width::W32, true, REG_RAX, Operand::Reg(REG_RAX), spec_read_reg_concrete(s_st.regs, REG_RAX, Width::W32, true), None);
    lemma_exec_snoc(code, code_base, exts, 6209, s_rnd, s_st, s_sc0, 302);
    lemma_decode_alu_rr64(code, 0x0cdd, s_sc0.rip, 0x31u8, AluOp::Xor, REG_RBX, REG_RBX);
    let s_sc1 = lemma_step_alu_reg_dst(code, code_base, exts[6512], s_sc0, 3usize, AluOp::Xor, Width::W64, true, REG_RBX, Operand::Reg(REG_RBX), spec_reg64(s_sc0, REG_RBX), None);
    lemma_exec_snoc(code, code_base, exts, 6209, s_rnd, s_sc0, s_sc1, 303);
    let s_sc = lemma_keccak_scrub_loop(code, code_base, exts, 6513, s_sc1, r8_ptr, 0);
    lemma_exec_seq(code, code_base, exts, 6209, s_rnd, s_sc1, s_sc, 304, 800);

    assert forall|l: int| 0 <= l < 4 implies
        #[trigger] spec_read_keccak_state_25(s_sc.mem, ((states_ptr as int) + l * 200) as u64)
            == spec_keccak_f1600(in_state[l]) by {
        let base_l = ((states_ptr as int) + l * 200) as u64;
        assert forall|w: int| 0 <= w < 25 implies
            #[trigger] spec_read_u64_mem(s_sc.mem, ((base_l as int) + w * 8) as u64) == out_state[l][w] by {
            let a = ((base_l as int) + w * 8) as u64;
            lemma_mem_read_u64_frame(s_st.mem, s_sc.mem, r8_ptr, 1600, a);
        };
        assert(spec_read_keccak_state_25(s_sc.mem, base_l) =~= out_state[l]);
    };
    s_sc
}

/// Top-level functional equivalence theorem for `uws_keccak_f1600_x4_avx2`:
/// executes the exact linked 3,417-byte machine code (`7,335` steps) over `uws-x86-ct`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_uws_keccak_f1600_x4_avx2_equiv(
    code: Seq<u8>,
    code_base: u64,
    exts: Seq<ExtStepInput>,
    s0: SpecConcreteState,
    ret_addr: u64,
) -> (s_end: SpecConcreteState)
    requires
        code == UWS_KECCAK_F1600_X4_AVX2_BYTES@,
        (code_base as nat) + 3417 <= (u64::MAX as nat) + 1,
        exts.len() >= 7335,
        spec_win64_entry(s0, code_base, ret_addr, 184),
        spec_mem_range_no_sink(s0, ((spec_reg64(s0, REG_RSP) as nat) - 184) as u64, 184),
        spec_mem_range_rws(s0, spec_reg64(s0, REG_RCX), 800),
        spec_mem_range_readable(s0, spec_reg64(s0, REG_RDX), 192),
        spec_mem_range_rws(s0, spec_reg64(s0, REG_R8), 1600),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 800, ((spec_reg64(s0, REG_RSP) as nat) - 184) as u64, 184),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 800, spec_reg64(s0, REG_RSP), 8),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), 1600, ((spec_reg64(s0, REG_RSP) as nat) - 184) as u64, 184),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), 1600, spec_reg64(s0, REG_RSP), 8),
        spec_ranges_disjoint(spec_reg64(s0, REG_RDX), 192, ((spec_reg64(s0, REG_RSP) as nat) - 184) as u64, 184),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 800, spec_reg64(s0, REG_R8), 1600),
        spec_ranges_disjoint(spec_reg64(s0, REG_R8), 1600, spec_reg64(s0, REG_RDX), 192),
        spec_ranges_disjoint(spec_reg64(s0, REG_RCX), 800, spec_reg64(s0, REG_RDX), 192),
        forall|j: int| 0 <= j < 24 ==> #[trigger] spec_read_u64_mem(s0.mem, (spec_reg64(s0, REG_RDX) + (j * 8) as u64) as u64) == KECCAK_RC@[j],
    ensures
        spec_exec_n(code, code_base, exts, s0, 7335) == Some(s_end),
        s_end.rip == ret_addr,
        win64_callee_saved_gprs_eq(s0, s_end),
        win64_callee_saved_xmm_eq(s0, s_end),
        ymm_zero_residue(s_end),
        spec_perms_eq(s0, s_end),
        forall|l: int| 0 <= l < 4 ==>
            #[trigger] spec_read_keccak_state_25(s_end.mem, ((spec_reg64(s0, REG_RCX) as int) + l * 200) as u64)
                == spec_keccak_f1600(spec_read_keccak_state_25(s0.mem, ((spec_reg64(s0, REG_RCX) as int) + l * 200) as u64)),
        spec_mem_zeroed(s_end.mem, spec_reg64(s0, REG_R8), 1600),
        forall|a: u64|
            !((spec_reg64(s0, REG_RSP).wrapping_sub(184u64) as nat) <= (a as nat)
                && (a as nat) < (spec_reg64(s0, REG_RSP).wrapping_sub(184u64) as nat) + 184)
            && !((spec_reg64(s0, REG_RCX) as nat) <= (a as nat)
                && (a as nat) < (spec_reg64(s0, REG_RCX) as nat) + 800)
            && !((spec_reg64(s0, REG_R8) as nat) <= (a as nat)
                && (a as nat) < (spec_reg64(s0, REG_R8) as nat) + 1600)
                ==> #[trigger] s_end.mem[a] == s0.mem[a],
{
    assert(code == spec_keccak_code()) by { reveal(spec_keccak_code); };
    let states_ptr = spec_reg64(s0, REG_RCX);
    let rc_ptr = spec_reg64(s0, REG_RDX);
    let r8_ptr = spec_reg64(s0, REG_R8);
    let rsp0 = spec_reg64(s0, REG_RSP);
    let rsp_save = rsp0.wrapping_sub(184u64);
    let in_state = [
        spec_read_keccak_state_25(s0.mem, states_ptr),
        spec_read_keccak_state_25(s0.mem, (states_ptr + 200) as u64),
        spec_read_keccak_state_25(s0.mem, (states_ptr + 400) as u64),
        spec_read_keccak_state_25(s0.mem, (states_ptr + 600) as u64),
    ];

    let s14 = lemma_keccak_prologue(code, code_base, exts, s0, ret_addr);
    assert forall|l: int| 0 <= l < 4 implies (#[trigger] in_state[l]) == spec_read_keccak_state_25(s14.mem, ((states_ptr as int) + l * 200) as u64) by {
        let base_l = ((states_ptr as int) + l * 200) as u64;
        assert forall|w: int| 0 <= w < 25 implies
            #[trigger] spec_read_u64_mem(s14.mem, ((base_l as int) + w * 8) as u64) == in_state[l][w] by {
            lemma_mem_read_u64_frame(s0.mem, s14.mem, rsp_save, 184, ((base_l as int) + w * 8) as u64);
        };
        assert(spec_read_keccak_state_25(s14.mem, base_l) =~= in_state[l]);
    };
    assert forall|j: int| 0 <= j < 24 implies #[trigger] spec_read_u64_mem(s14.mem, (rc_ptr + (j * 8) as u64) as u64) == KECCAK_RC@[j] by {
        lemma_mem_read_u64_frame(s0.mem, s14.mem, rsp_save, 184, (rc_ptr + (j * 8) as u64) as u64);
    };
    let s_rnd = lemma_keccak_run_load_rounds(code, code_base, exts, s0, s14, states_ptr, rc_ptr, r8_ptr, rsp_save, in_state);
    lemma_exec_seq(code, code_base, exts, 0, s0, s14, s_rnd, 14, 6195);
    let s_sc = lemma_keccak_run_store_scrub(code, code_base, exts, s0, s_rnd, states_ptr, r8_ptr, rsp_save, in_state);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_rnd, s_sc, 6209, 1104);
    assert(forall|a: u64|
        !((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 184)
        && !((states_ptr as nat) <= (a as nat) && (a as nat) < (states_ptr as nat) + 800)
        && !((r8_ptr as nat) <= (a as nat) && (a as nat) < (r8_ptr as nat) + 1600)
            ==> #[trigger] s_sc.mem[a] == s0.mem[a]) by {
        assert forall|a: u64|
            !((rsp_save as nat) <= (a as nat) && (a as nat) < (rsp_save as nat) + 184)
            && !((states_ptr as nat) <= (a as nat) && (a as nat) < (states_ptr as nat) + 800)
            && !((r8_ptr as nat) <= (a as nat) && (a as nat) < (r8_ptr as nat) + 1600)
                implies #[trigger] s_sc.mem[a] == s0.mem[a] by {
            assert(s_sc.mem[a] == s_rnd.mem[a] && s_rnd.mem[a] == s14.mem[a] && s14.mem[a] == s0.mem[a]);
        };
    };
    assert(spec_read_u64_mem(s_sc.mem, (rsp0 - 8) as u64) == spec_reg64(s0, REG_RBX)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sc.mem[((rsp0 - 8) + k) as u64] == s14.mem[((rsp0 - 8) + k) as u64] by {
            let a = ((rsp0 - 8) + k) as u64;
            assert(s_sc.mem[a] == s_rnd.mem[a] && s_rnd.mem[a] == s14.mem[a]);
        };
    };
    assert(spec_read_u64_mem(s_sc.mem, (rsp0 - 16) as u64) == spec_reg64(s0, REG_RSI)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sc.mem[((rsp0 - 16) + k) as u64] == s14.mem[((rsp0 - 16) + k) as u64] by {
            let a = ((rsp0 - 16) + k) as u64;
            assert(s_sc.mem[a] == s_rnd.mem[a] && s_rnd.mem[a] == s14.mem[a]);
        };
    };
    assert(spec_read_u64_mem(s_sc.mem, (rsp0 - 24) as u64) == spec_reg64(s0, REG_R12)) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sc.mem[((rsp0 - 24) + k) as u64] == s14.mem[((rsp0 - 24) + k) as u64] by {
            let a = ((rsp0 - 24) + k) as u64;
            assert(s_sc.mem[a] == s_rnd.mem[a] && s_rnd.mem[a] == s14.mem[a]);
        };
    };
    assert(spec_read_u64_mem(s_sc.mem, rsp0) == ret_addr) by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] s_sc.mem[(rsp0 + k) as u64] == s0.mem[(rsp0 + k) as u64] by {
            let a = (rsp0 + k) as u64;
            assert(s_sc.mem[a] == s_rnd.mem[a] && s_rnd.mem[a] == s14.mem[a] && s14.mem[a] == s0.mem[a]);
        };
    };
    assert forall|r: int, k: int| 6 <= r < 16 && 0 <= k < 16 implies #[trigger] s_sc.mem[((rsp_save as int) + (r - 6) * 16 + k) as u64] == s0.ymm[r * 32 + k] by {
        let a = ((rsp_save as int) + (r - 6) * 16 + k) as u64;
        assert(s_sc.mem[a] == s_rnd.mem[a] && s_rnd.mem[a] == s14.mem[a]);
    };
    let s_end = lemma_keccak_epilogue(code, code_base, exts, 7313, s0, s_sc, ret_addr);
    lemma_exec_seq(code, code_base, exts, 0, s0, s_sc, s_end, 7313, 22);
    s_end
}

} // verus!
